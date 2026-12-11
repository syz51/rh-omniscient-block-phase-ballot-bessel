/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.ExpSumHelpers
import BallotBessel.ShortExpSum.SelbergRoughSieve
import BallotBessel.ShortExpSum.MinorArcsDyadic

/-!
# Quantitative Minor-Arc Bound for Short Möbius Exponential Sums (`MinorArcs`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) assembly of
`tt25_minor_arc_mu_quant` from `SelbergRoughSieve`, `MinorArcsVino`, and `MinorArcsDyadic`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset BallotBessel.NonPretentious

namespace BallotBessel.ShortExpSum

/-- **Headline Quantitative Minor-Arc Bound (`tt25_minor_arc_mu_quant`):**
For `32 ≤ N'`, `16 ≤ H ≤ N'`, `4 ≤ W`, `W < q ≤ H / W`, `Nat.Coprime a.natAbs q`,
`|α - a / q| ≤ W / (q * H)`, and `2 ≤ P₁ ≤ P₂ ≤ H` with `(P₂ : ℝ) ≤ (N' / 2) ^ (1 / 2 : ℝ)`:
`(1 / N') * ∑ n ∈ Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊, ‖(1 / H) * ∑ m ∈ Icc (n + 1) (n + H), μ(m) * eReal (α * m)‖`
is bounded explicitly by the rough-number sieve error + square-prime error + dyadic 2nd-moment Vinogradov error! -/
theorem tt25_minor_arc_mu_quant {H W q P₁ P₂ : ℕ} {a : ℤ} {N' α : ℝ}
    (hN' : 32 ≤ N') (hH16 : 16 ≤ H) (hHN' : (H : ℝ) ≤ N')
    (hW4 : 4 ≤ W) (hq_gt : W < q) (hq_le : q ≤ H / W)
    (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ (W : ℝ) / ((q : ℝ) * (H : ℝ)))
    (hP₁ : 2 ≤ P₁) (hP12 : P₁ ≤ P₂) (hP₂H : P₂ ≤ H) (hP₂N : (P₂ : ℝ) ≤ (N' / 2) ^ (1 / 2 : ℝ)) :
    (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
        (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ))‖ ≤
      (48 * Real.exp 25) * (Real.log (P₁ : ℝ) / Real.log (P₂ : ℝ)) +
      (4 / ((P₁ : ℝ) - 1) + 2 * (P₂ : ℝ) / N') +
      32 * ((Nat.log 2 P₂ + 1 : ℕ) : ℝ) *
        (1 / Real.sqrt (P₁ : ℝ) +
          Real.sqrt (1 / (W : ℝ) + (P₂ : ℝ) * (1 + Real.log (H : ℝ)) / (H : ℝ) +
            1 / (P₁ : ℝ) + (1 + Real.log (H : ℝ)) / (W : ℝ))) := by
  have hN'_pos : 0 < N' := by linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hP₁_pos : (0 : ℝ) < (P₁ : ℝ) := by exact_mod_cast (by omega : 0 < P₁)
  have hq_le_H : q ≤ H := hq_le.trans (Nat.div_le_self H W)
  have happrox_sq : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
    refine happrox.trans ?_
    have hqW : (q : ℝ) * (W : ℝ) ≤ (H : ℝ) := by
      have : q * W ≤ H := (Nat.mul_le_mul_right W hq_le).trans (Nat.div_mul_le_self H W)
      exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [hq_pos]
  set I_N := Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊
  set S_P := (Finset.Icc P₁ P₂).filter Nat.Prime
  have hSP_prime : ∀ p ∈ S_P, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  set Rough : ℕ → Prop := fun m => ∀ p ∈ Finset.Icc P₁ P₂, p.Prime → ¬ p ∣ m
  -- Step 1: Split each short sum into `Rough m` + `p^2 ∣ m` correction + Ramaré main sum!
  have hpt_split : ∀ n ∈ I_N,
      ‖∑ m ∈ Finset.Icc (n + 1) (n + H), (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ))‖ ≤
      (((Finset.Icc (n + 1) (n + H)).filter Rough).card : ℝ) +
      (∑ p ∈ S_P, (((Finset.Icc (n + 1) (n + H)).filter (p ^ 2 ∣ ·)).card : ℝ)) +
      ‖∑ m ∈ Finset.Icc (n + 1) (n + H), ∑ p ∈ S_P.filter (· ∣ m),
        ((ArithmeticFunction.moebius (m / p) : ℂ) / (((S_P.filter (· ∣ m / p)).card + 1 : ℕ) : ℂ)) *
          eReal (α * (m : ℝ))‖ := by
    intro n _
    have hsplit_R := Finset.sum_filter_add_sum_filter_not (Finset.Icc (n + 1) (n + H)) Rough
      (fun m => (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ)))
    rw [← hsplit_R]
    have hR_bd : ‖∑ m ∈ (Finset.Icc (n + 1) (n + H)).filter Rough,
        (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ))‖ ≤
        (((Finset.Icc (n + 1) (n + H)).filter Rough).card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _m ∈ (Finset.Icc (n + 1) (n + H)).filter Rough, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => by
              rw [norm_mul, norm_eReal, mul_one]
              by_cases hsf : Squarefree m
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hnotR_eq : ∑ m ∈ (Finset.Icc (n + 1) (n + H)).filter (fun m => ¬ Rough m),
          (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ)) =
        -(∑ m ∈ Finset.Icc (n + 1) (n + H), ∑ p ∈ S_P.filter (· ∣ m),
            ((ArithmeticFunction.moebius (m / p) : ℂ) / (((S_P.filter (· ∣ m / p)).card + 1 : ℕ) : ℂ)) *
              eReal (α * (m : ℝ))) +
        (∑ m ∈ Finset.Icc (n + 1) (n + H), ∑ p ∈ S_P.filter (fun p => p ^ 2 ∣ m),
            ((ArithmeticFunction.moebius (m / p) : ℂ) / (((S_P.filter (· ∣ m / p)).card + 1 : ℕ) : ℂ)) *
              eReal (α * (m : ℝ))) := by
      have hper_m : ∀ m ∈ Finset.Icc (n + 1) (n + H),
          (if ¬ Rough m then (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ)) else 0) =
          -(∑ p ∈ S_P.filter (· ∣ m),
              ((ArithmeticFunction.moebius (m / p) : ℂ) / (((S_P.filter (· ∣ m / p)).card + 1 : ℕ) : ℂ)) *
                eReal (α * (m : ℝ))) +
          (∑ p ∈ S_P.filter (fun p => p ^ 2 ∣ m),
              ((ArithmeticFunction.moebius (m / p) : ℂ) / (((S_P.filter (· ∣ m / p)).card + 1 : ℕ) : ℂ)) *
                eReal (α * (m : ℝ))) := by
        intro m hm
        have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        by_cases hRm : Rough m
        · have hemp1 : S_P.filter (· ∣ m) = ∅ := Finset.filter_eq_empty_iff.mpr fun p hp => by
            rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩; exact hRm p hpI hpr
          have hemp2 : S_P.filter (fun p => p ^ 2 ∣ m) = ∅ := Finset.filter_eq_empty_iff.mpr fun p hp hp2 => by
            rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩; exact hRm p hpI hpr (dvd_trans (dvd_pow_self p (by norm_num)) hp2)
          simp [hRm, hemp1, hemp2]
        · simp only [hRm, not_false_eq_true, ↓reduceIte]
          have hpos : 0 < (S_P.filter (· ∣ m)).card := by
            rw [Finset.card_pos]
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
            exact hRm fun p hpI hpr hpm => hemp (Finset.mem_filter.mpr ⟨hpI, hpr⟩) hpm
          rw [moebius_ramare_exact_of_pos_omega hSP_prime hm1 hpos, neg_mul, Finset.sum_mul]
          have hpart_p := (Finset.sum_filter_add_sum_filter_not (S_P.filter (· ∣ m)) (fun p => ¬ p ∣ m / p)
            (fun p => ((ArithmeticFunction.moebius (m / p) : ℂ) / (((S_P.filter (· ∣ m / p)).card + 1 : ℕ) : ℂ)) *
              eReal (α * (m : ℝ)))).symm
          have hf1 : (S_P.filter (· ∣ m)).filter (fun p => ¬ p ∣ m / p) = S_P.filter (fun p => p ∣ m ∧ ¬ p ∣ m / p) := by
            ext p; simp [and_assoc]
          have hf2 : (S_P.filter (· ∣ m)).filter (fun p => ¬ ¬ p ∣ m / p) = S_P.filter (fun p => p ^ 2 ∣ m) := by
            ext p; simp only [Finset.mem_filter, not_not]
            constructor
            · rintro ⟨⟨hpS, hpm⟩, hpmp⟩
              refine ⟨hpS, ?_⟩
              rcases hpmp with ⟨k, hk⟩
              exact ⟨k, by rw [← Nat.mul_div_cancel' hpm, hk]; ring⟩
            · rintro ⟨hpS, ⟨k, hk⟩⟩
              have hp_pos : 0 < p := (hSP_prime p hpS).pos
              refine ⟨⟨hpS, ⟨p * k, by rw [hk]; ring⟩⟩, ⟨k, ?_⟩⟩
              have : m = p * (p * k) := by rw [hk]; ring
              rw [this, Nat.mul_div_cancel_left _ hp_pos]
          rw [hf1, hf2] at hpart_p
          linear_combination hpart_p
      rw [Finset.sum_filter, Finset.sum_congr rfl hper_m, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsq_bd : ‖∑ m ∈ Finset.Icc (n + 1) (n + H), ∑ p ∈ S_P.filter (fun p => p ^ 2 ∣ m),
        ((ArithmeticFunction.moebius (m / p) : ℂ) / (((S_P.filter (· ∣ m / p)).card + 1 : ℕ) : ℂ)) *
          eReal (α * (m : ℝ))‖ ≤
        ∑ p ∈ S_P, (((Finset.Icc (n + 1) (n + H)).filter (p ^ 2 ∣ ·)).card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∑ m ∈ Finset.Icc (n + 1) (n + H), ‖∑ p ∈ S_P.filter (fun p => p ^ 2 ∣ m),
          ((ArithmeticFunction.moebius (m / p) : ℂ) / (((S_P.filter (· ∣ m / p)).card + 1 : ℕ) : ℂ)) *
            eReal (α * (m : ℝ))‖ ≤
          ∑ m ∈ Finset.Icc (n + 1) (n + H), ∑ p ∈ S_P, if p ^ 2 ∣ m then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun m _ => (norm_sum_le _ _).trans ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [norm_mul, norm_div, norm_eReal, mul_one, Complex.norm_natCast]
        have hμ1 : ‖(ArithmeticFunction.moebius (m / p) : ℂ)‖ ≤ 1 := by
          by_cases hsf : Squarefree (m / p)
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
        exact div_le_one_of_le₀ (hμ1.trans (by exact_mod_cast (by omega : 1 ≤ (S_P.filter (· ∣ m / p)).card + 1))) (by positivity)
      refine h1.trans_eq ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hnotR_bd : ‖∑ m ∈ (Finset.Icc (n + 1) (n + H)).filter (fun m => ¬ Rough m),
        (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ))‖ ≤
        (∑ p ∈ S_P, (((Finset.Icc (n + 1) (n + H)).filter (p ^ 2 ∣ ·)).card : ℝ)) +
        ‖∑ m ∈ Finset.Icc (n + 1) (n + H), ∑ p ∈ S_P.filter (· ∣ m),
          ((ArithmeticFunction.moebius (m / p) : ℂ) / (((S_P.filter (· ∣ m / p)).card + 1 : ℕ) : ℂ)) *
            eReal (α * (m : ℝ))‖ := by
      rw [hnotR_eq]
      exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
    exact (norm_add_le _ _).trans (by linarith)
  -- Step 2: Average the rough count over `n ∈ I_N` via sum-swapping + `selberg_rough_count_Ioc`!
  have hrough_avg : (1 / (N' * (H : ℝ))) * ∑ n ∈ I_N, (((Finset.Icc (n + 1) (n + H)).filter Rough).card : ℝ) ≤
      (48 * Real.exp 25) * (Real.log (P₁ : ℝ) / Real.log (P₂ : ℝ)) := by
    set A₀ := ⌊N'⌋₊
    set B₀ := ⌊2 * N'⌋₊ + H
    have hAB₀ : A₀ ≤ B₀ := (Nat.floor_mono (by linarith)).trans (Nat.le_add_right _ _)
    have hswap_R : ∑ n ∈ I_N, (((Finset.Icc (n + 1) (n + H)).filter Rough).card : ℝ) ≤
        (H : ℝ) * (((Finset.Ioc A₀ B₀).filter Rough).card : ℝ) := by
      have h1 : ∑ n ∈ I_N, (((Finset.Icc (n + 1) (n + H)).filter Rough).card : ℝ) =
          ∑ n ∈ I_N, ∑ m ∈ (Finset.Ioc A₀ B₀).filter Rough, if n < m ∧ m ≤ n + H then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnI := Finset.mem_Ioc.mp hn
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, A₀, B₀]
        exact ⟨fun ⟨⟨h1, h2⟩, hR⟩ => ⟨⟨⟨by omega, by omega⟩, hR⟩, by omega, by omega⟩,
          fun ⟨⟨_, hR⟩, h1, h2⟩ => ⟨⟨by omega, by omega⟩, hR⟩⟩
      rw [h1, Finset.sum_comm]
      have hper_m : ∀ m ∈ (Finset.Ioc A₀ B₀).filter Rough,
          ∑ n ∈ I_N, (if n < m ∧ m ≤ n + H then (1 : ℝ) else 0) ≤ (H : ℝ) := fun m _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : I_N.filter (fun n => n < m ∧ m ≤ n + H) ⊆ Finset.Ico (m - H) m := fun n hn => by
          have := (Finset.mem_filter.mp hn).2; exact Finset.mem_Ico.mpr ⟨by omega, this.1⟩
        have hc : (I_N.filter (fun n => n < m ∧ m ≤ n + H)).card ≤ H :=
          (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
        exact_mod_cast hc
      exact (Finset.sum_le_sum hper_m).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
    have hL_ge : N' / 2 ≤ ((B₀ - A₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hAB₀]; dsimp only [A₀, B₀]; push_cast
      linarith [Nat.floor_le hN'_pos.le, Nat.lt_floor_add_one (2 * N')]
    have hL_le : ((B₀ - A₀ : ℕ) : ℝ) ≤ 3 * N' := by
      rw [Nat.cast_sub hAB₀]; dsimp only [A₀, B₀]; push_cast
      linarith [Nat.floor_le (show 0 ≤ 2 * N' by linarith), Nat.lt_floor_add_one N']
    have hL16 : 16 ≤ B₀ - A₀ := by
      have : (16 : ℝ) ≤ ((B₀ - A₀ : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have hselb := selberg_rough_count_Ioc hAB₀ hL16 hP₁ hP12
      (hP₂N.trans (Real.rpow_le_rpow (by positivity) hL_ge (by norm_num)))
    have hlog_nn : 0 ≤ Real.log (P₁ : ℝ) / Real.log (P₂ : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₁)))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₂)))
    calc (1 / (N' * (H : ℝ))) * ∑ n ∈ I_N, (((Finset.Icc (n + 1) (n + H)).filter Rough).card : ℝ)
        ≤ (1 / (N' * (H : ℝ))) * ((H : ℝ) * (((Finset.Ioc A₀ B₀).filter Rough).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hswap_R (by positivity)
      _ ≤ (1 / (N' * (H : ℝ))) * ((H : ℝ) * ((16 * Real.exp 25) * (3 * N') * (Real.log (P₁ : ℝ) / Real.log (P₂ : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hselb.trans ?_) hH_pos.le) (by positivity)
          gcongr
      _ = (48 * Real.exp 25) * (Real.log (P₁ : ℝ) / Real.log (P₂ : ℝ)) := by field_simp [hN'_pos.ne', hH_pos.ne']; ring
  -- Step 3: Average the `p^2 ∣ m` error over `n ∈ I_N`
  have hsq_avg : (1 / (N' * (H : ℝ))) * ∑ n ∈ I_N, ∑ p ∈ S_P, (((Finset.Icc (n + 1) (n + H)).filter (p ^ 2 ∣ ·)).card : ℝ) ≤
      4 / ((P₁ : ℝ) - 1) + 2 * (P₂ : ℝ) / N' := by
    have hswap : ∑ n ∈ I_N, ∑ p ∈ S_P, (((Finset.Icc (n + 1) (n + H)).filter (p ^ 2 ∣ ·)).card : ℝ) ≤
        (H : ℝ) * ∑ p ∈ S_P, (3 * N' / (p : ℝ) ^ 2 + 1) := by
      set A₀ := ⌊N'⌋₊
      set B₀ := ⌊2 * N'⌋₊ + H
      have hAB₀ : A₀ ≤ B₀ := (Nat.floor_mono (by linarith)).trans (Nat.le_add_right _ _)
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2_pos : 0 < p ^ 2 := pow_pos (hSP_prime p hp).pos 2
      have h1 : ∑ n ∈ I_N, (((Finset.Icc (n + 1) (n + H)).filter (p ^ 2 ∣ ·)).card : ℝ) ≤
          (H : ℝ) * (((Finset.Ioc A₀ B₀).filter (p ^ 2 ∣ ·)).card : ℝ) := by
        have heq : ∑ n ∈ I_N, (((Finset.Icc (n + 1) (n + H)).filter (p ^ 2 ∣ ·)).card : ℝ) =
            ∑ n ∈ I_N, ∑ m ∈ (Finset.Ioc A₀ B₀).filter (p ^ 2 ∣ ·), if n < m ∧ m ≤ n + H then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hnI := Finset.mem_Ioc.mp hn
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, A₀, B₀]
          exact ⟨fun ⟨⟨h1, h2⟩, hR⟩ => ⟨⟨⟨by omega, by omega⟩, hR⟩, by omega, by omega⟩,
            fun ⟨⟨_, hR⟩, h1, h2⟩ => ⟨⟨by omega, by omega⟩, hR⟩⟩
        rw [heq, Finset.sum_comm]
        have hper_m : ∀ m ∈ (Finset.Ioc A₀ B₀).filter (p ^ 2 ∣ ·),
            ∑ n ∈ I_N, (if n < m ∧ m ≤ n + H then (1 : ℝ) else 0) ≤ (H : ℝ) := fun m _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub : I_N.filter (fun n => n < m ∧ m ≤ n + H) ⊆ Finset.Ico (m - H) m := fun n hn => by
            have := (Finset.mem_filter.mp hn).2; exact Finset.mem_Ico.mpr ⟨by omega, this.1⟩
          have hc : (I_N.filter (fun n => n < m ∧ m ≤ n + H)).card ≤ H :=
            (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
          exact_mod_cast hc
        exact (Finset.sum_le_sum hper_m).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
      have hmult : (((Finset.Ioc A₀ B₀).filter (p ^ 2 ∣ ·)).card : ℝ) ≤ 3 * N' / (p : ℝ) ^ 2 + 1 := by
        have hbij : (Finset.Ioc A₀ B₀).filter (p ^ 2 ∣ ·) = (Finset.Ioc (A₀ / p ^ 2) (B₀ / p ^ 2)).image (p ^ 2 * ·) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
            exact ⟨k, ⟨(Nat.div_lt_iff_lt_mul hp2_pos).mpr (by rw [mul_comm]; exact h1),
              (Nat.le_div_iff_mul_le hp2_pos).mpr (by rw [mul_comm]; exact h2)⟩, rfl⟩
          · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
            exact ⟨⟨by have := (Nat.div_lt_iff_lt_mul hp2_pos).mp h1; rw [mul_comm] at this; exact this,
              by have := (Nat.le_div_iff_mul_le hp2_pos).mp h2; rw [mul_comm] at this; exact this⟩, dvd_mul_right _ _⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp2_pos h),
          Nat.card_Ioc, Nat.cast_sub (Nat.div_le_div_right hAB₀)]
        have hp2R : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hp2_pos
        have hB : ((B₀ / p ^ 2 : ℕ) : ℝ) ≤ (B₀ : ℝ) / (p : ℝ) ^ 2 :=
          (le_div_iff₀ hp2R).mpr (by exact_mod_cast Nat.div_mul_le_self B₀ (p ^ 2))
        have hA : (A₀ : ℝ) / (p : ℝ) ^ 2 < ((A₀ / p ^ 2 : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hp2R]
          have := Nat.div_add_mod A₀ (p ^ 2); have := Nat.mod_lt A₀ hp2_pos
          have h1 : A₀ < (A₀ / p ^ 2 + 1) * p ^ 2 := by rw [add_mul, one_mul, mul_comm]; omega
          exact_mod_cast (by simpa [add_mul, one_mul] using h1)
        have hBA : (B₀ : ℝ) - (A₀ : ℝ) ≤ 3 * N' := by
          dsimp only [A₀, B₀]; push_cast
          linarith [Nat.floor_le (show 0 ≤ 2 * N' by linarith), Nat.lt_floor_add_one N']
        have hdiv : ((B₀ : ℝ) - (A₀ : ℝ)) / (p : ℝ) ^ 2 ≤ 3 * N' / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hBA hp2R.le
        rw [sub_div] at hdiv; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hmult hH_pos.le)
    have hsum_inv_sq : ∑ p ∈ S_P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((P₁ : ℝ) - 1) := by
      have hsub : S_P ⊆ Finset.Ioc (P₁ - 1) P₂ := fun p hp => by
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Ioc.mpr ⟨by omega, hI.2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      have htele : ∀ M : ℕ, P₁ - 1 ≤ M →
          ∑ p ∈ Finset.Ioc (P₁ - 1) M, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((P₁ - 1 : ℕ) : ℝ) - 1 / (M : ℝ) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ioc_succ_top hk]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            rw [show 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) by
              push_cast; field_simp [hk_pos.ne', (by linarith : (k : ℝ) + 1 ≠ 0)]; ring]
            exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
          linarith
      have h1 := htele P₂ (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ P₁), Nat.cast_one] at h1
      linarith [show (0 : ℝ) ≤ 1 / (P₂ : ℝ) by positivity]
    have hSP_card : (S_P.card : ℝ) ≤ (P₂ : ℝ) := by
      have hsub : S_P ⊆ Finset.Icc 1 P₂ := fun p hp => by
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have hsum_bd : ∑ p ∈ S_P, (3 * N' / (p : ℝ) ^ 2 + 1) ≤ 3 * N' / ((P₁ : ℝ) - 1) + (P₂ : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hrew : ∑ p ∈ S_P, 3 * N' / (p : ℝ) ^ 2 = 3 * N' * ∑ p ∈ S_P, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity : 0 ≤ 3 * N')
      linarith [show 3 * N' * (1 / ((P₁ : ℝ) - 1)) = 3 * N' / ((P₁ : ℝ) - 1) by ring]
    calc (1 / (N' * (H : ℝ))) * _
        ≤ (1 / (N' * (H : ℝ))) * ((H : ℝ) * (3 * N' / ((P₁ : ℝ) - 1) + (P₂ : ℝ))) :=
          mul_le_mul_of_nonneg_left (hswap.trans (mul_le_mul_of_nonneg_left hsum_bd hH_pos.le)) (by positivity)
      _ = 3 / ((P₁ : ℝ) - 1) + (P₂ : ℝ) / N' := by field_simp [hN'_pos.ne', hH_pos.ne']
      _ ≤ 4 / ((P₁ : ℝ) - 1) + 2 * (P₂ : ℝ) / N' := by
          have hP1m : 0 < (P₁ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (P₁ : ℝ) by exact_mod_cast hP₁]
          have h1 : 0 ≤ 1 / ((P₁ : ℝ) - 1) := by positivity
          have h2 : 0 ≤ (P₂ : ℝ) / N' := by positivity
          linarith [show 4 / ((P₁ : ℝ) - 1) = 3 / ((P₁ : ℝ) - 1) + 1 / ((P₁ : ℝ) - 1) by ring,
            show 2 * (P₂ : ℝ) / N' = (P₂ : ℝ) / N' + (P₂ : ℝ) / N' by ring]
  -- Step 4: Dualize the Ramaré main sum and partition `S_P` into `J = Nat.log 2 P₂ + 1` dyadic blocks!
  let Z : ℕ → ℂ := fun n =>
    ∑ m ∈ Finset.Icc (n + 1) (n + H), ∑ p ∈ S_P.filter (· ∣ m),
      ((ArithmeticFunction.moebius (m / p) : ℂ) / (((S_P.filter (· ∣ m / p)).card + 1 : ℕ) : ℂ)) *
        eReal (α * (m : ℝ))
  let θ : ℕ → ℂ := fun n => if Z n = 0 then 0 else starRingEnd ℂ (Z n) / (‖Z n‖ : ℂ)
  have hθ_le : ∀ n, ‖θ n‖ ≤ 1 := fun n => by
    dsimp only [θ]; split_ifs with h0
    · simp
    · have hp : 0 < ‖Z n‖ := norm_pos_iff.mpr h0
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne']
  have hdual : ∑ n ∈ I_N, ‖Z n‖ = ‖∑ n ∈ I_N, θ n * Z n‖ := by
    have heq : ∑ n ∈ I_N, θ n * Z n = ((∑ n ∈ I_N, ‖Z n‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [θ]; split_ifs with h0
      · simp [h0]
      · have hp : 0 < ‖Z n‖ := norm_pos_iff.mpr h0
        rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  -- Partition `S_P` by `Nat.log 2 p ∈ Finset.range (Nat.log 2 P₂ + 1)`
  set J_dyad := Nat.log 2 P₂ + 1
  have hSP_part : S_P = (Finset.range J_dyad).biUnion (fun j => S_P.filter (fun p => Nat.log 2 p = j)) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hp
      have hpP2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact ⟨Nat.log 2 p, Nat.lt_succ_of_le (Nat.log_mono_right hpP2), hp, rfl⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hSP_disj : Set.PairwiseDisjoint (Finset.range J_dyad : Set ℕ) (fun j => S_P.filter (fun p => Nat.log 2 p = j)) :=
    fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  let b : ℕ → ℂ := fun m => (ArithmeticFunction.moebius m : ℂ) / (((S_P.filter (· ∣ m)).card + 1 : ℕ) : ℂ)
  have hb_le : ∀ m, ‖b m‖ ≤ 1 := fun m => by
    dsimp only [b]; rw [norm_div, Complex.norm_natCast]
    have hμ1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
      by_cases hsf : Squarefree m
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
    exact div_le_one_of_le₀ (hμ1.trans (by exact_mod_cast (by omega : 1 ≤ (S_P.filter (· ∣ m)).card + 1))) (Nat.cast_nonneg _)
  let w : ℕ → ℂ := fun k => ∑ n ∈ I_N, if n < k ∧ k ≤ n + H then θ n else 0
  have hmain_rew : ∑ n ∈ I_N, θ n * Z n =
      ∑ j ∈ Finset.range J_dyad,
        ∑ p ∈ S_P.filter (fun p => Nat.log 2 p = j),
          ∑ m ∈ Finset.Icc 1 (⌊2 * N' + (H : ℝ)⌋₊ / p),
            b m * (eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)) := by
    have h1 : ∀ n ∈ I_N, θ n * Z n =
        ∑ p ∈ S_P, ∑ m ∈ Finset.Icc 1 (⌊2 * N' + (H : ℝ)⌋₊ / p),
          (if n < p * m ∧ p * m ≤ n + H then θ n else 0) * (b m * eReal (α * ((p * m : ℕ) : ℝ))) := by
      intro n hn
      have hnI := Finset.mem_Ioc.mp hn
      have hnH_le : n + H ≤ ⌊2 * N' + (H : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        have hn2 : (n : ℝ) ≤ 2 * N' := (Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (by linarith))
        push_cast; linarith
      dsimp only [Z]
      rw [Finset.mul_sum]
      have hswap_n : ∑ k ∈ Finset.Icc (n + 1) (n + H), θ n * ∑ p ∈ S_P.filter (· ∣ k), b (k / p) * eReal (α * (k : ℝ)) =
          ∑ p ∈ S_P, ∑ k ∈ (Finset.Icc (n + 1) (n + H)).filter (p ∣ ·), θ n * (b (k / p) * eReal (α * (k : ℝ))) := by
        trans (∑ k ∈ Finset.Icc (n + 1) (n + H), ∑ p ∈ S_P, if p ∣ k then θ n * (b (k / p) * eReal (α * (k : ℝ))) else 0)
        · refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum, Finset.sum_filter]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_filter]
      rw [hswap_n]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pos : 0 < p := (hSP_prime p hp).pos
      have hrhs : ∑ m ∈ Finset.Icc 1 (⌊2 * N' + (H : ℝ)⌋₊ / p),
            (if n < p * m ∧ p * m ≤ n + H then θ n else 0) * (b m * eReal (α * ((p * m : ℕ) : ℝ))) =
          ∑ m ∈ (Finset.Icc 1 (⌊2 * N' + (H : ℝ)⌋₊ / p)).filter (fun m => n < p * m ∧ p * m ≤ n + H),
            θ n * (b m * eReal (α * ((p * m : ℕ) : ℝ))) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
      rw [hrhs]
      refine Finset.sum_bij (fun k _ => k / p) (fun k hk => ?_) (fun k₁ h1 k₂ h2 heq => ?_)
        (fun m hm => ?_) (fun k hk => ?_)
      · rcases Finset.mem_filter.mp hk with ⟨hkI, hpk⟩
        have hkI' := Finset.mem_Icc.mp hkI
        have hmul : p * (k / p) = k := Nat.mul_div_cancel' hpk
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpk) hp_pos,
          (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; exact hmul.le.trans (hkI'.2.trans hnH_le))⟩,
          by rw [hmul]; omega⟩
      · have h1' := Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2
        have h2' := Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2
        rw [← h1', ← h2', heq]
      · rcases Finset.mem_filter.mp hm with ⟨_, hm_bd⟩
        exact ⟨p * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm_bd.2⟩, dvd_mul_right p m⟩,
          Nat.mul_div_cancel_left m hp_pos⟩
      · rcases Finset.mem_filter.mp hk with ⟨_, hpk⟩
        have hmul : p * (k / p) = k := Nat.mul_div_cancel' hpk
        simp [hmul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    conv_lhs => rw [hSP_part]
    rw [Finset.sum_biUnion hSP_disj]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul]; dsimp only [w]; ring
  -- Bound each dyadic block `j < J_dyad` via `dyadic_prime_block_minor_arc`
  have hdyad_bd : ∀ j ∈ Finset.range J_dyad,
      ‖∑ p ∈ S_P.filter (fun p => Nat.log 2 p = j),
        ∑ m ∈ Finset.Icc 1 (⌊2 * N' + (H : ℝ)⌋₊ / p),
          b m * (eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m))‖ ≤
      32 * N' * (H : ℝ) *
        (1 / Real.sqrt (P₁ : ℝ) +
          Real.sqrt (1 / (W : ℝ) + (P₂ : ℝ) * (1 + Real.log (H : ℝ)) / (H : ℝ) +
            1 / (P₁ : ℝ) + (1 + Real.log (H : ℝ)) / (W : ℝ))) := by
    intro j _
    set Pr_j := S_P.filter (fun p => Nat.log 2 p = j)
    by_cases hemp : Pr_j.Nonempty
    · set P := max P₁ (2 ^ j)
      set P' := min P₂ (2 ^ (j + 1) - 1)
      have hP_le_P' : P ≤ P' := by
        obtain ⟨p₀, hp₀⟩ := hemp
        rcases Finset.mem_filter.mp hp₀ with ⟨hp₀S, hlog₀⟩
        have hI₀ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₀S).1
        have hpr₀ := (Finset.mem_filter.mp hp₀S).2
        have hlo : 2 ^ j ≤ p₀ := hlog₀ ▸ Nat.pow_log_le_self 2 hpr₀.ne_zero
        have hhi : p₀ < 2 ^ (j + 1) := hlog₀ ▸ Nat.lt_pow_succ_log_self (by norm_num) p₀
        dsimp only [P, P']; omega
      have hP2 : 2 ≤ P := hP₁.trans (le_max_left _ _)
      have hP'2 : P' ≤ 2 * P := by
        have h1 : P' ≤ 2 ^ (j + 1) - 1 := min_le_right _ _
        have h2 : 2 ^ j ≤ P := le_max_right _ _
        rw [pow_succ'] at h1; omega
      have hP'H : P' ≤ H := (min_le_left _ _).trans hP₂H
      have hPr_eq : Pr_j = (Finset.Icc P P').filter Nat.Prime := by
        ext p; simp only [Pr_j, S_P, Finset.mem_filter, Finset.mem_Icc, P, P']
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, hpr⟩, hlog⟩
          have hlo : 2 ^ j ≤ p := hlog ▸ Nat.pow_log_le_self 2 hpr.ne_zero
          have hhi : p < 2 ^ (j + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by norm_num) p
          exact ⟨⟨by omega, by omega⟩, hpr⟩
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          refine ⟨⟨⟨by omega, by omega⟩, hpr⟩, ?_⟩
          have hlo : 2 ^ j ≤ p := by omega
          have hhi : p < 2 ^ (j + 1) := by omega
          exact le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hpr.ne_zero hhi))
            (Nat.le_log_of_pow_le (by norm_num) hlo)
      -- Extend `m` range from `⌊2N'+H⌋₊ / p` to `⌊2N'+H⌋₊ / P` (terms with `p * m > ⌊2N'+H⌋₊` have `w (p * m) = 0`)
      have hext : ∑ p ∈ Pr_j, ∑ m ∈ Finset.Icc 1 (⌊2 * N' + (H : ℝ)⌋₊ / p),
            b m * (eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)) =
          ∑ m ∈ Finset.Icc 1 (⌊2 * N' + (H : ℝ)⌋₊ / P), b m *
            ∑ p ∈ (Finset.Icc P P').filter Nat.Prime, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m) := by
        rw [hPr_eq]
        have h1 : ∀ p ∈ (Finset.Icc P P').filter Nat.Prime,
            ∑ m ∈ Finset.Icc 1 (⌊2 * N' + (H : ℝ)⌋₊ / p), b m * (eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)) =
            ∑ m ∈ Finset.Icc 1 (⌊2 * N' + (H : ℝ)⌋₊ / P), b m * (eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)) := by
          intro p hp
          have hpP : P ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have hsub : Finset.Icc 1 (⌊2 * N' + (H : ℝ)⌋₊ / p) ⊆ Finset.Icc 1 (⌊2 * N' + (H : ℝ)⌋₊ / P) :=
            Finset.Icc_subset_Icc_right (Nat.div_le_div_left hpP (by omega))
          refine Finset.sum_subset hsub fun m hm hnot => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_gt : ⌊2 * N' + (H : ℝ)⌋₊ / p < m := by rw [Finset.mem_Icc] at hnot; omega
          have hpm_gt : ⌊2 * N' + (H : ℝ)⌋₊ < p * m := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mp hm_gt; rw [mul_comm m p] at this; exact this
          have hw0 : w (p * m) = 0 := Finset.sum_eq_zero fun n hn => by
            have hn2 : (n : ℝ) ≤ 2 * N' := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))
            have hnH : n + H ≤ ⌊2 * N' + (H : ℝ)⌋₊ := Nat.le_floor (by push_cast; linarith)
            have : ¬ (n < p * m ∧ p * m ≤ n + H) := by omega
            simp [this]
          simp [hw0]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
      rw [hext]
      have hdy := dyadic_prime_block_minor_arc hP2 hP_le_P' hP'2 hP'H (by linarith) hH16 hHN' hq1 hcop happrox_sq hb_le hθ_le
      refine hdy.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (Real.sqrt_le_sqrt ?_)) (by positivity))
      · exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hP₁_pos) (Real.sqrt_le_sqrt (by exact_mod_cast le_max_left P₁ (2 ^ j)))
      · have hP1P : (P₁ : ℝ) ≤ (P : ℝ) := by exact_mod_cast le_max_left P₁ (2 ^ j)
        have hPP2 : (P : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast hP_le_P'.trans (min_le_left _ _)
        have hlogq : Real.log (q : ℝ) ≤ Real.log (H : ℝ) := Real.log_le_log hq_pos (by exact_mod_cast hq_le_H)
        have h1 : 1 / (q : ℝ) ≤ 1 / (W : ℝ) := one_div_le_one_div_of_le hW_pos (by exact_mod_cast hq_gt.le)
        have h2 : (P : ℝ) * (1 + Real.log (q : ℝ)) / (H : ℝ) ≤ (P₂ : ℝ) * (1 + Real.log (H : ℝ)) / (H : ℝ) := by
          have hlogq_nn : 0 ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))]
          exact div_le_div_of_nonneg_right (mul_le_mul hPP2 (by linarith) hlogq_nn (Nat.cast_nonneg P₂)) hH_pos.le
        have h3 : 1 / (P : ℝ) ≤ 1 / (P₁ : ℝ) := one_div_le_one_div_of_le hP₁_pos hP1P
        have h4 : (q : ℝ) * (1 + Real.log (q : ℝ)) / (H : ℝ) ≤ (1 + Real.log (H : ℝ)) / (W : ℝ) := by
          have hqW : (q : ℝ) / (H : ℝ) ≤ 1 / (W : ℝ) := by
            rw [div_le_div_iff₀ hH_pos hW_pos, one_mul]
            exact_mod_cast (Nat.mul_le_mul_right W hq_le).trans (Nat.div_mul_le_self H W)
          have hlogq_nn : 0 ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))]
          calc (q : ℝ) * (1 + Real.log (q : ℝ)) / (H : ℝ)
              = ((q : ℝ) / (H : ℝ)) * (1 + Real.log (q : ℝ)) := by ring
            _ ≤ (1 / (W : ℝ)) * (1 + Real.log (H : ℝ)) := mul_le_mul hqW (by linarith) hlogq_nn (by positivity)
            _ = (1 + Real.log (H : ℝ)) / (W : ℝ) := by ring
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, norm_zero]
      positivity
  -- Combine Steps 1–4!
  have hmain_avg : (1 / (N' * (H : ℝ))) * ∑ n ∈ I_N, ‖Z n‖ ≤
      32 * ((J_dyad : ℕ) : ℝ) *
        (1 / Real.sqrt (P₁ : ℝ) +
          Real.sqrt (1 / (W : ℝ) + (P₂ : ℝ) * (1 + Real.log (H : ℝ)) / (H : ℝ) +
            1 / (P₁ : ℝ) + (1 + Real.log (H : ℝ)) / (W : ℝ))) := by
    rw [hdual, hmain_rew]
    have hsum_dy := (norm_sum_le _ _).trans (Finset.sum_le_sum hdyad_bd)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_dy
    calc (1 / (N' * (H : ℝ))) * _
        ≤ (1 / (N' * (H : ℝ))) * ((J_dyad : ℝ) * (32 * N' * (H : ℝ) * _)) :=
          mul_le_mul_of_nonneg_left hsum_dy (by positivity)
      _ = _ := by field_simp [hN'_pos.ne', hH_pos.ne']
  have hpull : (1 / N') * ∑ n ∈ I_N,
        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
          (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ))‖ =
      (1 / (N' * (H : ℝ))) * ∑ n ∈ I_N,
        ‖∑ m ∈ Finset.Icc (n + 1) (n + H), (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ))‖ := by
    have hpt : ∀ n : ℕ, ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
          (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ))‖ =
        (1 / (H : ℝ)) * ‖∑ m ∈ Finset.Icc (n + 1) (n + H), (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ))‖ := fun n => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp_rw [hpt, ← Finset.mul_sum]; ring
  rw [hpull]
  have htot := Finset.sum_le_sum hpt_split
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
  have hmul := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (N' * (H : ℝ)) by positivity)
  rw [mul_add, mul_add] at hmul
  linarith

/-- Concrete non-vacuity witness for `MinorArcs` (`tt25_minor_arc_mu_quant`). -/
example :
    (1 / (32 : ℝ)) * ∑ n ∈ Finset.Ioc ⌊(32 : ℝ)⌋₊ ⌊2 * (32 : ℝ)⌋₊,
      ‖((1 / ((20 : ℕ) : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + 20),
        (ArithmeticFunction.moebius m : ℂ) * eReal ((1 / 5 : ℝ) * (m : ℝ))‖ ≤
      (48 * Real.exp 25) * (Real.log ((2 : ℕ) : ℝ) / Real.log ((4 : ℕ) : ℝ)) +
      (4 / (((2 : ℕ) : ℝ) - 1) + 2 * ((4 : ℕ) : ℝ) / (32 : ℝ)) +
      32 * ((Nat.log 2 4 + 1 : ℕ) : ℝ) *
        (1 / Real.sqrt ((2 : ℕ) : ℝ) +
          Real.sqrt (1 / ((4 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) * (1 + Real.log ((20 : ℕ) : ℝ)) / ((20 : ℕ) : ℝ) +
            1 / ((2 : ℕ) : ℝ) + (1 + Real.log ((20 : ℕ) : ℝ)) / ((4 : ℕ) : ℝ))) :=
  tt25_minor_arc_mu_quant (N' := 32) (H := 20) (W := 4) (q := 5) (a := 1) (α := 1 / 5)
    (P₁ := 2) (P₂ := 4) le_rfl (by omega) (by norm_num) le_rfl (by omega) (by omega) (by decide)
    (by norm_num) le_rfl (by omega) (by omega) (by
      rw [show (32 : ℝ) / 2 = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num)

end BallotBessel.ShortExpSum
