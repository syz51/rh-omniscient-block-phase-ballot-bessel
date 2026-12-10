/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.CircleMethodFourthMoment
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single Dyadic Slice Circle-Method Bound (`CircleMethodSlice`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) single-slice
circle-method reduction for Pilatte Appendix C `Proposition C.1` / `TT25` §3.3 with arbitrary
`1`-bounded weights `|c d| ≤ 1` and dilation `h ≥ 1`:
1. `abs_moebius_real_le_one`, `norm_moebius_complex_le_one`: elementary `|μ(n)| ≤ 1`.
2. `parseval_Icc_moebius_le`: Parseval `L²` bound on `[0, 1]` for shifted Möbius exponential sums.
3. `shift_avg_Ioc_err`: shift-averaging error on `Ioc ⌊N'⌋₊ ⌊2 N'⌋₊`.
4. `pointwise_circle_split`: pointwise major/minor splitting without measurable indicator sets.
5. `dyadic_circle_method_slice_bound`: reduces one dyadic slice `(M/2, M]` to the fourth moment
   of `Q(α)` and the short-interval exponential sum bound for `μ`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open OpenAI.PrimeGaps
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-- Elementary bound `|(μ(n) : ℝ)| ≤ 1` for every `n : ℕ`. -/
lemma abs_moebius_real_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num

/-- Elementary bound `‖(μ(n) : ℂ)‖ ≤ 1` for every `n : ℕ`. -/
lemma norm_moebius_complex_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact abs_moebius_real_le_one n

/-- Exact Parseval `L²` bound on `[0, 1]` for a shifted Möbius exponential sum. -/
lemma parseval_Icc_moebius_le (n M' : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∫ α in (0 : ℝ)..1,
        ‖∑ m ∈ Finset.Icc 1 M', (ArithmeticFunction.moebius (n + m) : ℂ) *
          bvExp (σ * (m : ℝ) * α)‖ ^ 2 ≤ (M' : ℝ) := by
  let S : ℝ → ℂ := fun α =>
    ∑ m ∈ Finset.Icc 1 M', (ArithmeticFunction.moebius (n + m) : ℂ) * bvExp (σ * (m : ℝ) * α)
  have hceq : ((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 2 : ℝ) : ℂ) =
      ((∑ m ∈ Finset.Icc 1 M', ((ArithmeticFunction.moebius (n + m) : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ α : ℝ, ((‖S α‖ ^ 2 : ℝ) : ℂ) =
        ∑ m₁ ∈ Finset.Icc 1 M', ∑ m₂ ∈ Finset.Icc 1 M',
          (((ArithmeticFunction.moebius (n + m₁) : ℝ) * (ArithmeticFunction.moebius (n + m₂) : ℝ) : ℝ) : ℂ) *
            bvExp ((((if σ = 1 then (m₁ : ℤ) - (m₂ : ℤ) else (m₂ : ℤ) - (m₁ : ℤ)) : ℤ) : ℝ) * α) := fun α => by
      have hns : ((‖S α‖ ^ 2 : ℝ) : ℂ) = S α * starRingEnd ℂ (S α) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hns]; dsimp only [S]; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [map_mul, map_intCast]
      have hconj : starRingEnd ℂ (bvExp (σ * (m₂ : ℝ) * α)) = bvExp (-(σ * (m₂ : ℝ) * α)) := by
        unfold bvExp; rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
      rw [hconj]
      have hexp : bvExp (σ * (m₁ : ℝ) * α) * bvExp (-(σ * (m₂ : ℝ) * α)) =
          bvExp ((((if σ = 1 then (m₁ : ℤ) - (m₂ : ℤ) else (m₂ : ℤ) - (m₁ : ℤ)) : ℤ) : ℝ) * α) := by
        rw [← bvExp_add]; congr 1
        rcases hσ with rfl | rfl
        · simp only [↓reduceIte]; push_cast; ring
        · norm_num; ring
      calc _ = ((ArithmeticFunction.moebius (n + m₁) : ℂ) * (ArithmeticFunction.moebius (n + m₂) : ℂ)) *
              (bvExp (σ * (m₁ : ℝ) * α) * bvExp (-(σ * (m₂ : ℝ) * α))) := by ring
        _ = _ := by rw [hexp]; push_cast; rfl
    simp_rw [hpt]
    have hint_b : ∀ k : ℤ, IntervalIntegrable (fun α : ℝ => bvExp ((k : ℝ) * α)) volume 0 1 := fun k => by
      unfold bvExp; exact (Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 1
    rw [intervalIntegral_finset_sum_normed fun m₁ _ =>
          intervalIntegrable_finset_sum_normed fun m₂ _ => (hint_b _).const_mul _]
    have hinner : ∀ m₁ ∈ Finset.Icc 1 M',
        ∫ α in (0 : ℝ)..1, ∑ m₂ ∈ Finset.Icc 1 M',
            (((ArithmeticFunction.moebius (n + m₁) : ℝ) * (ArithmeticFunction.moebius (n + m₂) : ℝ) : ℝ) : ℂ) *
              bvExp ((((if σ = 1 then (m₁ : ℤ) - (m₂ : ℤ) else (m₂ : ℤ) - (m₁ : ℤ)) : ℤ) : ℝ) * α) =
          (((ArithmeticFunction.moebius (n + m₁) : ℝ) ^ 2 : ℝ) : ℂ) := fun m₁ hm₁ => by
      rw [intervalIntegral_finset_sum_normed fun m₂ _ => (hint_b _).const_mul _]
      simp_rw [intervalIntegral.integral_const_mul, integral_bvExp_int]
      have hite : ∀ m₂ ∈ Finset.Icc 1 M',
          (((ArithmeticFunction.moebius (n + m₁) : ℝ) * (ArithmeticFunction.moebius (n + m₂) : ℝ) : ℝ) : ℂ) *
            (if (if σ = 1 then (m₁ : ℤ) - (m₂ : ℤ) else (m₂ : ℤ) - (m₁ : ℤ)) = 0 then (1 : ℂ) else 0) =
          if m₂ = m₁ then (((ArithmeticFunction.moebius (n + m₁) : ℝ) ^ 2 : ℝ) : ℂ) else 0 := fun m₂ _ => by
        by_cases h : m₂ = m₁
        · subst h; simp only [sub_self, ite_self, ↓reduceIte, mul_one, sq]
        · have hnz : (if σ = 1 then (m₁ : ℤ) - (m₂ : ℤ) else (m₂ : ℤ) - (m₁ : ℤ)) ≠ 0 := by
            split_ifs <;> omega
          simp [h, hnz]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ m₁]; simp [hm₁]
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  have heq_r : ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 M', (ArithmeticFunction.moebius (n + m) : ℝ) ^ 2 := by exact_mod_cast hceq
  rw [heq_r]
  calc ∑ m ∈ Finset.Icc 1 M', (ArithmeticFunction.moebius (n + m) : ℝ) ^ 2
      ≤ ∑ _m ∈ Finset.Icc 1 M', (1 : ℝ) := Finset.sum_le_sum fun m _ => by
        have h1 := abs_moebius_real_le_one (n + m)
        nlinarith [sq_abs (ArithmeticFunction.moebius (n + m) : ℝ), abs_nonneg (ArithmeticFunction.moebius (n + m) : ℝ)]
    _ = (M' : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, show M' + 1 - 1 = M' by omega, nsmul_eq_mul, mul_one]

/-- Shift-averaging error for a bounded real sequence `f` (`|f n| ≤ 1`) over `Ioc ⌊N'⌋₊ ⌊2 N'⌋₊`. -/
lemma shift_avg_Ioc_err {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) {N' : ℝ} (_hN' : 0 ≤ N') {M' : ℕ}
    (hM' : 1 ≤ M') :
    |∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊, f n -
      (1 / (M' : ℝ)) * ∑ m ∈ Finset.Icc 1 M', ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊, f (n + m)| ≤
      2 * (M' : ℝ) := by
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'
  set A := ⌊N'⌋₊
  set B := ⌊2 * N'⌋₊
  have hshift_one : ∀ m ∈ Finset.Icc 1 M',
      |∑ n ∈ Finset.Ioc A B, f n - ∑ n ∈ Finset.Ioc A B, f (n + m)| ≤ 2 * (M' : ℝ) := fun m hm => by
    have hm_le : m ≤ M' := (Finset.mem_Icc.mp hm).2
    have himg : ∑ n ∈ Finset.Ioc A B, f (n + m) = ∑ k ∈ Finset.Ioc (A + m) (B + m), f k := by
      refine Finset.sum_bij (fun n _ => n + m)
        (fun n hn => Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega,
          by have := (Finset.mem_Ioc.mp hn).2; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - m, Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hk).1; omega,
          by have := (Finset.mem_Ioc.mp hk).2; omega⟩, by have := (Finset.mem_Ioc.mp hk).1; omega⟩)
        (fun _ _ => rfl)
    rw [himg]
    let S₁ := Finset.Ioc A B
    let S₂ := Finset.Ioc (A + m) (B + m)
    have hdiff : ∑ k ∈ S₁, f k - ∑ k ∈ S₂, f k =
        ∑ k ∈ S₁ \ S₂, f k - ∑ k ∈ S₂ \ S₁, f k := by
      have h1 : ∑ k ∈ S₁, f k = ∑ k ∈ S₁ ∩ S₂, f k + ∑ k ∈ S₁ \ S₂, f k := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ hx1 hx2 =>
          (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have h2 : ∑ k ∈ S₂, f k = ∑ k ∈ S₁ ∩ S₂, f k + ∑ k ∈ S₂ \ S₁, f k := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ hx1 hx2 =>
          (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      linarith
    rw [hdiff]
    have hsub1 : S₁ \ S₂ ⊆ Finset.Ioc A (A + m) := fun k hk => by
      have h1 := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hk).1
      have h2 := (Finset.mem_sdiff.mp hk).2
      rw [Finset.mem_Ioc] at h2 ⊢; omega
    have hsub2 : S₂ \ S₁ ⊆ Finset.Ioc B (B + m) := fun k hk => by
      have h1 := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hk).1
      have h2 := (Finset.mem_sdiff.mp hk).2
      rw [Finset.mem_Ioc] at h2 ⊢; omega
    have hb1 : |∑ k ∈ S₁ \ S₂, f k| ≤ (m : ℝ) := by
      calc _ ≤ ∑ k ∈ S₁ \ S₂, |f k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ((S₁ \ S₂).card : ℝ) := (Finset.sum_le_sum fun k _ => hf k).trans_eq (by simp)
        _ ≤ ((Finset.Ioc A (A + m)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub1
        _ = (m : ℝ) := by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
    have hb2 : |∑ k ∈ S₂ \ S₁, f k| ≤ (m : ℝ) := by
      calc _ ≤ ∑ k ∈ S₂ \ S₁, |f k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ((S₂ \ S₁).card : ℝ) := (Finset.sum_le_sum fun k _ => hf k).trans_eq (by simp)
        _ ≤ ((Finset.Ioc B (B + m)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub2
        _ = (m : ℝ) := by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
    have hm_r : (m : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hm_le
    calc |∑ k ∈ S₁ \ S₂, f k - ∑ k ∈ S₂ \ S₁, f k|
        ≤ |∑ k ∈ S₁ \ S₂, f k| + |∑ k ∈ S₂ \ S₁, f k| := abs_sub _ _
      _ ≤ 2 * (M' : ℝ) := by linarith
  have hrew : ∑ n ∈ Finset.Ioc A B, f n -
      (1 / (M' : ℝ)) * ∑ m ∈ Finset.Icc 1 M', ∑ n ∈ Finset.Ioc A B, f (n + m) =
      (1 / (M' : ℝ)) * ∑ m ∈ Finset.Icc 1 M', (∑ n ∈ Finset.Ioc A B, f n - ∑ n ∈ Finset.Ioc A B, f (n + m)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show M' + 1 - 1 = M' by omega,
      nsmul_eq_mul, mul_sub]; field_simp [hM'_pos.ne']
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hM'_pos)]
  calc (1 / (M' : ℝ)) * |∑ m ∈ Finset.Icc 1 M', (∑ n ∈ Finset.Ioc A B, f n - ∑ n ∈ Finset.Ioc A B, f (n + m))|
      ≤ (1 / (M' : ℝ)) * ∑ m ∈ Finset.Icc 1 M', |∑ n ∈ Finset.Ioc A B, f n - ∑ n ∈ Finset.Ioc A B, f (n + m)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (M' : ℝ)) * ∑ _m ∈ Finset.Icc 1 M', (2 * (M' : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift_one) (by positivity)
    _ = 2 * (M' : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, show M' + 1 - 1 = M' by omega, nsmul_eq_mul]
        field_simp [hM'_pos.ne']

/-- Pointwise circle-method split inequality (avoids measurable-set splitting):
for `q, a, b ≥ 0`, `ε > 0`, `q ≤ q_max`, `b ≤ b_max`,
`q * a * b ≤ ε * a * b + (q / ε)⁴ * q_max * a * b_max`. -/
lemma pointwise_circle_split {q a b q_max b_max ε : ℝ}
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε)
    (hqm : q ≤ q_max) (hbm : b ≤ b_max) :
    q * a * b ≤ ε * a * b + (q / ε) ^ 4 * q_max * a * b_max := by
  have hqm_nn : 0 ≤ q_max := hq.trans hqm
  have hbm_nn : 0 ≤ b_max := hb.trans hbm
  by_cases hle : q ≤ ε
  · have h1 : q * a * b ≤ ε * a * b := by
      have := mul_le_mul_of_nonneg_right hle (mul_nonneg ha hb); linarith
    have h2 : 0 ≤ (q / ε) ^ 4 * q_max * a * b_max := by positivity
    linarith
  · push Not at hle
    have hrat : 1 ≤ (q / ε) ^ 4 := one_le_pow₀ ((one_le_div hε).mpr hle.le)
    have h1 : q * a * b ≤ q_max * a * b_max := by
      have hqa : q * a ≤ q_max * a := mul_le_mul_of_nonneg_right hqm ha
      exact mul_le_mul hqa hbm hb (mul_nonneg hqm_nn ha)
    have h2 : q_max * a * b_max ≤ (q / ε) ^ 4 * q_max * a * b_max := by
      have := mul_le_mul_of_nonneg_right hrat (mul_nonneg (mul_nonneg hqm_nn ha) hbm_nn)
      linarith
    have h3 : 0 ≤ ε * a * b := by positivity
    linarith

set_option maxHeartbeats 600000 in
/-- **Single Dyadic Slice Circle-Method Bound (`dyadic_circle_method_slice_bound`):**
Given `D_M ⊆ Icc 1 M`, `|c d| ≤ 1`, fourth-moment bound `∫_0^1 ‖Q α‖⁴ ≤ B₄`, and uniform short
exponential sum bound `E_short` at length `M' = h * M`, for every `ε > 0`:
`|(1 / N') ∑_{d ∈ D_M} (c d / d) ∑_{N' < n ≤ 2 N'} μ(n) μ(n + h d)| ≤
  (2 * M' / N') * V_M + 6 * ε + (2 * V_M * M' * B₄ / ε⁴) * E_short`. -/
theorem dyadic_circle_method_slice_bound {h M : ℕ} {N' B₄ E_short ε : ℝ}
    (hh : 1 ≤ h) (hM : 1 ≤ M) (hN' : 32 ≤ N') (hε : 0 < ε) (hE_nn : 0 ≤ E_short)
    {D_M : Finset ℕ} (hD : ∀ d ∈ D_M, 1 ≤ d ∧ d ≤ M)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    (hQ4 : ∫ α in (0 : ℝ)..1,
      ‖∑ d ∈ D_M, ((c d / (d : ℝ) : ℝ) : ℂ) * bvExp ((d : ℝ) * α)‖ ^ 4 ≤ B₄)
    (hExp : ∀ α : ℝ,
      (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        ‖((1 / ((h * M : ℕ) : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc 1 (h * M),
          (ArithmeticFunction.moebius (n + m) : ℂ) * bvExp ((m : ℝ) * α)‖ ≤ E_short) :
    let V_M : ℝ := ∑ d ∈ D_M, (1 : ℝ) / (d : ℝ)
    |(1 / N') * ∑ d ∈ D_M, (c d / (d : ℝ)) *
      ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ)| ≤
      (2 * ((h * M : ℕ) : ℝ) / N') * V_M + 6 * ε +
      (2 * V_M * ((h * M : ℕ) : ℝ) * B₄ / ε ^ 4) * E_short := by
  intro V_M
  set M' : ℕ := h * M
  have hM'_pos : 1 ≤ M' := Nat.mul_pos hh hM
  have hM'_rpos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'_pos
  have hN'_pos : 0 < N' := by linarith
  have hVM_nn : 0 ≤ V_M := Finset.sum_nonneg fun _ _ => by positivity
  set I_N := Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊
  have hcard_IN : (I_N.card : ℝ) ≤ 2 * N' := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith [Nat.floor_le (show 0 ≤ 2 * N' by linarith), Nat.lt_floor_add_one N']
  -- Step 1: Shift-averaging
  let MainSum : ℝ := (1 / (M' : ℝ)) * ∑ n ∈ I_N, ∑ d ∈ D_M, (c d / (d : ℝ)) *
    ∑ m ∈ Finset.Icc 1 M', (ArithmeticFunction.moebius (n + m) : ℝ) *
      (ArithmeticFunction.moebius (n + m + h * d) : ℝ)
  have hshift_err : |(1 / N') * (∑ d ∈ D_M, (c d / (d : ℝ)) *
        ∑ n ∈ I_N, (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ)) -
      (1 / N') * MainSum| ≤ (2 * (M' : ℝ) / N') * V_M := by
    have hMain_swap : MainSum = ∑ d ∈ D_M, (c d / (d : ℝ)) *
        ((1 / (M' : ℝ)) * ∑ m ∈ Finset.Icc 1 M', ∑ n ∈ I_N,
          (ArithmeticFunction.moebius (n + m) : ℝ) * (ArithmeticFunction.moebius (n + m + h * d) : ℝ)) := by
      dsimp only [MainSum]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]; ring
    rw [hMain_swap, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hN'_pos)]
    calc (1 / N') * |∑ d ∈ D_M, ((c d / (d : ℝ)) *
              ∑ n ∈ I_N, (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ) -
            (c d / (d : ℝ)) * ((1 / (M' : ℝ)) * ∑ m ∈ Finset.Icc 1 M', ∑ n ∈ I_N,
              (ArithmeticFunction.moebius (n + m) : ℝ) * (ArithmeticFunction.moebius (n + m + h * d) : ℝ)))|
        ≤ (1 / N') * ∑ d ∈ D_M, |(c d / (d : ℝ)) *
            (∑ n ∈ I_N, (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ) -
              (1 / (M' : ℝ)) * ∑ m ∈ Finset.Icc 1 M', ∑ n ∈ I_N,
                (ArithmeticFunction.moebius (n + m) : ℝ) * (ArithmeticFunction.moebius (n + m + h * d) : ℝ))| := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (by positivity)
          exact Finset.sum_congr rfl fun d _ => by rw [← mul_sub]
      _ ≤ (1 / N') * ∑ d ∈ D_M, ((1 : ℝ) / (d : ℝ)) * (2 * (M' : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (by positivity)
          rw [abs_mul, abs_div, abs_of_nonneg (a := (d : ℝ)) (Nat.cast_nonneg d)]
          have hcd : |c d| / (d : ℝ) ≤ (1 : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right (hc d) (Nat.cast_nonneg d)
          have hmu_bd : ∀ n, |(ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ)| ≤ 1 := fun n => by
            rw [abs_mul]
            nlinarith [abs_moebius_real_le_one n, abs_moebius_real_le_one (n + h * d),
              abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (ArithmeticFunction.moebius (n + h * d) : ℝ)]
          exact mul_le_mul hcd (shift_avg_Ioc_err hmu_bd hN'_pos.le hM'_pos) (abs_nonneg _) (by positivity)
      _ = (2 * (M' : ℝ) / N') * V_M := by rw [← Finset.sum_mul]; ring
  -- Step 2: Circle-method integral representation
  let Q : ℝ → ℂ := fun α => ∑ d ∈ D_M, ((c d / (d : ℝ) : ℝ) : ℂ) * bvExp ((d : ℝ) * α)
  let Q_h : ℝ → ℂ := fun α => Q ((h : ℝ) * α)
  let F : ℕ → ℝ → ℂ := fun n α =>
    ∑ m ∈ Finset.Icc 1 M', (ArithmeticFunction.moebius (n + m) : ℂ) * bvExp ((m : ℝ) * α)
  let G : ℕ → ℝ → ℂ := fun n α =>
    ∑ k ∈ Finset.Icc 1 (2 * M'), (ArithmeticFunction.moebius (n + k) : ℂ) * bvExp (-((k : ℝ) * α))
  have hcont_sum : ∀ {s : Finset ℕ} {f : ℕ → ℝ → ℂ}, (∀ i ∈ s, Continuous (f i)) →
      Continuous (fun α => ∑ i ∈ s, f i α) := by
    intro s f hf; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have hrew : (fun α => ∑ i ∈ insert a s, f i α) = fun α => f a α + ∑ i ∈ s, f i α := by
        ext α; exact Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hQ_cont : Continuous Q := hcont_sum fun _ _ =>
    continuous_const.mul (by unfold bvExp; fun_prop)
  have hQh_cont : Continuous Q_h := hQ_cont.comp (continuous_const.mul continuous_id)
  have hF_cont : ∀ n, Continuous (F n) := fun n =>
    hcont_sum fun _ _ => continuous_const.mul (by unfold bvExp; fun_prop)
  have hG_cont : ∀ n, Continuous (G n) := fun n =>
    hcont_sum fun _ _ => continuous_const.mul (by unfold bvExp; fun_prop)
  have hQh_le : ∀ α : ℝ, ‖Q_h α‖ ≤ V_M := fun α => by
    dsimp only [Q_h, Q, V_M]
    calc _ ≤ ∑ d ∈ D_M, ‖((c d / (d : ℝ) : ℝ) : ℂ) * bvExp ((d : ℝ) * ((h : ℝ) * α))‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ D_M, (1 : ℝ) / (d : ℝ) := Finset.sum_le_sum fun d _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_bvExp, mul_one, abs_div,
            abs_of_nonneg (a := (d : ℝ)) (Nat.cast_nonneg d)]
          exact div_le_div_of_nonneg_right (hc d) (Nat.cast_nonneg d)
  have hG_le : ∀ n α, ‖G n α‖ ≤ 2 * (M' : ℝ) := fun n α => by
    dsimp only [G]
    calc _ ≤ ∑ k ∈ Finset.Icc 1 (2 * M'), ‖(ArithmeticFunction.moebius (n + k) : ℂ) * bvExp (-((k : ℝ) * α))‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 (2 * M'), (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          rw [norm_mul, norm_bvExp, mul_one]; exact norm_moebius_complex_le_one (n + k)
      _ = 2 * (M' : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, show 2 * M' + 1 - 1 = 2 * M' by omega, nsmul_eq_mul, mul_one]; push_cast; ring
  have hcircle_n : ∀ n : ℕ,
      ((∑ d ∈ D_M, (c d / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 M',
          (ArithmeticFunction.moebius (n + m) : ℝ) * (ArithmeticFunction.moebius (n + m + h * d) : ℝ) : ℝ) : ℂ) =
      ∫ α in (0 : ℝ)..1, Q_h α * F n α * G n α := fun n => by
    have hexp : ∀ α : ℝ, Q_h α * F n α * G n α =
        ∑ d ∈ D_M, ∑ m ∈ Finset.Icc 1 M', ∑ k ∈ Finset.Icc 1 (2 * M'),
          (((c d / (d : ℝ)) * (ArithmeticFunction.moebius (n + m) : ℝ) *
            (ArithmeticFunction.moebius (n + k) : ℝ) : ℝ) : ℂ) *
            bvExp ((((h * d + m : ℕ) : ℤ) - (k : ℤ) : ℤ) * α) := fun α => by
      dsimp only [Q_h, Q, F, G]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hb : bvExp ((d : ℝ) * ((h : ℝ) * α)) * bvExp ((m : ℝ) * α) * bvExp (-((k : ℝ) * α)) =
          bvExp ((((h * d + m : ℕ) : ℤ) - (k : ℤ) : ℤ) * α) := by
        rw [← bvExp_add, ← bvExp_add]; congr 1; push_cast; ring
      calc _ = (((c d / (d : ℝ) : ℝ) : ℂ) * (ArithmeticFunction.moebius (n + m) : ℂ) *
              (ArithmeticFunction.moebius (n + k) : ℂ)) *
              (bvExp ((d : ℝ) * ((h : ℝ) * α)) * bvExp ((m : ℝ) * α) * bvExp (-((k : ℝ) * α))) := by ring
        _ = _ := by rw [hb]; push_cast; rfl
    simp_rw [hexp]
    have hint_b : ∀ j : ℤ, IntervalIntegrable (fun α : ℝ => bvExp ((j : ℝ) * α)) volume 0 1 := fun j => by
      unfold bvExp; exact (Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 1
    rw [intervalIntegral_finset_sum_normed fun d _ =>
      intervalIntegrable_finset_sum_normed fun m _ =>
        intervalIntegrable_finset_sum_normed fun k _ => (hint_b _).const_mul _]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_sum,
      intervalIntegral_finset_sum_normed fun m _ =>
        intervalIntegrable_finset_sum_normed fun k _ => (hint_b _).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [intervalIntegral_finset_sum_normed fun k _ => (hint_b _).const_mul _]
    simp_rw [intervalIntegral.integral_const_mul, integral_bvExp_int]
    have hmem : h * d + m ∈ Finset.Icc 1 (2 * M') := by
      have hd_b := hD d hd; have hm_b := Finset.mem_Icc.mp hm
      have hhd_le : h * d ≤ M' := Nat.mul_le_mul_left h hd_b.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hite : ∀ k ∈ Finset.Icc 1 (2 * M'),
        (((c d / (d : ℝ)) * (ArithmeticFunction.moebius (n + m) : ℝ) * (ArithmeticFunction.moebius (n + k) : ℝ) : ℝ) : ℂ) *
          (if ((h * d + m : ℕ) : ℤ) - (k : ℤ) = 0 then (1 : ℂ) else 0) =
        if k = h * d + m then
          (((c d / (d : ℝ)) * (ArithmeticFunction.moebius (n + m) : ℝ) * (ArithmeticFunction.moebius (n + m + h * d) : ℝ) : ℝ) : ℂ)
        else 0 := fun k _ => by
      by_cases hk : k = h * d + m
      · subst hk; simp only [sub_self, ↓reduceIte, mul_one]; rw [show n + (h * d + m) = n + m + h * d by omega]
      · have hnz : ((h * d + m : ℕ) : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp only [hk, hnz, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ (h * d + m)]; simp only [hmem, ↓reduceIte]; push_cast; ring
  -- Step 3: Apply `pointwise_circle_split` inside `∫_0^1`
  have hMain_bd : |(1 / N') * MainSum| ≤ 6 * ε + (2 * V_M * (M' : ℝ) * B₄ / ε ^ 4) * E_short := by
    have hnorm_Main : |(1 / N') * MainSum| ≤
        (1 / (N' * (M' : ℝ))) * ∫ α in (0 : ℝ)..1,
          ∑ n ∈ I_N, ‖Q_h α‖ * ‖F n α‖ * ‖G n α‖ := by
      have h1 : |(1 / N') * MainSum| = (1 / (N' * (M' : ℝ))) *
          ‖∑ n ∈ I_N, ∫ α in (0 : ℝ)..1, Q_h α * F n α * G n α‖ := by
        dsimp only [MainSum]
        have hsum_c : ((∑ n ∈ I_N, ∑ d ∈ D_M, (c d / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 M',
              (ArithmeticFunction.moebius (n + m) : ℝ) * (ArithmeticFunction.moebius (n + m + h * d) : ℝ) : ℝ) : ℂ) =
            ∑ n ∈ I_N, ∫ α in (0 : ℝ)..1, Q_h α * F n α * G n α := by
          rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun n _ => hcircle_n n
        rw [← hsum_c, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, abs_mul,
          abs_of_pos (by positivity : 0 < 1 / N' * (1 / (M' : ℝ))), one_div_mul_one_div]
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∑ n ∈ I_N, ∫ α in (0 : ℝ)..1, Q_h α * F n α * G n α‖
          ≤ ∑ n ∈ I_N, ‖∫ α in (0 : ℝ)..1, Q_h α * F n α * G n α‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ I_N, ∫ α in (0 : ℝ)..1, ‖Q_h α * F n α * G n α‖ :=
            Finset.sum_le_sum fun n _ => intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ = ∫ α in (0 : ℝ)..1, ∑ n ∈ I_N, ‖Q_h α‖ * ‖F n α‖ * ‖G n α‖ := by
            rw [intervalIntegral_finset_sum_normed (f := fun n α => ‖Q_h α‖ * ‖F n α‖ * ‖G n α‖) fun n _ =>
              ((hQh_cont.norm.mul (hF_cont n).norm).mul (hG_cont n).norm).intervalIntegrable 0 1]
            exact Finset.sum_congr rfl fun n _ => intervalIntegral.integral_congr fun α _ => by rw [norm_mul, norm_mul]
    have hpt_split : ∀ α : ℝ, ∑ n ∈ I_N, ‖Q_h α‖ * ‖F n α‖ * ‖G n α‖ ≤
        (ε * ∑ n ∈ I_N, (‖F n α‖ ^ 2 + ‖G n α‖ ^ 2)) +
        ((2 * V_M * (M' : ℝ) ^ 2 * N' * E_short / ε ^ 4) * ‖Q_h α‖ ^ 4) := fun α => by
      have hsum_split : ∑ n ∈ I_N, ‖Q_h α‖ * ‖F n α‖ * ‖G n α‖ ≤
          (ε * ∑ n ∈ I_N, ‖F n α‖ * ‖G n α‖) +
          ((‖Q_h α‖ / ε) ^ 4 * V_M * (2 * (M' : ℝ)) * ∑ n ∈ I_N, ‖F n α‖) := by
        calc _ ≤ ∑ n ∈ I_N, (ε * ‖F n α‖ * ‖G n α‖ + (‖Q_h α‖ / ε) ^ 4 * V_M * ‖F n α‖ * (2 * (M' : ℝ))) :=
              Finset.sum_le_sum fun n _ =>
                pointwise_circle_split (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hε (hQh_le α) (hG_le n α)
          _ = _ := by
              rw [Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              · calc ∑ n ∈ I_N, (‖Q_h α‖ / ε) ^ 4 * V_M * ‖F n α‖ * (2 * (M' : ℝ))
                    = ∑ n ∈ I_N, ((‖Q_h α‖ / ε) ^ 4 * V_M * (2 * (M' : ℝ))) * ‖F n α‖ :=
                      Finset.sum_congr rfl fun _ _ => by ring
                  _ = ((‖Q_h α‖ / ε) ^ 4 * V_M * (2 * (M' : ℝ))) * ∑ n ∈ I_N, ‖F n α‖ :=
                      (Finset.mul_sum _ _ _).symm
      have hterm1 : ε * ∑ n ∈ I_N, ‖F n α‖ * ‖G n α‖ ≤ ε * ∑ n ∈ I_N, (‖F n α‖ ^ 2 + ‖G n α‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => by nlinarith [sq_nonneg (‖F n α‖ - ‖G n α‖)]) hε.le
      have hF_sum : ∑ n ∈ I_N, ‖F n α‖ ≤ N' * (M' : ℝ) * E_short := by
        have hex := hExp α
        have hrew_ex : (1 / N') * ∑ n ∈ I_N, ‖((1 / (M' : ℝ) : ℝ) : ℂ) * F n α‖ =
            (1 / (N' * (M' : ℝ))) * ∑ n ∈ I_N, ‖F n α‖ := by
          have h1 : ∀ n ∈ I_N, ‖((1 / (M' : ℝ) : ℝ) : ℂ) * F n α‖ = (1 / (M' : ℝ)) * ‖F n α‖ := fun n _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div]
        rw [hrew_ex, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hex
        linarith
      have hterm2 : (‖Q_h α‖ / ε) ^ 4 * V_M * (2 * (M' : ℝ)) * ∑ n ∈ I_N, ‖F n α‖ ≤
          (2 * V_M * (M' : ℝ) ^ 2 * N' * E_short / ε ^ 4) * ‖Q_h α‖ ^ 4 := by
        have hmul := mul_le_mul_of_nonneg_left hF_sum (show 0 ≤ (‖Q_h α‖ / ε) ^ 4 * V_M * (2 * (M' : ℝ)) by positivity)
        refine hmul.trans_eq ?_
        rw [div_pow]; ring
      linarith
    have hint_lhs : IntervalIntegrable (fun α => ∑ n ∈ I_N, ‖Q_h α‖ * ‖F n α‖ * ‖G n α‖) volume 0 1 :=
      intervalIntegrable_finset_sum_normed (f := fun n α => ‖Q_h α‖ * ‖F n α‖ * ‖G n α‖) fun n _ =>
        ((hQh_cont.norm.mul (hF_cont n).norm).mul (hG_cont n).norm).intervalIntegrable 0 1
    have hint_r1 : IntervalIntegrable (fun α => ε * ∑ n ∈ I_N, (‖F n α‖ ^ 2 + ‖G n α‖ ^ 2)) volume 0 1 :=
      (intervalIntegrable_finset_sum_normed (f := fun n α => ‖F n α‖ ^ 2 + ‖G n α‖ ^ 2) fun n _ =>
        (((hF_cont n).norm.pow 2).add ((hG_cont n).norm.pow 2)).intervalIntegrable 0 1).const_mul ε
    have hint_r2 : IntervalIntegrable (fun α => (2 * V_M * (M' : ℝ) ^ 2 * N' * E_short / ε ^ 4) * ‖Q_h α‖ ^ 4) volume 0 1 :=
      (continuous_const.mul (hQh_cont.norm.pow 4)).intervalIntegrable 0 1
    have hint_mono := intervalIntegral.integral_mono_on zero_le_one hint_lhs (hint_r1.add hint_r2) (fun α _ => hpt_split α)
    rw [intervalIntegral.integral_add hint_r1 hint_r2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint_mono
    have hint_t1 : ∫ α in (0 : ℝ)..1, ∑ n ∈ I_N, (‖F n α‖ ^ 2 + ‖G n α‖ ^ 2) ≤ 6 * N' * (M' : ℝ) := by
      rw [intervalIntegral_finset_sum_normed (f := fun n α => ‖F n α‖ ^ 2 + ‖G n α‖ ^ 2) fun n _ =>
        (((hF_cont n).norm.pow 2).add ((hG_cont n).norm.pow 2)).intervalIntegrable 0 1]
      have hterm_n : ∀ n ∈ I_N, ∫ α in (0 : ℝ)..1, (‖F n α‖ ^ 2 + ‖G n α‖ ^ 2) ≤ 3 * (M' : ℝ) := fun n _ => by
        rw [intervalIntegral.integral_add (f := fun α => ‖F n α‖ ^ 2) (g := fun α => ‖G n α‖ ^ 2)
          (((hF_cont n).norm.pow 2).intervalIntegrable 0 1)
          (((hG_cont n).norm.pow 2).intervalIntegrable 0 1)]
        have hF2 : ∫ α in (0 : ℝ)..1, ‖F n α‖ ^ 2 ≤ (M' : ℝ) := by
          simpa [F] using parseval_Icc_moebius_le n M' 1 (Or.inl rfl)
        have hG2 : ∫ α in (0 : ℝ)..1, ‖G n α‖ ^ 2 ≤ (2 * M' : ℕ) := by
          simpa [G, neg_one_mul] using parseval_Icc_moebius_le n (2 * M') (-1) (Or.inr rfl)
        push_cast at hG2; linarith
      calc _ ≤ ∑ _n ∈ I_N, (3 * (M' : ℝ)) := Finset.sum_le_sum hterm_n
        _ = (I_N.card : ℝ) * (3 * (M' : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * N') * (3 * (M' : ℝ)) := mul_le_mul_of_nonneg_right hcard_IN (by positivity)
        _ = 6 * N' * (M' : ℝ) := by ring
    have hint_t2 : ∫ α in (0 : ℝ)..1, ‖Q_h α‖ ^ 4 ≤ B₄ := by
      have hper : ∀ x : ℝ, ‖Q (x + 1)‖ ^ 4 = ‖Q x‖ ^ 4 := fun x => by
        congr 2; dsimp only [Q]; refine Finset.sum_congr rfl fun d _ => ?_
        congr 1; rw [mul_add, mul_one, bvExp_add_nat]
      have heq := integral_comp_mul_nat_periodic hper (fun a b => (hQ_cont.norm.pow 4).intervalIntegrable a b) hh
      exact heq.le.trans hQ4
    calc |(1 / N') * MainSum|
        ≤ (1 / (N' * (M' : ℝ))) *
            (ε * (6 * N' * (M' : ℝ)) + (2 * V_M * (M' : ℝ) ^ 2 * N' * E_short / ε ^ 4) * B₄) :=
          hnorm_Main.trans (mul_le_mul_of_nonneg_left
            (hint_mono.trans (add_le_add (mul_le_mul_of_nonneg_left hint_t1 hε.le)
              (mul_le_mul_of_nonneg_left hint_t2 (by positivity)))) (by positivity))
      _ = 6 * ε + (2 * V_M * (M' : ℝ) * B₄ / ε ^ 4) * E_short := by
          field_simp [hN'_pos.ne', hM'_rpos.ne', hε.ne']
  have htri := abs_add_le
    ((1 / N') * MainSum)
    ((1 / N') * (∑ d ∈ D_M, (c d / (d : ℝ)) *
        ∑ n ∈ I_N, (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ)) -
      (1 / N') * MainSum)
  rw [add_sub_cancel] at htri
  linarith [htri, hshift_err, hMain_bd]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `pointwise_circle_split` at `q = 2, a = 1, b = 3, q_max = 4, b_max = 5, ε = 1`. -/
example : (2 : ℝ) * 1 * 3 ≤ 1 * 1 * 3 + (2 / 1) ^ 4 * 4 * 1 * 5 :=
  pointwise_circle_split (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end BallotBessel.ChowlaShell
