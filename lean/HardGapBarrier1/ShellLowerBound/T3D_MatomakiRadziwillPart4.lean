/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Parseval
import HardGapBarrier1.ShellLowerBound.T3D_MatomakiRadziwillPart3

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł–Tao Major-Arc Bound under RH (`T3D_MatomakiRadziwillPart4`)

Contains `exists_mr_uniform_mod`, `exists_mr_uniform_le_Q0`, and `mrt_major_arc_mu_rh`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory
open OpenAI.PrimeGaps

/-- Uniform MR short-interval `L²` bound over all Dirichlet characters of a fixed modulus `q ≥ 1`. -/
lemma exists_mr_uniform_mod (hRH : RiemannHypothesis) (q : ℕ) [NeZero q] (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧
      ∀ H : ℝ, H₀ ≤ H →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            ∀ χ : DirichletCharacter ℂ q,
              (1 / X) * ∫ x in Set.Icc X (2 * X),
                ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊,
                  (ArithmeticFunction.moebius n : ℂ) * χ n‖ ^ 2 ≤ ε := by
  have hall := fun χ : DirichletCharacter ℂ q => mr_short_interval_mu_chi hRH χ ε hε
  choose Hc hHc4 hHc using hall
  let H₀ : ℝ := 4 + ∑ χ : DirichletCharacter ℂ q, Hc χ
  have hH₀_ge : ∀ χ, Hc χ ≤ H₀ := fun χ => by
    have hnn : ∀ ψ : DirichletCharacter ℂ q, 0 ≤ Hc ψ := fun ψ => by linarith [hHc4 ψ]
    have hle := Finset.single_le_sum (fun ψ _ => hnn ψ) (Finset.mem_univ χ)
    dsimp only [H₀]; linarith
  have hH₀_4 : 4 ≤ H₀ := by
    have hnn : 0 ≤ ∑ χ : DirichletCharacter ℂ q, Hc χ :=
      Finset.sum_nonneg fun ψ _ => by linarith [hHc4 ψ]
    dsimp only [H₀]; linarith
  refine ⟨H₀, hH₀_4, fun H hH => ?_⟩
  have hXall := fun χ : DirichletCharacter ℂ q => hHc χ H ((hH₀_ge χ).trans hH)
  choose Xc hXc16 hXc using hXall
  let X₀ : ℝ := 16 + ∑ χ : DirichletCharacter ℂ q, Xc χ
  have hX₀_ge : ∀ χ, Xc χ ≤ X₀ := fun χ => by
    have hnn : ∀ ψ : DirichletCharacter ℂ q, 0 ≤ Xc ψ := fun ψ => by linarith [hXc16 ψ]
    have hle := Finset.single_le_sum (fun ψ _ => hnn ψ) (Finset.mem_univ χ)
    dsimp only [X₀]; linarith
  have hX₀_16 : 16 ≤ X₀ := by
    have hnn : 0 ≤ ∑ χ : DirichletCharacter ℂ q, Xc χ :=
      Finset.sum_nonneg fun ψ _ => by linarith [hXc16 ψ]
    dsimp only [X₀]; linarith
  exact ⟨X₀, hX₀_16, fun X hX χ => hXc χ X ((hX₀_ge χ).trans hX)⟩

/-- Uniform MR short-interval `L²` bound over all moduli `1 ≤ q ≤ Q₀` and all characters mod `q`. -/
lemma exists_mr_uniform_le_Q0 (hRH : RiemannHypothesis) (Q₀ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧
      ∀ H : ℝ, H₀ ≤ H →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            ∀ (q : ℕ) [NeZero q], q ≤ Q₀ →
              ∀ χ : DirichletCharacter ℂ q,
                (1 / X) * ∫ x in Set.Icc X (2 * X),
                  ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊,
                    (ArithmeticFunction.moebius n : ℂ) * χ n‖ ^ 2 ≤ ε := by
  induction Q₀ with
  | zero =>
    refine ⟨4, le_rfl, fun _ _ => ⟨16, le_rfl, fun _ _ q hq0 hle => ?_⟩⟩
    exact absurd (Nat.eq_zero_of_le_zero hle) hq0.out
  | succ Q ih =>
    obtain ⟨H₁, hH₁4, hIH⟩ := ih
    have : NeZero (Q + 1) := ⟨Nat.succ_ne_zero Q⟩
    obtain ⟨H₂, hH₂4, hStep⟩ := exists_mr_uniform_mod hRH (Q + 1) ε hε
    refine ⟨max H₁ H₂, hH₁4.trans (le_max_left _ _), fun H hH => ?_⟩
    obtain ⟨X₁, hX₁16, hX₁⟩ := hIH H ((le_max_left _ _).trans hH)
    obtain ⟨X₂, hX₂16, hX₂⟩ := hStep H ((le_max_right _ _).trans hH)
    refine ⟨max X₁ X₂, hX₁16.trans (le_max_left _ _), fun X hX q hq0 hqle χ => ?_⟩
    by_cases hqeq : q = Q + 1
    · subst hqeq
      exact hX₂ X ((le_max_right _ _).trans hX) χ
    · exact hX₁ X ((le_max_left _ _).trans hX) q (by omega) χ


/-- **Major-Arc Matomäki–Radziwiłł Bound under RH (`mrt_major_arc_mu_rh`):**
Uniformly over all `1 ≤ q ≤ Q₀` and `|α - a / q| ≤ Q₀ / (q * H)`, the dyadic `L¹` average
of the twisted short Möbius sum is `≤ ε`. -/
theorem mrt_major_arc_mu_rh (hRH : RiemannHypothesis) {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ H : ℕ, H₀ ≤ H →
        ∃ Y₀ : ℝ, 16 ≤ Y₀ ∧
          ∀ Y : ℝ, Y₀ ≤ Y →
            ∀ (α : ℝ) (a : ℤ) (q : ℕ),
              1 ≤ q → q ≤ Q₀ → |α - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * (H : ℝ)) →
              (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
                ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
                  (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ ε := by
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := Nat.cast_pos.mpr hQ₀
  set K : ℕ := ⌈60 * (Q₀ : ℝ) / ε⌉₊ + 1
  have hK_ge1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_ge1
  set ε_χ : ℝ := (ε / (16 * (Q₀ : ℝ) ^ 2)) ^ 2
  have hε_χ_pos : 0 < ε_χ := by positivity
  obtain ⟨H_mr, hHmr4, hMR⟩ := exists_mr_uniform_le_Q0 hRH Q₀ ε_χ hε_χ_pos
  set L_min : ℕ := max (⌈(Q₀ : ℝ) * max H_mr (64 * (Q₀ : ℝ) ^ 2 / ε)⌉₊ + 1) 4
  set H₀ : ℕ := max (max (K * L_min) (⌈16 * (K : ℝ) / ε⌉₊ + 1)) 4
  refine ⟨H₀, le_max_right _ _, fun H hH => ?_⟩
  have hH_ge4 : 4 ≤ H := (le_max_right _ _).trans hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set L : ℕ := H / K
  have hL_ge : L_min ≤ L := by
    have h1 : K * L_min ≤ H := ((le_max_left _ _).trans (le_max_left _ _)).trans hH
    exact (Nat.le_div_iff_mul_le hK_ge1).mpr (by rw [Nat.mul_comm]; exact h1)
  have hL_ge4 : 4 ≤ L := (le_max_right _ _).trans hL_ge
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_div_ge : ∀ d : ℕ, 1 ≤ d → d ≤ Q₀ →
      max H_mr (64 * (Q₀ : ℝ) ^ 2 / ε) ≤ (L : ℝ) / (d : ℝ) := fun d hd hdQ => by
    have h1 : (Q₀ : ℝ) * max H_mr (64 * (Q₀ : ℝ) ^ 2 / ε) ≤ (L : ℝ) := by
      have hceil := Nat.le_ceil ((Q₀ : ℝ) * max H_mr (64 * (Q₀ : ℝ) ^ 2 / ε))
      have hceil_le : ⌈(Q₀ : ℝ) * max H_mr (64 * (Q₀ : ℝ) ^ 2 / ε)⌉₊ ≤ L :=
        (Nat.le_succ _).trans ((le_max_left _ 4).trans hL_ge)
      have hle : (⌈(Q₀ : ℝ) * max H_mr (64 * (Q₀ : ℝ) ^ 2 / ε)⌉₊ : ℝ) ≤ (L : ℝ) :=
        Nat.cast_le.mpr hceil_le
      linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [le_div_iff₀ hd_pos]
    have hmul : max H_mr (64 * (Q₀ : ℝ) ^ 2 / ε) * (d : ℝ) ≤ max H_mr (64 * (Q₀ : ℝ) ^ 2 / ε) * (Q₀ : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hdQ) (by positivity)
    linarith
  -- Choose uniform `X₀` over all `d ∈ Icc 1 Q₀`
  have hXall : ∀ d ∈ Finset.Icc 1 Q₀, ∃ Xd : ℝ, 16 ≤ Xd ∧
      ∀ X : ℝ, Xd ≤ X → ∀ (q : ℕ) [NeZero q], q ≤ Q₀ → ∀ χ : DirichletCharacter ℂ q,
        (1 / X) * ∫ x in Set.Icc X (2 * X),
          ‖((1 / ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
            ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (L : ℝ) / (d : ℝ)⌋₊,
              (ArithmeticFunction.moebius n : ℂ) * χ n‖ ^ 2 ≤ ε_χ := fun d hd => by
    have hI := Finset.mem_Icc.mp hd
    exact hMR ((L : ℝ) / (d : ℝ)) ((le_max_left _ _).trans (hL_div_ge d hI.1 hI.2))
  choose Xf hXf using fun d : {d : ℕ // d ∈ Finset.Icc 1 Q₀} => hXall d.1 d.2
  let X_max : ℝ := 16 + ∑ d : {d : ℕ // d ∈ Finset.Icc 1 Q₀}, Xf d
  have hX_ge : ∀ (d : ℕ) (hd : d ∈ Finset.Icc 1 Q₀), Xf ⟨d, hd⟩ ≤ X_max := fun d hd => by
    have hnn : ∀ d' : {d : ℕ // d ∈ Finset.Icc 1 Q₀}, 0 ≤ Xf d' := fun d' => by linarith [(hXf d').1]
    have hle := Finset.single_le_sum (fun d' _ => hnn d') (Finset.mem_univ ⟨d, hd⟩)
    dsimp only [X_max]; linarith
  set Y₀ : ℝ := max (max 16 ((Q₀ : ℝ) * X_max)) (64 * (Q₀ : ℝ) ^ 2 * ((H : ℝ) + 4) / ε)
  refine ⟨Y₀, (le_max_left _ _).trans (le_max_left _ _), fun Y hY α a q hq1 hqQ happrox => ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hY_ge16 : 16 ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY
  have hY_pos : 0 < Y := by linarith
  have hcard_Y : ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) ≤ 2 * Y := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith [Nat.floor_le (show 0 ≤ 2 * Y by linarith), Nat.lt_floor_add_one Y]
  -- Apply `major_arc_pointwise_split` to each `n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊` and sum
  have hpt := fun n : ℕ =>
    major_arc_pointwise_split (H := H) (K := K) (q := q) (n := n) (α := α) (a := a) (Q₀ := Q₀)
      (by omega) hK_ge1 (by omega) happrox
  have hsum_step : (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
        (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
      2 * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ) + (K : ℝ) / (H : ℝ)) +
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
        (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
            ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
              (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := by
    have h1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) => hpt n
    have hconst : (1 / Y) * ∑ _n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ) + (K : ℝ) / (H : ℝ)) ≤
        2 * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ) + (K : ℝ) / (H : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hdiv : (1 / Y) * ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) ≤ 2 := by
        calc _ ≤ (1 / Y) * (2 * Y) := mul_le_mul_of_nonneg_left hcard_Y (by positivity)
          _ = 2 := by field_simp [hY_pos.ne']
      exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    have hswap : (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
          ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
            ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
              (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ =
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
          (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
            ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
              ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                  ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / Y), mul_assoc, Finset.sum_comm]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
    have hsum_add : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        ((2 * Real.pi * (Q₀ : ℝ) / (K : ℝ) + (K : ℝ) / (H : ℝ)) +
          (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
            ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
              ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                  ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                (ArithmeticFunction.moebius m' : ℂ) * χ m'‖) =
        (∑ _n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ) + (K : ℝ) / (H : ℝ))) +
        ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
            ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
              ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                  ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := Finset.sum_add_distrib
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / Y by positivity)
    rw [hsum_add, mul_add, hswap] at hmul
    linarith
  -- Bound each inner term `(k, r, χ)` via shifting `n ↦ n + k * L` + `discrete_short_avg_le_sqrt_l2`
  have hterm_bd : ∀ k ∈ Finset.range K, ∀ r ∈ Finset.range q, ∀ χ : DirichletCharacter ℂ q,
      (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
          ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
              ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
            (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ ≤
      ε / (4 * (Q₀ : ℝ) ^ 2) := fun k hk r _ χ => by
    set d : ℕ := Nat.gcd r q
    have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right r (by omega)
    have hd_le_q : d ≤ q := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right r q)
    have hd_le_Q : d ≤ Q₀ := hd_le_q.trans hqQ
    have hd_mem : d ∈ Finset.Icc 1 Q₀ := Finset.mem_Icc.mpr ⟨hd_pos, hd_le_Q⟩
    have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    set L' : ℝ := (L : ℝ) / (d : ℝ)
    have hL'_ge : max H_mr (64 * (Q₀ : ℝ) ^ 2 / ε) ≤ L' := hL_div_ge d hd_pos hd_le_Q
    have hL'_ge4 : 4 ≤ L' := hHmr4.trans ((le_max_left _ _).trans hL'_ge)
    have hL'_pos : 0 < L' := by linarith
    have ha_bd : ∀ m : ℕ, ‖(ArithmeticFunction.moebius m : ℂ) * χ m‖ ≤ 1 := fun m => by
      rw [norm_mul]
      have h1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
        by_cases hsq : Squarefree m
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      have h2 : ‖χ m‖ ≤ 1 := norm_dirichletChar_le_one χ m
      calc ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖χ m‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    let g : ℕ → ℝ := fun m =>
      ‖((1 / L' : ℝ) : ℂ) * ∑ m' ∈ Finset.Ioc ⌊(m : ℝ) / (d : ℝ)⌋₊ ⌊(m : ℝ) / (d : ℝ) + L'⌋₊,
        (ArithmeticFunction.moebius m' : ℂ) * χ m'‖
    have hg_le2 : ∀ m : ℕ, g m ≤ 2 := fun m => by
      dsimp only [g]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsum : ‖∑ m' ∈ Finset.Ioc ⌊(m : ℝ) / (d : ℝ)⌋₊ ⌊(m : ℝ) / (d : ℝ) + L'⌋₊,
          (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ ≤
          ((Finset.Ioc ⌊(m : ℝ) / (d : ℝ)⌋₊ ⌊(m : ℝ) / (d : ℝ) + L'⌋₊).card : ℝ) := by
        calc _ ≤ ∑ m' ∈ Finset.Ioc _ _, ‖(ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := norm_sum_le _ _
          _ ≤ ∑ _m' ∈ Finset.Ioc _ _, (1 : ℝ) := Finset.sum_le_sum fun m' _ => ha_bd m'
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.Ioc ⌊(m : ℝ) / (d : ℝ)⌋₊ ⌊(m : ℝ) / (d : ℝ) + L'⌋₊).card : ℝ) ≤ L' + 1 := by
        rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
        linarith [Nat.floor_le (show 0 ≤ (m : ℝ) / (d : ℝ) + L' by positivity),
          Nat.lt_floor_add_one ((m : ℝ) / (d : ℝ))]
      calc (1 / L') * _ ≤ (1 / L') * (L' + 1) := mul_le_mul_of_nonneg_left (hsum.trans hcard) (by positivity)
        _ = 1 + 1 / L' := by field_simp [hL'_pos.ne']
        _ ≤ 2 := by have : 1 / L' ≤ 1 := (div_le_one hL'_pos).mpr (by linarith); linarith
    -- Rewrite integrand as `g (n + k * L)` and shift `n ↦ n + k * L`
    have hshift : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g (n + k * L) ≤
        (∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g m) + 2 * (H : ℝ) := by
      have hkL_le : k * L ≤ H := by
        have hklt : k < K := Finset.mem_range.mp hk
        exact (Nat.mul_le_mul_right L hklt.le).trans (Nat.mul_div_le H K)
      have hre : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g (n + k * L) =
          ∑ m ∈ Finset.Ioc (⌊Y⌋₊ + k * L) (⌊2 * Y⌋₊ + k * L), g m := by
        refine Finset.sum_bij (fun n _ => n + k * L) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Ioc] at hn ⊢; omega
        · intro n₁ _ n₂ _ heq; omega
        · intro m hm; simp only [Finset.mem_Ioc] at hm
          exact ⟨m - k * L, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hre]
      have hsub : Finset.Ioc (⌊Y⌋₊ + k * L) (⌊2 * Y⌋₊ + k * L) ⊆
          Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ ∪ Finset.Ioc ⌊2 * Y⌋₊ (⌊2 * Y⌋₊ + k * L) := fun m hm => by
        simp only [Finset.mem_Ioc, Finset.mem_union] at hm ⊢; omega
      have hdisj : Disjoint (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (Finset.Ioc ⌊2 * Y⌋₊ (⌊2 * Y⌋₊ + k * L)) :=
        Finset.disjoint_left.mpr fun m h1 h2 => by
          have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      calc ∑ m ∈ Finset.Ioc (⌊Y⌋₊ + k * L) (⌊2 * Y⌋₊ + k * L), g m
          ≤ ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ ∪ Finset.Ioc ⌊2 * Y⌋₊ (⌊2 * Y⌋₊ + k * L), g m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
        _ = (∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g m) + ∑ m ∈ Finset.Ioc ⌊2 * Y⌋₊ (⌊2 * Y⌋₊ + k * L), g m :=
            Finset.sum_union hdisj
        _ ≤ (∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g m) + 2 * (H : ℝ) := by
            gcongr
            calc ∑ m ∈ Finset.Ioc ⌊2 * Y⌋₊ (⌊2 * Y⌋₊ + k * L), g m
                ≤ ∑ _m ∈ Finset.Ioc ⌊2 * Y⌋₊ (⌊2 * Y⌋₊ + k * L), (2 : ℝ) := Finset.sum_le_sum fun m _ => hg_le2 m
              _ = ((Finset.Ioc ⌊2 * Y⌋₊ (⌊2 * Y⌋₊ + k * L)).card : ℝ) * 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = ((k * L : ℕ) : ℝ) * 2 := by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
              _ ≤ (H : ℝ) * 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hkL_le) (by norm_num)
              _ = 2 * (H : ℝ) := by ring
    have hmatch : ∀ n : ℕ,
        ‖((1 / ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
          ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (d : ℝ)⌋₊
              ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (d : ℝ)⌋₊,
            (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ = g (n + k * L) := fun n => by
      dsimp only [g, L']; rw [add_div]
    have hrew : (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
          ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
              ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
            (ArithmeticFunction.moebius m' : ℂ) * χ m'‖) =
        ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g (n + k * L) :=
      Finset.sum_congr rfl fun n _ => hmatch n
    rw [hrew]
    -- Apply `discrete_short_avg_le_sqrt_l2` and `hXf`
    have hYd_ge : Xf ⟨d, hd_mem⟩ ≤ Y / (d : ℝ) := by
      have hQX : (Q₀ : ℝ) * X_max ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hY
      rw [le_div_iff₀ hd_posR]
      calc Xf ⟨d, hd_mem⟩ * (d : ℝ) ≤ X_max * (Q₀ : ℝ) :=
            mul_le_mul (hX_ge d hd_mem) (by exact_mod_cast hd_le_Q) hd_posR.le (by linarith [(hXf ⟨d, hd_mem⟩).1, hX_ge d hd_mem])
        _ = (Q₀ : ℝ) * X_max := by ring
        _ ≤ Y := hQX
    have hY_ge16d : 16 * (d : ℝ) ≤ Y := by
      have h1 : 16 ≤ Y / (d : ℝ) := (hXf ⟨d, hd_mem⟩).1.trans hYd_ge
      exact (le_div_iff₀ hd_posR).mp h1
    have hdisc := discrete_short_avg_le_sqrt_l2 (L' := L') (fun m => (ArithmeticFunction.moebius m : ℂ) * χ m)
      ha_bd hd_pos hY_ge16d (by linarith : 1 ≤ L')
    have hL2 := (hXf ⟨d, hd_mem⟩).2 (Y / (d : ℝ)) hYd_ge q hqQ χ
    have hsqrt_bd : Real.sqrt ((1 / (Y / (d : ℝ))) * ∫ x in Set.Icc (Y / (d : ℝ)) (2 * (Y / (d : ℝ))),
        ‖((1 / L' : ℝ) : ℂ) * ∑ m' ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊,
          (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ ^ 2) ≤ ε / (16 * (Q₀ : ℝ) ^ 2) := by
      calc _ ≤ Real.sqrt ε_χ := Real.sqrt_le_sqrt hL2
        _ = ε / (16 * (Q₀ : ℝ) ^ 2) := Real.sqrt_sq (by positivity)
    have h4L' : 4 / L' ≤ ε / (16 * (Q₀ : ℝ) ^ 2) := by
      have h1 : 64 * (Q₀ : ℝ) ^ 2 / ε ≤ L' := (le_max_right _ _).trans hL'_ge
      rw [div_le_div_iff₀ hL'_pos (by positivity)]
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    have hY_err : (4 + 2 * (H : ℝ)) / Y ≤ ε / (16 * (Q₀ : ℝ) ^ 2) := by
      have h1 : 64 * (Q₀ : ℝ) ^ 2 * ((H : ℝ) + 4) / ε ≤ Y := (le_max_right _ _).trans hY
      rw [div_le_div_iff₀ hY_pos (by positivity)]
      have h2 := (div_le_iff₀ hε).mp h1
      nlinarith [sq_pos_of_pos hQ₀_pos]
    calc (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g (n + k * L)
        ≤ (1 / Y) * ((∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g m) + 2 * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hshift (by positivity)
      _ = (1 / Y) * (∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g m) + 2 * (H : ℝ) / Y := by ring
      _ ≤ (Real.sqrt ((1 / (Y / (d : ℝ))) * ∫ x in Set.Icc (Y / (d : ℝ)) (2 * (Y / (d : ℝ))),
            ‖((1 / L' : ℝ) : ℂ) * ∑ m' ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊,
              (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ ^ 2) + 4 / L' + 4 / Y) + 2 * (H : ℝ) / Y := by
          gcongr
      _ = Real.sqrt _ + 4 / L' + (4 + 2 * (H : ℝ)) / Y := by ring
      _ ≤ ε / (16 * (Q₀ : ℝ) ^ 2) + ε / (16 * (Q₀ : ℝ) ^ 2) + ε / (16 * (Q₀ : ℝ) ^ 2) := by linarith
      _ ≤ ε / (4 * (Q₀ : ℝ) ^ 2) := by
          rw [show ε / (16 * (Q₀ : ℝ) ^ 2) + ε / (16 * (Q₀ : ℝ) ^ 2) + ε / (16 * (Q₀ : ℝ) ^ 2) =
            3 * ε / (16 * (Q₀ : ℝ) ^ 2) by ring, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos hQ₀_pos]
  -- Sum `hterm_bd` over `k, r, χ` and combine with the `2 * (2π Q₀ / K + K / H)` terms
  have hchar_card : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ (Q₀ : ℝ) := by
    have hsum := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := q) (a := (1 : ZMod q))
      isUnit_one (1 : ZMod q)
    have h1x : ∀ x : DirichletCharacter ℂ q, x (1 : ZMod q)⁻¹ * x 1 = 1 := fun x => by simp
    simp_rw [h1x] at hsum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte] at hsum
    have hcard_eq : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      exact_mod_cast hsum
    have h1 : Fintype.card (DirichletCharacter ℂ q) ≤ q := hcard_eq.le.trans (Nat.totient_le q)
    exact_mod_cast h1.trans hqQ
  have htriple : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
      (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
          ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
              ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
            (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ ≤ ε / 4 := by
    calc _ ≤ (1 / (K : ℝ)) * ∑ _k ∈ Finset.range K, ∑ _r ∈ Finset.range q, ∑ _χ : DirichletCharacter ℂ q,
              (ε / (4 * (Q₀ : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun r hr =>
              Finset.sum_le_sum fun χ _ => hterm_bd k hk r hr χ) (by positivity)
      _ = (q : ℝ) * (Fintype.card (DirichletCharacter ℂ q) : ℝ) * (ε / (4 * (Q₀ : ℝ) ^ 2)) := by
            simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
            field_simp [hK_pos.ne']
      _ ≤ (Q₀ : ℝ) * (Q₀ : ℝ) * (ε / (4 * (Q₀ : ℝ) ^ 2)) := by
            have hqR : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hqQ
            gcongr
      _ = ε / 4 := by field_simp [hQ₀_pos.ne']
  have hK_err : 2 * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) ≤ ε / 2 := by
    have hK_ge : 60 * (Q₀ : ℝ) / ε ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈60 * (Q₀ : ℝ) / ε⌉₊ ≤ K))
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    calc 2 * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ))
        ≤ 2 * (2 * 4 * (Q₀ : ℝ) / (60 * (Q₀ : ℝ) / ε)) := by gcongr
      _ = 16 * ε / 60 := by field_simp [hQ₀_pos.ne', hε.ne']; ring
      _ ≤ ε / 2 := by linarith
  have hH_err : 2 * ((K : ℝ) / (H : ℝ)) ≤ ε / 4 := by
    have hH_ge : 16 * (K : ℝ) / ε ≤ (H : ℝ) :=
      (Nat.le_ceil _).trans (by
        have h1 : ⌈16 * (K : ℝ) / ε⌉₊ + 1 ≤ H := ((le_max_right _ _).trans (le_max_left _ _)).trans hH
        exact_mod_cast (by omega : ⌈16 * (K : ℝ) / ε⌉₊ ≤ H))
    calc 2 * ((K : ℝ) / (H : ℝ)) ≤ 2 * ((K : ℝ) / (16 * (K : ℝ) / ε)) := by gcongr
      _ = ε / 8 := by field_simp [hK_pos.ne', hε.ne']; ring
      _ ≤ ε / 4 := by linarith
  linarith

/-- Non-vacuity witness for `T3D_MatomakiRadziwillPart4`. -/
example (hRH : RiemannHypothesis) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H → ∃ Y₀ : ℝ, 16 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ (α : ℝ) (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ 1 → |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (H : ℝ)) →
        (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
            (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ 1 :=
  mrt_major_arc_mu_rh hRH (by norm_num) 1 (by norm_num)

end HardGapBarrier1.ShellLowerBound
