/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.ExpSumHelpers
import BallotBessel.ShortExpSum.MinorArcsVino

/-!
# Dyadic Prime-Block 2nd-Moment Minor-Arc Bound (`MinorArcsDyadic`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) 2nd-moment Cauchy–Schwarz +
Vinogradov bound for a single dyadic prime block `[P, P']` (`dyadic_prime_block_minor_arc`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset BallotBessel.NonPretentious

namespace BallotBessel.ShortExpSum


private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * ∑ j ∈ s, f j + ∑ j ∈ s, f j ^ 2 := fun i _ => by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [h2]; ring
  linarith

private lemma dyadic_final_sqrt_bound {N' H P S₂ E_v : ℝ}
    (hN' : 0 ≤ N') (hH : 0 ≤ H) (hP : 0 < P) (hEv : 0 ≤ E_v)
    (hS2 : S₂ ≤ 32 * N' * H ^ 2 + 320 * N' * H ^ 2 * P * E_v) :
    Real.sqrt ((3 * N' / P) * S₂) ≤ 32 * N' * H * (1 / Real.sqrt P + Real.sqrt E_v) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (3 * N' / P) * S₂ ≤ 96 * (N' ^ 2 * H ^ 2 / P) + 960 * (N' ^ 2 * H ^ 2 * E_v) := by
    have hmul := mul_le_mul_of_nonneg_left hS2 (show 0 ≤ 3 * N' / P by positivity)
    have hrw : (3 * N' / P) * (32 * N' * H ^ 2 + 320 * N' * H ^ 2 * P * E_v) =
        96 * (N' ^ 2 * H ^ 2 / P) + 960 * (N' ^ 2 * H ^ 2 * E_v) := by field_simp [hP.ne']; ring
    linarith
  have h2 : (32 * N' * H * (1 / Real.sqrt P + Real.sqrt E_v)) ^ 2 =
      1024 * (N' ^ 2 * H ^ 2 / P) + 1024 * (N' ^ 2 * H ^ 2 * (2 * (1 / Real.sqrt P) * Real.sqrt E_v)) +
      1024 * (N' ^ 2 * H ^ 2 * E_v) := by
    rw [mul_pow, add_sq, div_pow, one_pow, Real.sq_sqrt hP.le, Real.sq_sqrt hEv]; ring
  rw [h2]
  have hnn1 : 0 ≤ N' ^ 2 * H ^ 2 / P := by positivity
  have hnn2 : 0 ≤ N' ^ 2 * H ^ 2 * E_v := by positivity
  have hnn3 : 0 ≤ N' ^ 2 * H ^ 2 * (2 * (1 / Real.sqrt P) * Real.sqrt E_v) := by positivity
  linarith

/-- Single dyadic prime-block 2nd-moment bound (`MinorArcs` core):
for `2 ≤ P ≤ P' ≤ 2 * P`, `P' ≤ H`, `16 ≤ N'`, `16 ≤ H ≤ N'`, `1 ≤ q`, `Nat.Coprime a.natAbs q`,
`|α - a / q| ≤ 1 / q^2`, and any 1-bounded `θ : ℕ → ℂ` and `b : ℕ → ℂ`:
`‖∑ m ∈ Icc 1 (⌊2 * N' + H⌋₊ / P), b m * ∑ p ∈ (Icc P P').filter Nat.Prime, eReal (α * (p * m)) * (∑ n ∈ Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊, if n < p * m ∧ p * m ≤ n + H then θ n else 0)‖`
`≤ 32 * N' * (H : ℝ) * (1 / Real.sqrt P + (1 / q + (P * (1 + Real.log q)) / H + 1 / P + (q * (1 + Real.log q)) / H)^(1/2))`. -/
lemma dyadic_prime_block_minor_arc {P P' H q : ℕ} {a : ℤ} {N' α : ℝ}
    (hP : 2 ≤ P) (hPP' : P ≤ P') (hP'2 : P' ≤ 2 * P) (hP'H : P' ≤ H)
    (hN' : 16 ≤ N') (hH16 : 16 ≤ H) (hHN' : (H : ℝ) ≤ N')
    (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    {b θ : ℕ → ℂ} (hb : ∀ m, ‖b m‖ ≤ 1) (hθ : ∀ n, ‖θ n‖ ≤ 1) :
    let Pr := (Finset.Icc P P').filter Nat.Prime
    let M_max := ⌊2 * N' + (H : ℝ)⌋₊ / P
    let w : ℕ → ℂ := fun k => ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊, if n < k ∧ k ≤ n + H then θ n else 0
    ‖∑ m ∈ Finset.Icc 1 M_max, b m * ∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)‖ ≤
      32 * N' * (H : ℝ) *
        (1 / Real.sqrt (P : ℝ) +
          Real.sqrt (1 / (q : ℝ) + (P : ℝ) * (1 + Real.log (q : ℝ)) / (H : ℝ) +
            1 / (P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) / (H : ℝ))) := by
  intro Pr M_max w
  have hN'_pos : 0 < N' := by linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hMmax_le : (M_max : ℝ) ≤ 3 * N' / (P : ℝ) := by
    have h1 : (M_max : ℝ) * (P : ℝ) ≤ (⌊2 * N' + (H : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊2 * N' + (H : ℝ)⌋₊ P
    have h2 : (⌊2 * N' + (H : ℝ)⌋₊ : ℝ) ≤ 2 * N' + (H : ℝ) := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hP_pos).mpr (by linarith)
  -- Cauchy–Schwarz over `m ∈ Icc 1 M_max`
  set S₂ : ℝ := ∑ m ∈ Finset.Icc 1 M_max, ‖∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)‖ ^ 2
  have hCS : ‖∑ m ∈ Finset.Icc 1 M_max, b m * ∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)‖ ≤
      Real.sqrt ((3 * N' / (P : ℝ)) * S₂) := by
    have h1 : ‖∑ m ∈ Finset.Icc 1 M_max, b m * ∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)‖ ≤
        ∑ m ∈ Finset.Icc 1 M_max, ‖∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb m)
    have h2 := sq_sum_le_card_mul_sum_sq' (Finset.Icc 1 M_max)
      (fun m => ‖∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)‖)
    rw [Nat.card_Icc] at h2
    have hcard : ((M_max + 1 - 1 : ℕ) : ℝ) = (M_max : ℝ) := by simp
    rw [hcard] at h2
    have h3 : (‖∑ m ∈ Finset.Icc 1 M_max, b m * ∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)‖) ^ 2 ≤
        (3 * N' / (P : ℝ)) * S₂ := by
      calc _ ≤ (∑ m ∈ Finset.Icc 1 M_max, ‖∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (M_max : ℝ) * S₂ := h2
        _ ≤ (3 * N' / (P : ℝ)) * S₂ := mul_le_mul_of_nonneg_right hMmax_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact Real.le_sqrt_of_sq_le h3
  -- Expand `S₂ = ∑_{p₁, p₂ ∈ Pr} ∑_{n₁, n₂ ∈ I_N} θ(n₁) conj(θ(n₂)) ∑_{m ∈ I(p₁,p₂,n₁,n₂)} eReal(α(p₁ - p₂) m)`
  set I_N := Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊
  have hIN_card : (I_N.card : ℝ) ≤ 2 * N' := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith [Nat.floor_le (show 0 ≤ 2 * N' by linarith), Nat.lt_floor_add_one N']
  have hS2_expand : S₂ ≤ ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr, ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
      ‖∑ m ∈ (Finset.Icc 1 M_max).filter (fun m => n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H ∧ n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H),
        eReal (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * (m : ℝ))‖ := by
    have hpt : ∀ m ∈ Finset.Icc 1 M_max,
        (‖∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)‖ ^ 2 : ℝ) =
        (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr, ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
          if n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H ∧ n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H then
            θ n₁ * starRingEnd ℂ (θ n₂) * eReal (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * (m : ℝ))
          else 0).re := fun m _ => by
      have hsqC : ((‖∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)‖ ^ 2 : ℝ) : ℂ) =
          (∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)) *
          starRingEnd ℂ (∑ p ∈ Pr, eReal (α * ((p * m : ℕ) : ℝ)) * w (p * m)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re hsqC
      rw [Complex.ofReal_re] at hre; rw [hre]; congr 1
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      have hconj_e : starRingEnd ℂ (eReal (α * ((p₂ * m : ℕ) : ℝ))) = eReal (-(α * ((p₂ * m : ℕ) : ℝ))) := by
        unfold eReal
        rw [← Complex.exp_conj]
        congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Complex.ofReal_neg]; ring
      have he_mul : eReal (α * ((p₁ * m : ℕ) : ℝ)) * starRingEnd ℂ (eReal (α * ((p₂ * m : ℕ) : ℝ))) =
          eReal (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * (m : ℝ)) := by
        rw [hconj_e, ← eReal_add]; congr 1; push_cast; ring
      rw [map_mul, show (eReal (α * ((p₁ * m : ℕ) : ℝ)) * w (p₁ * m)) *
            (starRingEnd ℂ (eReal (α * ((p₂ * m : ℕ) : ℝ))) * starRingEnd ℂ (w (p₂ * m))) =
          (w (p₁ * m) * starRingEnd ℂ (w (p₂ * m))) *
            (eReal (α * ((p₁ * m : ℕ) : ℝ)) * starRingEnd ℂ (eReal (α * ((p₂ * m : ℕ) : ℝ)))) by ring,
        he_mul]
      dsimp only [w]
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      by_cases h1 : n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H <;> by_cases h2 : n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H
      · simp only [h1, h2, and_self, ↓reduceIte]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    dsimp only [S₂]
    rw [Finset.sum_congr rfl hpt, ← Complex.re_sum]
    have hswap : ∑ m ∈ Finset.Icc 1 M_max, ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr, ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
          (if n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H ∧ n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H then
            θ n₁ * starRingEnd ℂ (θ n₂) * eReal (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * (m : ℝ)) else 0) =
        ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr, ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
          (θ n₁ * starRingEnd ℂ (θ n₂)) *
            ∑ m ∈ (Finset.Icc 1 M_max).filter (fun m => n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H ∧ n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H),
              eReal (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * (m : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
    rw [hswap]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ _ => ?_)))))
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hθ12 : ‖θ n₁‖ * ‖θ n₂‖ ≤ 1 := (mul_le_mul (hθ n₁) (hθ n₂) (norm_nonneg _) zero_le_one).trans (by norm_num)
    exact mul_le_of_le_one_left (norm_nonneg _) hθ12
  -- For fixed `p₁, p₂ ∈ Pr`, bound the `(n₁, n₂)` sum using interval length `≤ 2 * H / P`
  -- and at most `4 * H` values of `n₂` per `n₁`!
  have hpair_bd : ∀ p₁ ∈ Pr, ∀ p₂ ∈ Pr,
      ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
        ‖∑ m ∈ (Finset.Icc 1 M_max).filter (fun m => n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H ∧ n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H),
          eReal (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * (m : ℝ))‖ ≤
      (8 * N' * (H : ℝ)) * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) := by
    intro p₁ hp₁ p₂ hp₂
    have hp1I := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1
    have hp2I := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1
    have hp1_pos : 0 < p₁ := by omega
    have hp2_pos : 0 < p₂ := by omega
    -- Each nonempty `m`-filter is an interval `Ioc L R` of length `≤ 2 * H / P`
    have hm_bound : ∀ n₁ n₂ : ℕ,
        ‖∑ m ∈ (Finset.Icc 1 M_max).filter (fun m => n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H ∧ n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H),
          eReal (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * (m : ℝ))‖ ≤
        minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) := by
      intro n₁ n₂
      set L := max (n₁ / p₁) (n₂ / p₂)
      set R := min M_max (min ((n₁ + H) / p₁) ((n₂ + H) / p₂))
      have heq_Ioc : (Finset.Icc 1 M_max).filter (fun m => n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H ∧ n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H) =
          Finset.Ioc L R := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, L, R, max_lt_iff, le_min_iff]
        have h1 : n₁ < p₁ * m ↔ n₁ / p₁ < m := by rw [mul_comm, ← Nat.div_lt_iff_lt_mul hp1_pos]
        have h2 : p₁ * m ≤ n₁ + H ↔ m ≤ (n₁ + H) / p₁ := by rw [mul_comm, ← Nat.le_div_iff_mul_le hp1_pos]
        have h3 : n₂ < p₂ * m ↔ n₂ / p₂ < m := by rw [mul_comm, ← Nat.div_lt_iff_lt_mul hp2_pos]
        have h4 : p₂ * m ≤ n₂ + H ↔ m ≤ (n₂ + H) / p₂ := by rw [mul_comm, ← Nat.le_div_iff_mul_le hp2_pos]
        rw [h1, h2, h3, h4]
        constructor
        · rintro ⟨⟨_, hmM⟩, a1, a2, a3, a4⟩; exact ⟨⟨a1, a3⟩, hmM, a2, a4⟩
        · rintro ⟨⟨a1, a3⟩, hmM, a2, a4⟩
          exact ⟨⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) a1), hmM⟩, a1, a2, a3, a4⟩
      rw [heq_Ioc]
      refine norm_geom_sum_eReal_Ioc ?_
      have hRL : R - L ≤ H / p₁ + 1 := by
        have hRle : R ≤ (n₁ + H) / p₁ := (min_le_right _ _).trans (min_le_left _ _)
        have hLge : n₁ / p₁ ≤ L := le_max_left _ _
        have hdiv : (n₁ + H) / p₁ ≤ n₁ / p₁ + H / p₁ + 1 := by
          have h1 := Nat.div_add_mod n₁ p₁
          have h2 := Nat.div_add_mod H p₁
          have h3 := Nat.mod_lt n₁ hp1_pos
          have h4 := Nat.mod_lt H hp1_pos
          have h5 : n₁ + H < p₁ * (n₁ / p₁ + H / p₁ + 2) := by nlinarith
          have h6 := (Nat.div_lt_iff_lt_mul hp1_pos).mpr (by rw [mul_comm]; exact h5)
          omega
        exact Nat.sub_le_of_le_add (hRle.trans (hdiv.trans (by
          calc n₁ / p₁ + H / p₁ + 1 = (H / p₁ + 1) + n₁ / p₁ := by omega
            _ ≤ (H / p₁ + 1) + L := Nat.add_le_add_left hLge _)))
      have hHp1 : ((H / p₁ : ℕ) : ℝ) ≤ (H : ℝ) / (P : ℝ) := by
        have h1 : ((H / p₁ : ℕ) : ℝ) ≤ (H : ℝ) / (p₁ : ℝ) :=
          (le_div_iff₀ (by exact_mod_cast hp1_pos)).mpr (by exact_mod_cast Nat.div_mul_le_self H p₁)
        exact h1.trans (div_le_div_of_nonneg_left hH_pos.le hP_pos (by exact_mod_cast hp1I.1))
      have h1le : (1 : ℝ) ≤ (H : ℝ) / (P : ℝ) := (one_le_div hP_pos).mpr (by exact_mod_cast (by omega : P ≤ H))
      calc ((R - L : ℕ) : ℝ) ≤ ((H / p₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hRL
        _ = ((H / p₁ : ℕ) : ℝ) + 1 := by push_cast; ring
        _ ≤ 2 * (H : ℝ) / (P : ℝ) := by linarith [show 2 * (H : ℝ) / (P : ℝ) = (H : ℝ) / (P : ℝ) + (H : ℝ) / (P : ℝ) by ring]
    -- For each `n₁ ∈ I_N`, only `n₂ ∈ Icc (p₂ * n₁ / p₁ - H) (p₂ * (n₁ + H) / p₁ + 1)` have a nonempty `m`-filter!
    have hn1_bd : ∀ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
        ‖∑ m ∈ (Finset.Icc 1 M_max).filter (fun m => n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H ∧ n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H),
          eReal (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * (m : ℝ))‖ ≤
        (4 * (H : ℝ)) * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) := by
      intro n₁ _
      set lo := p₂ * n₁ / p₁ - H
      set hi := p₂ * (n₁ + H) / p₁ + 1
      have hzero : ∀ n₂ ∈ I_N, n₂ ∉ Finset.Icc lo hi →
          (Finset.Icc 1 M_max).filter (fun m => n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H ∧ n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H) = ∅ := by
        intro n₂ _ hnot
        rw [Finset.filter_eq_empty_iff]
        rintro m _ ⟨h1, h2, h3, h4⟩
        apply hnot; rw [Finset.mem_Icc]
        have hlo1 : p₂ * n₁ < p₁ * (n₂ + H) := by nlinarith
        have hlo2 : p₂ * n₁ / p₁ ≤ n₂ + H := (Nat.div_le_iff_le_mul_add_pred hp1_pos).mpr (by nlinarith)
        have hhi1 : p₁ * n₂ < p₂ * (n₁ + H) := by nlinarith
        have hhi2 : n₂ ≤ p₂ * (n₁ + H) / p₁ :=
          (Nat.le_div_iff_mul_le hp1_pos).mpr (by rw [mul_comm]; exact hhi1.le)
        dsimp only [lo, hi]; omega
      have hcard_lh : (Finset.Icc lo hi).card ≤ 4 * H := by
        rw [Nat.card_Icc]
        have hgap : p₂ * (n₁ + H) / p₁ ≤ p₂ * n₁ / p₁ + 2 * H + 1 := by
          have hp2le : p₂ ≤ 2 * p₁ := by omega
          have h1 := Nat.div_add_mod (p₂ * n₁) p₁
          have h2 := Nat.mod_lt (p₂ * n₁) hp1_pos
          have h3 : p₂ * (n₁ + H) < p₁ * (p₂ * n₁ / p₁ + 2 * H + 2) := by nlinarith
          have h4 := (Nat.div_lt_iff_lt_mul hp1_pos).mpr (by rw [mul_comm]; exact h3)
          omega
        dsimp only [lo, hi]; omega
      calc ∑ n₂ ∈ I_N, ‖∑ m ∈ (Finset.Icc 1 M_max).filter (fun m => n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H ∧ n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H),
              eReal (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * (m : ℝ))‖
          = ∑ n₂ ∈ I_N.filter (· ∈ Finset.Icc lo hi),
              ‖∑ m ∈ (Finset.Icc 1 M_max).filter (fun m => n₁ < p₁ * m ∧ p₁ * m ≤ n₁ + H ∧ n₂ < p₂ * m ∧ p₂ * m ≤ n₂ + H),
                eReal (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * (m : ℝ))‖ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
            split_ifs with hmem
            · rfl
            · rw [hzero n₂ hn₂ hmem, Finset.sum_empty, norm_zero]
        _ ≤ ∑ _n₂ ∈ I_N.filter (· ∈ Finset.Icc lo hi),
              minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) :=
            Finset.sum_le_sum fun n₂ _ => hm_bound n₁ n₂
        _ = ((I_N.filter (· ∈ Finset.Icc lo hi)).card : ℝ) *
              minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (H : ℝ)) * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (minDistKernel_nonneg (by positivity) _)
            have hc : (I_N.filter (· ∈ Finset.Icc lo hi)).card ≤ (Finset.Icc lo hi).card :=
              Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
            exact_mod_cast hc.trans hcard_lh
    calc ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, _
        ≤ ∑ _n₁ ∈ I_N, (4 * (H : ℝ)) * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) :=
          Finset.sum_le_sum hn1_bd
      _ = (I_N.card : ℝ) * ((4 * (H : ℝ)) * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * N') * ((4 * (H : ℝ)) * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hIN_card (mul_nonneg (by positivity) (minDistKernel_nonneg (by positivity) _))
      _ = (8 * N' * (H : ℝ)) * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) := by ring
  -- Split `∑_{p₁, p₂ ∈ Pr}` into diagonal `p₁ = p₂` and off-diagonal `d = |p₁ - p₂| ∈ Icc 1 P`
  have hPr_card : (Pr.card : ℝ) ≤ 2 * (P : ℝ) := by
    have hc : Pr.card ≤ (Finset.Icc P P').card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at hc; exact_mod_cast (by omega : Pr.card ≤ 2 * P)
  have hsum_pr : ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr,
        minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) ≤
      4 * (H : ℝ) + 4 * (P : ℝ) * ∑ d ∈ Finset.Icc 1 P, minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ)) := by
    have hsplit_diag : ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr,
          minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) =
        (∑ p ∈ Pr, minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p : ℤ) - (p : ℤ) : ℤ) : ℝ))) +
        (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (· ≠ p₁),
          minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not Pr (· = p₁)]
      have h1 : Pr.filter (· = p₁) = {p₁} := by
        ext p₂; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hp₁, h⟩⟩
      rw [h1, Finset.sum_singleton]
    rw [hsplit_diag]
    have hdiag_le : ∑ p ∈ Pr, minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p : ℤ) - (p : ℤ) : ℤ) : ℝ)) ≤ 4 * (H : ℝ) := by
      calc _ ≤ ∑ _p ∈ Pr, (2 * (H : ℝ) / (P : ℝ)) := Finset.sum_le_sum fun _ _ => minDistKernel_le_left _ _
        _ = (Pr.card : ℝ) * (2 * (H : ℝ) / (P : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (P : ℝ)) * (2 * (H : ℝ) / (P : ℝ)) := mul_le_mul_of_nonneg_right hPr_card (by positivity)
        _ = 4 * (H : ℝ) := by field_simp [hP_pos.ne']; ring
    have hoff_le : ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (· ≠ p₁),
          minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) ≤
        4 * (P : ℝ) * ∑ d ∈ Finset.Icc 1 P, minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ)) := by
      have hrew_abs : ∀ p₁ ∈ Pr, ∀ p₂ ∈ Pr.filter (· ≠ p₁),
          minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) =
          ∑ d ∈ Finset.Icc 1 P, if (p₁ : ℤ) - (p₂ : ℤ) = (d : ℤ) ∨ (p₂ : ℤ) - (p₁ : ℤ) = (d : ℤ) then
            minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ)) else 0 := by
        intro p₁ hp₁ p₂ hp₂
        have hp1I := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1
        have hp2I := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
        have hne : p₂ ≠ p₁ := (Finset.mem_filter.mp hp₂).2
        set d₀ : ℕ := ((p₁ : ℤ) - (p₂ : ℤ)).natAbs
        have hd0_mem : d₀ ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨by dsimp only [d₀]; omega, by dsimp only [d₀]; omega⟩
        have hite_eq : ∀ d ∈ Finset.Icc 1 P,
            ((p₁ : ℤ) - (p₂ : ℤ) = (d : ℤ) ∨ (p₂ : ℤ) - (p₁ : ℤ) = (d : ℤ)) ↔ d = d₀ := fun d hd => by
          have := Finset.mem_Icc.mp hd; dsimp only [d₀]; omega
        rw [Finset.sum_congr rfl fun d hd => if_congr (hite_eq d hd) rfl rfl, Finset.sum_ite_eq' (Finset.Icc 1 P) d₀]
        simp only [hd0_mem, ↓reduceIte]
        have hdist_eq : distToInt (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) = distToInt (α * (d₀ : ℝ)) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) = (d₀ : ℝ) := by
              have : (p₁ : ℤ) - (p₂ : ℤ) = (d₀ : ℤ) := by dsimp only [d₀]; omega
              exact_mod_cast this
            rw [h1]
          · have h1 : (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) = -(d₀ : ℝ) := by
              have : (p₁ : ℤ) - (p₂ : ℤ) = -(d₀ : ℤ) := by dsimp only [d₀]; omega
              exact_mod_cast this
            rw [h1, mul_neg, distToInt_neg]
        unfold minDistKernel; rw [hdist_eq]
      rw [Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ => hrew_abs p₁ hp₁ p₂ hp₂]
      trans (∑ p₁ ∈ Pr, ∑ d ∈ Finset.Icc 1 P, ∑ p₂ ∈ Pr.filter (· ≠ p₁),
        if (p₁ : ℤ) - (p₂ : ℤ) = (d : ℤ) ∨ (p₂ : ℤ) - (p₁ : ℤ) = (d : ℤ) then
          minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ)) else 0)
      · exact (Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm).le
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        have hper_p1 : ∀ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (· ≠ p₁),
            (if (p₁ : ℤ) - (p₂ : ℤ) = (d : ℤ) ∨ (p₂ : ℤ) - (p₁ : ℤ) = (d : ℤ) then
              minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ)) else 0) ≤
            2 * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ)) := fun p₁ _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (minDistKernel_nonneg (by positivity) _)
          have hsub : (Pr.filter (· ≠ p₁)).filter (fun p₂ : ℕ => (p₁ : ℤ) - (p₂ : ℤ) = (d : ℤ) ∨ (p₂ : ℤ) - (p₁ : ℤ) = (d : ℤ)) ⊆
              ({p₁ - d, p₁ + d} : Finset ℕ) := by
            intro p₂ hp₂
            have hor := (Finset.mem_filter.mp hp₂).2
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          have hc : ((Pr.filter (· ≠ p₁)).filter (fun p₂ : ℕ => (p₁ : ℤ) - (p₂ : ℤ) = (d : ℤ) ∨ (p₂ : ℤ) - (p₁ : ℤ) = (d : ℤ))).card ≤ 2 := by
            have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
            simp only [Finset.card_singleton] at h1; exact h1
          exact_mod_cast hc
        calc ∑ p₁ ∈ Pr, _ ≤ ∑ _p₁ ∈ Pr, (2 * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ))) :=
              Finset.sum_le_sum hper_p1
          _ = (Pr.card : ℝ) * (2 * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (P : ℝ)) * (2 * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ))) :=
              mul_le_mul_of_nonneg_right hPr_card (mul_nonneg (by norm_num) (minDistKernel_nonneg (by positivity) _))
          _ = 4 * (P : ℝ) * minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ)) := by ring
    linarith
  -- Apply `vinogradov_min_sum_bound` and combine!
  set E_v : ℝ := 1 / (q : ℝ) + (P : ℝ) * (1 + Real.log (q : ℝ)) / (H : ℝ) +
      1 / (P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) / (H : ℝ)
  have hEv_nn : 0 ≤ E_v := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    dsimp only [E_v]; positivity
  have hvino := vinogradov_min_sum_bound (P := P) hq hcop (A := 2 * (H : ℝ) / (P : ℝ)) (by positivity) happrox
  have hS2_le : S₂ ≤ 32 * N' * (H : ℝ) ^ 2 + 320 * N' * (H : ℝ) ^ 2 * (P : ℝ) * E_v := by
    have hv_exp : (P : ℝ) * (((P : ℝ) / (q : ℝ) + 1) * (5 * (2 * (H : ℝ) / (P : ℝ)) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
        10 * (H : ℝ) * (P : ℝ) * E_v := by
      have hlog_nn : 0 ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ (q : ℝ))]
      have heq : (P : ℝ) * (((P : ℝ) / (q : ℝ) + 1) * (5 * (2 * (H : ℝ) / (P : ℝ)) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)))) =
          (H : ℝ) * (P : ℝ) * (10 * (1 / (q : ℝ)) + 2 * ((P : ℝ) * (1 + Real.log (q : ℝ)) / (H : ℝ)) +
            10 * (1 / (P : ℝ)) + 2 * ((q : ℝ) * (1 + Real.log (q : ℝ)) / (H : ℝ))) := by
        field_simp [hP_pos.ne', hq_pos.ne', hH_pos.ne']; ring
      rw [heq]; dsimp only [E_v]
      nlinarith [show (0 : ℝ) ≤ (H : ℝ) * (P : ℝ) by positivity,
        show (0 : ℝ) ≤ (P : ℝ) * (1 + Real.log (q : ℝ)) / (H : ℝ) by positivity,
        show (0 : ℝ) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) / (H : ℝ) by positivity]
    have h1 : S₂ ≤ (8 * N' * (H : ℝ)) * (4 * (H : ℝ) +
        4 * (P : ℝ) * ∑ d ∈ Finset.Icc 1 P, minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ))) := by
      refine hS2_expand.trans ((Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => hpair_bd p₁ hp₁ p₂ hp₂).trans ?_)
      simp_rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum_pr (by positivity)
    have h2 : 4 * (P : ℝ) * ∑ d ∈ Finset.Icc 1 P, minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ)) ≤
        40 * (H : ℝ) * (P : ℝ) * E_v := by
      calc _ ≤ 4 * ((P : ℝ) * (((P : ℝ) / (q : ℝ) + 1) * (5 * (2 * (H : ℝ) / (P : ℝ)) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))))) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvino hP_pos.le) (by norm_num)
        _ ≤ 4 * (10 * (H : ℝ) * (P : ℝ) * E_v) := mul_le_mul_of_nonneg_left hv_exp (by norm_num)
        _ = _ := by ring
    have h3 : (8 * N' * (H : ℝ)) * (4 * (H : ℝ) +
        4 * (P : ℝ) * ∑ d ∈ Finset.Icc 1 P, minDistKernel (2 * (H : ℝ) / (P : ℝ)) (α * (d : ℝ))) ≤
        (8 * N' * (H : ℝ)) * (4 * (H : ℝ) + 40 * (H : ℝ) * (P : ℝ) * E_v) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)
    have h4 : (8 * N' * (H : ℝ)) * (4 * (H : ℝ) + 40 * (H : ℝ) * (P : ℝ) * E_v) =
        32 * N' * (H : ℝ) ^ 2 + 320 * N' * (H : ℝ) ^ 2 * (P : ℝ) * E_v := by ring
    exact h1.trans (h3.trans_eq h4)
  exact hCS.trans (dyadic_final_sqrt_bound hN'_pos.le hH_pos.le hP_pos hEv_nn hS2_le)

/-- Concrete non-vacuity witness for `MinorArcsDyadic`. -/
example :
    ‖∑ m ∈ Finset.Icc 1 (⌊2 * (16 : ℝ) + (16 : ℝ)⌋₊ / 2),
      (1 : ℂ) * ∑ p ∈ (Finset.Icc 2 3).filter Nat.Prime,
        eReal ((1 / 5 : ℝ) * ((p * m : ℕ) : ℝ)) *
          (∑ n ∈ Finset.Ioc ⌊(16 : ℝ)⌋₊ ⌊2 * (16 : ℝ)⌋₊, if n < p * m ∧ p * m ≤ n + 16 then (1 : ℂ) else 0)‖ ≤
    32 * (16 : ℝ) * (16 : ℝ) *
      (1 / Real.sqrt (2 : ℝ) +
        Real.sqrt (1 / (5 : ℝ) + (2 : ℝ) * (1 + Real.log (5 : ℝ)) / (16 : ℝ) +
          1 / (2 : ℝ) + (5 : ℝ) * (1 + Real.log (5 : ℝ)) / (16 : ℝ))) :=
  dyadic_prime_block_minor_arc (P := 2) (P' := 3) (H := 16) (q := 5) (a := 1) (N' := 16) (α := 1 / 5)
    (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by norm_num)
    (by omega) (by decide) (by simp) (fun _ => by simp) (fun _ => by simp)

end BallotBessel.ShortExpSum
