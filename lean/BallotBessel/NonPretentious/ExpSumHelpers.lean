/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Exponential Sum Helpers & Taylor Expansion of `log(1 + u)` (`ExpSumHelpers`)

Pure-Mathlib analytic helpers for the Korobov–Vinogradov exponential-sum bound and Richert's
bound (`B22TT25NonPretentious.ExpSumHelpers`):
1. `eReal x = exp(2π i x)`, distance to nearest integer `distToInt`, geometric sum bound
   `norm_geom_sum_eReal_Icc_symm`, and reciprocal-distance sum `sum_geomBound_le`.
2. Exact Taylor remainder bound for `log(1 + u)` (`log_one_add_taylor_bound`).
-/

namespace BallotBessel.NonPretentious

open Complex Real Finset

/-- Standard additive character `e(x) = exp(2π i x)` on `ℝ`. -/
noncomputable def eReal (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * I * (x : ℂ))

lemma norm_eReal (x : ℝ) : ‖eReal x‖ = 1 := by
  unfold eReal
  rw [show 2 * ↑Real.pi * I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eReal_add (x y : ℝ) : eReal (x + y) = eReal x * eReal y := by
  unfold eReal; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eReal_sub (x y : ℝ) : eReal (x - y) = eReal x / eReal y := by
  unfold eReal; rw [← Complex.exp_sub]; congr 1; push_cast; ring

lemma eReal_intCast (n : ℤ) : eReal (n : ℝ) = 1 := by
  unfold eReal
  rw [show 2 * ↑Real.pi * I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * ↑Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma eReal_add_int (x : ℝ) (n : ℤ) : eReal (x + (n : ℝ)) = eReal x := by
  rw [eReal_add, eReal_intCast, mul_one]

/-- Lipschitz bound `‖eReal x - eReal y‖ ≤ 2π |x - y|`. -/
lemma norm_eReal_sub_le (x y : ℝ) : ‖eReal x - eReal y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : eReal x - eReal y = eReal y * (eReal (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eReal_add, add_sub_cancel]
  rw [hfac, norm_mul, norm_eReal, one_mul]
  have h1 : eReal (x - y) - 1 =
      Complex.exp (((Real.pi * (x - y) : ℝ) : ℂ) * I) *
        (Complex.exp (((Real.pi * (x - y) : ℝ) : ℂ) * I) -
          Complex.exp (((-(Real.pi * (x - y)) : ℝ) : ℂ) * I)) := by
    unfold eReal
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have : ((Real.pi * (x - y) : ℝ) : ℂ) * I + ((-(Real.pi * (x - y)) : ℝ) : ℂ) * I = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsin : Complex.exp (((Real.pi * (x - y) : ℝ) : ℂ) * I) -
      Complex.exp (((-(Real.pi * (x - y)) : ℝ) : ℂ) * I) =
      ((2 * Real.sin (Real.pi * (x - y)) : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hsin, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habs := Real.abs_sin_le_abs (x := Real.pi * (x - y))
  rw [abs_mul, abs_of_pos Real.pi_pos] at habs
  linarith

/-- Distance to the nearest integer: `distToInt x = |x - round x|`. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

/-- Lower bound `4 * distToInt x ≤ ‖eReal x - 1‖`. -/
lemma four_mul_distToInt_le_norm_eReal_sub_one (x : ℝ) :
    4 * distToInt x ≤ ‖eReal x - 1‖ := by
  set u : ℝ := x - (round x : ℝ)
  have hu_le : |u| ≤ 1 / 2 := distToInt_le_half x
  have heq : eReal x = eReal u := by
    have : x = u + (round x : ℝ) := by dsimp only [u]; ring
    rw [this, eReal_add_int]
  rw [heq]
  have h1 : eReal u - 1 =
      Complex.exp (((Real.pi * u : ℝ) : ℂ) * I) *
        (((2 * Real.sin (Real.pi * u) : ℝ) : ℂ) * I) := by
    unfold eReal
    have hsin : Complex.exp (((Real.pi * u : ℝ) : ℂ) * I) -
        Complex.exp (((-(Real.pi * u) : ℝ) : ℂ) * I) =
        ((2 * Real.sin (Real.pi * u) : ℝ) : ℂ) * I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
      rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [← hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have : ((Real.pi * u : ℝ) : ℂ) * I + ((-(Real.pi * u) : ℝ) : ℂ) * I = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin_ge : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
    have hpu : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg u)
    have hpu_le : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hj := Real.mul_le_sin hpu hpu_le
    have habs_eq : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le hu0) (by rw [abs_of_nonneg hu0] at hpu_le; linarith [Real.pi_pos]))
      · rw [abs_of_neg hu0, mul_neg, Real.sin_neg]
        have hsin_nn : 0 ≤ Real.sin (Real.pi * (-u)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
            (by rw [abs_of_neg hu0] at hpu_le; linarith [Real.pi_pos])
        rw [mul_neg, Real.sin_neg] at hsin_nn
        exact abs_of_nonpos (by linarith)
    rw [habs_eq]
    have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp [Real.pi_pos.ne']
    linarith
  dsimp only [distToInt, u] at hsin_ge ⊢
  linarith

/-- Geometric sum upper bound `geomBound V θ = min(2V + 1, 1 / (2 * distToInt θ))`. -/
noncomputable def geomBound (V : ℕ) (θ : ℝ) : ℝ :=
  if distToInt θ = 0 then (2 * (V : ℝ) + 1)
  else min (2 * (V : ℝ) + 1) (1 / (2 * distToInt θ))

lemma geomBound_nonneg (V : ℕ) (θ : ℝ) : 0 ≤ geomBound V θ := by
  unfold geomBound
  split_ifs
  · positivity
  · exact le_min (by positivity) (div_nonneg zero_le_one (by linarith [distToInt_nonneg θ]))

lemma geomBound_le_triv (V : ℕ) (θ : ℝ) : geomBound V θ ≤ 2 * (V : ℝ) + 1 := by
  unfold geomBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma geomBound_le_inv {V : ℕ} {θ : ℝ} (hpos : 0 < distToInt θ) :
    geomBound V θ ≤ 1 / (2 * distToInt θ) := by
  unfold geomBound; rw [ite_eq_right (fun h => absurd h hpos.ne')]; exact min_le_right _ _

/-- Geometric sum bound on `Finset.Icc (-V) V`:
`‖∑ n ∈ Icc (-V) V, eReal (θ * n)‖ ≤ geomBound V θ`. -/
lemma norm_geom_sum_eReal_Icc_symm (V : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), eReal (θ * (n : ℝ))‖ ≤ geomBound V θ := by
  have htriv : ‖∑ n ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), eReal (θ * (n : ℝ))‖ ≤ 2 * (V : ℝ) + 1 := by
    calc ‖∑ n ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), eReal (θ * (n : ℝ))‖
        ≤ ∑ n ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), ‖eReal (θ * (n : ℝ))‖ := norm_sum_le _ _
      _ = ((Finset.Icc (-(V : ℤ)) (V : ℤ)).card : ℝ) := by simp [norm_eReal]
      _ = 2 * (V : ℝ) + 1 := by
          have hc : (Finset.Icc (-(V : ℤ)) (V : ℤ)).card = 2 * V + 1 := by
            rw [Int.card_Icc]; omega
          rw [hc]; push_cast; ring
  unfold geomBound
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hpos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h0)
    have hden_ge : 4 * distToInt θ ≤ ‖eReal θ - 1‖ := four_mul_distToInt_le_norm_eReal_sub_one θ
    have hden_pos : 0 < ‖eReal θ - 1‖ := lt_of_lt_of_le (by positivity) hden_ge
    -- Telescoping: `(eReal θ - 1) * ∑_{n=-V}^V eReal(θ n) = eReal(θ(V+1)) - eReal(θ(-V))`.
    have htele : (eReal θ - 1) * ∑ n ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), eReal (θ * (n : ℝ)) =
        eReal (θ * ((V : ℤ) + 1 : ℤ)) - eReal (θ * (-(V : ℤ) : ℤ)) := by
      have hmap : ∑ n ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), eReal (θ * (n : ℝ)) =
          ∑ k ∈ Finset.range (2 * V + 1), eReal (θ * (-(V : ℤ) + (k : ℤ) : ℤ)) := by
        refine Finset.sum_bij (fun n _ => (n + (V : ℤ)).toNat) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
        · intro n₁ h1 n₂ h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨-(V : ℤ) + (k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; rw [Finset.mem_Icc] at hn
          have heq : n = (-(V : ℤ) + ((n + (V : ℤ)).toNat : ℤ) : ℤ) := by omega
          congr 2; exact_mod_cast heq
      rw [hmap, Finset.mul_sum]
      have hterm : ∀ k : ℕ, (eReal θ - 1) * eReal (θ * (-(V : ℤ) + (k : ℤ) : ℤ)) =
          eReal (θ * (-(V : ℤ) + ((k + 1 : ℕ) : ℤ) : ℤ)) - eReal (θ * (-(V : ℤ) + (k : ℤ) : ℤ)) := by
        intro k
        rw [sub_mul, one_mul, ← eReal_add]
        congr 2; push_cast; ring
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun k => eReal (θ * (-(V : ℤ) + (k : ℤ) : ℤ))) (2 * V + 1)]
      congr 2 <;> push_cast <;> ring
    have hnorm : ‖eReal θ - 1‖ * ‖∑ n ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), eReal (θ * (n : ℝ))‖ ≤ 2 := by
      rw [← norm_mul, htele]
      calc ‖eReal (θ * ((V : ℤ) + 1 : ℤ)) - eReal (θ * (-(V : ℤ) : ℤ))‖
          ≤ ‖eReal (θ * ((V : ℤ) + 1 : ℤ))‖ + ‖eReal (θ * (-(V : ℤ) : ℤ))‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_eReal, norm_eReal]; norm_num
    calc ‖∑ n ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), eReal (θ * (n : ℝ))‖
        ≤ 2 / ‖eReal θ - 1‖ := (le_div_iff₀ hden_pos).mpr (by linarith)
      _ ≤ 2 / (4 * distToInt θ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
      _ = 1 / (2 * distToInt θ) := by ring

/-- Harmonic sum upper bound: `∑ j ∈ Icc 1 H, 1 / j ≤ 1 + log H` for `H ≥ 1`. -/
lemma harmonic_sum_le_one_add_log {H : ℕ} (hH : 1 ≤ H) :
    ∑ j ∈ Finset.Icc 1 H, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (H : ℝ) := by
  induction H, hH using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hk_pos.ne' (by positivity)] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    linarith

/-- Reciprocal-distance sum over one short block `Icc a (a + H - 1)` with `H * |α| ≤ 1 / 2`:
`∑ μ ∈ Icc a (a + H - 1), geomBound V (α * μ) ≤ 4 * (2 * V + 1) + (2 / |α|) * (1 + Real.log H)`. -/
lemma sum_geomBound_block_le {V H : ℕ} (hH : 1 ≤ H) {α : ℝ} (hα : 0 < |α|)
    (hHα : (H : ℝ) * |α| ≤ 1 / 2) (a : ℤ) :
    ∑ μ ∈ Finset.Icc a (a + (H : ℤ) - 1), geomBound V (α * (μ : ℝ)) ≤
      4 * (2 * (V : ℝ) + 1) + (2 / |α|) * (1 + Real.log (H : ℝ)) := by
  set B := Finset.Icc a (a + (H : ℤ) - 1)
  have hB_ne : B.Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  -- Pick `μ₀ ∈ B` minimizing `distToInt (α * μ)`!
  obtain ⟨μ₀, hμ₀B, hmin⟩ := Finset.exists_min_image B (fun μ => distToInt (α * (μ : ℝ))) hB_ne
  -- For EVERY `μ ∈ B` with `|μ - μ₀| ≥ 2`, `distToInt (α * μ) ≥ (|μ - μ₀| - 1) * |α| / 2`!
  -- In fact, even simpler: for `μ ∈ B` with `μ ≠ μ₀`:
  -- `|(α * μ - round(α * μ)) - (α * μ₀ - round(α * μ₀))| = |α*(μ - μ₀) - m|` for some `m ∈ ℤ`.
  -- Since `|α*(μ - μ₀)| ≤ (H - 1)*|α| < 1/2`, we have `|m| ≤ 1`, and:
  -- if `m = 0`: `distToInt(α μ) + distToInt(α μ₀) ≥ |α*(μ - μ₀)|`, so `2 * distToInt(α μ) ≥ |μ - μ₀| * |α|`!
  -- if `|m| = 1`: `|α μ - round(α μ)| + |α μ₀ - round(α μ₀)| ≥ 1 - |α*(μ - μ₀)| ≥ 1/2 ≥ |α*(μ - μ₀)|`,
  -- so AGAIN `2 * distToInt(α μ) ≥ |μ - μ₀| * |α|`!!
  have hdist_ge : ∀ μ ∈ B, (|(μ - μ₀ : ℤ)| : ℝ) * |α| / 2 ≤ distToInt (α * (μ : ℝ)) := by
    intro μ hμ
    have hμB := Finset.mem_Icc.mp hμ
    have hμ0B := Finset.mem_Icc.mp hμ₀B
    have hdiff_le : (|(μ - μ₀ : ℤ)| : ℝ) ≤ (H : ℝ) := by
      have : |(μ - μ₀ : ℤ)| ≤ (H : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast this
    have hαdiff : |α * ((μ : ℝ) - (μ₀ : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul, show |(μ : ℝ) - (μ₀ : ℝ)| = (|(μ - μ₀ : ℤ)| : ℝ) by push_cast; rfl]
      nlinarith
    set m : ℤ := round (α * (μ : ℝ)) - round (α * (μ₀ : ℝ))
    have htri : |α * ((μ : ℝ) - (μ₀ : ℝ)) - (m : ℝ)| ≤
        distToInt (α * (μ : ℝ)) + distToInt (α * (μ₀ : ℝ)) := by
      have heq : α * ((μ : ℝ) - (μ₀ : ℝ)) - (m : ℝ) =
          (α * (μ : ℝ) - (round (α * (μ : ℝ)) : ℝ)) - (α * (μ₀ : ℝ) - (round (α * (μ₀ : ℝ)) : ℝ)) := by
        dsimp only [m]; push_cast; ring
      rw [heq]; exact abs_sub _ _
    have hsum_ge : |α * ((μ : ℝ) - (μ₀ : ℝ))| ≤ distToInt (α * (μ : ℝ)) + distToInt (α * (μ₀ : ℝ)) := by
      by_cases hm0 : m = 0
      · rw [hm0, Int.cast_zero, sub_zero] at htri; exact htri
      · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        have hrev : |(m : ℝ)| - |α * ((μ : ℝ) - (μ₀ : ℝ))| ≤ |α * ((μ : ℝ) - (μ₀ : ℝ)) - (m : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (m : ℝ) (α * ((μ : ℝ) - (μ₀ : ℝ)))
          rwa [abs_sub_comm] at this
        linarith
    have hle_min : distToInt (α * (μ₀ : ℝ)) ≤ distToInt (α * (μ : ℝ)) := hmin μ hμ
    have habs_eq : |α * ((μ : ℝ) - (μ₀ : ℝ))| = (|(μ - μ₀ : ℤ)| : ℝ) * |α| := by
      rw [abs_mul, mul_comm, show |(μ : ℝ) - (μ₀ : ℝ)| = (|(μ - μ₀ : ℤ)| : ℝ) by push_cast; rfl]
    linarith
  -- Split `B` into `{μ₀}` and `B.erase μ₀`, and split `B.erase μ₀` into `μ > μ₀` and `μ < μ₀`.
  rw [← Finset.add_sum_erase B _ hμ₀B]
  have hterm0 : geomBound V (α * (μ₀ : ℝ)) ≤ 2 * (V : ℝ) + 1 := geomBound_le_triv V _
  set Bpos := (B.erase μ₀).filter (fun μ => μ₀ < μ)
  set Bneg := (B.erase μ₀).filter (fun μ => μ < μ₀)
  have herase_eq : B.erase μ₀ = Bpos ∪ Bneg := by
    ext μ
    simp only [Bpos, Bneg, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hB⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨⟨hne, hB⟩, h⟩
      · exact Or.inl ⟨⟨hne, hB⟩, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint Bpos Bneg := by
    rw [Finset.disjoint_left]; intro μ h1 h2
    simp only [Bpos, Bneg, Finset.mem_filter] at h1 h2; omega
  rw [herase_eq, Finset.sum_union hdisj]
  -- Factor the identical positive/negative half-block harmonic bound!
  have hside_sum : ∀ (S : Finset ℤ) (g : ℤ → ℕ),
      (∀ μ ∈ S, μ ∈ B ∧ (g μ : ℝ) = (|(μ - μ₀ : ℤ)| : ℝ) ∧ 1 ≤ g μ ∧ g μ ≤ H) →
      Set.InjOn g S →
      ∑ μ ∈ S, geomBound V (α * (μ : ℝ)) ≤ (1 / |α|) * (1 + Real.log (H : ℝ)) := by
    intro S g hg hinj
    have hpt : ∀ μ ∈ S, geomBound V (α * (μ : ℝ)) ≤ (1 / |α|) * ((1 : ℝ) / (g μ : ℝ)) := by
      intro μ hμ
      rcases hg μ hμ with ⟨hμB, hgeq, hg1, _⟩
      have hg_pos : (0 : ℝ) < (g μ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd := hdist_ge μ hμB
      rw [← hgeq] at hd
      have hd_pos : 0 < distToInt (α * (μ : ℝ)) := lt_of_lt_of_le (by positivity) hd
      calc geomBound V (α * (μ : ℝ)) ≤ 1 / (2 * distToInt (α * (μ : ℝ))) := geomBound_le_inv hd_pos
        _ ≤ 1 / (2 * ((g μ : ℝ) * |α| / 2)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        _ = (1 / |α|) * ((1 : ℝ) / (g μ : ℝ)) := by field_simp [hα.ne', hg_pos.ne']
    have hmaps : S.image g ⊆ Finset.Icc 1 H := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨μ, hμ, rfl⟩
      rcases hg μ hμ with ⟨_, _, hg1, hgH⟩
      exact Finset.mem_Icc.mpr ⟨hg1, hgH⟩
    calc ∑ μ ∈ S, geomBound V (α * (μ : ℝ))
        ≤ ∑ μ ∈ S, (1 / |α|) * ((1 : ℝ) / (g μ : ℝ)) := Finset.sum_le_sum hpt
      _ = (1 / |α|) * ∑ μ ∈ S, (1 : ℝ) / (g μ : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (1 / |α|) * ∑ j ∈ S.image g, (1 : ℝ) / (j : ℝ) := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ (1 / |α|) * ∑ j ∈ Finset.Icc 1 H, (1 : ℝ) / (j : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity) (by positivity)
      _ ≤ (1 / |α|) * (1 + Real.log (H : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hH) (by positivity)
  have hpos_sum : ∑ μ ∈ Bpos, geomBound V (α * (μ : ℝ)) ≤ (1 / |α|) * (1 + Real.log (H : ℝ)) := by
    refine hside_sum Bpos (fun μ => (μ - μ₀).toNat) (fun μ hμ => ?_) (fun x hx y hy h => ?_)
    · have hμ' := Finset.mem_filter.mp hμ
      have hμB := (Finset.mem_erase.mp hμ'.1).2
      have h1 := Finset.mem_Icc.mp hμB; have h2 := Finset.mem_Icc.mp hμ₀B
      have hgt : μ₀ < μ := hμ'.2
      refine ⟨hμB, ?_, by omega, by omega⟩
      have hZ : (((μ - μ₀).toNat : ℤ)) = |μ - μ₀| := by
        rw [abs_of_pos (by omega : 0 < μ - μ₀), Int.toNat_of_nonneg (by omega)]
      exact_mod_cast hZ
    · have hx' : μ₀ < x := (Finset.mem_filter.mp hx).2
      have hy' : μ₀ < y := (Finset.mem_filter.mp hy).2
      dsimp only at h; omega
  have hneg_sum : ∑ μ ∈ Bneg, geomBound V (α * (μ : ℝ)) ≤ (1 / |α|) * (1 + Real.log (H : ℝ)) := by
    refine hside_sum Bneg (fun μ => (μ₀ - μ).toNat) (fun μ hμ => ?_) (fun x hx y hy h => ?_)
    · have hμ' := Finset.mem_filter.mp hμ
      have hμB := (Finset.mem_erase.mp hμ'.1).2
      have h1 := Finset.mem_Icc.mp hμB; have h2 := Finset.mem_Icc.mp hμ₀B
      have hlt : μ < μ₀ := hμ'.2
      refine ⟨hμB, ?_, by omega, by omega⟩
      have hZ : (((μ₀ - μ).toNat : ℤ)) = |μ - μ₀| := by
        rw [abs_of_neg (by omega : μ - μ₀ < 0), neg_sub, Int.toNat_of_nonneg (by omega)]
      exact_mod_cast hZ
    · have hx' : x < μ₀ := (Finset.mem_filter.mp hx).2
      have hy' : y < μ₀ := (Finset.mem_filter.mp hy).2
      dsimp only at h; omega
  have h2α : (1 / |α|) * (1 + Real.log (H : ℝ)) + (1 / |α|) * (1 + Real.log (H : ℝ)) =
      (2 / |α|) * (1 + Real.log (H : ℝ)) := by ring
  linarith [show (0 : ℝ) ≤ 2 * (V : ℝ) + 1 by positivity]

/-- **Full reciprocal-distance sum bound (`sum_geomBound_le`):**
For `1 ≤ U`, `1 ≤ V`, and `0 < |α| ≤ 1 / 2`:
`∑ μ ∈ Icc (-U) U, geomBound V (α * μ) ≤ (8 * U * |α| + 2) * (12 * V + (4 / |α|) * Real.log (2 / |α|))`. -/
theorem sum_geomBound_le {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) {α : ℝ}
    (hα : 0 < |α|) (hα_le : |α| ≤ 1 / 2) :
    ∑ μ ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), geomBound V (α * (μ : ℝ)) ≤
      (8 * (U : ℝ) * |α| + 2) * (12 * (V : ℝ) + (4 / |α|) * Real.log (2 / |α|)) := by
  set H : ℕ := Nat.floor (1 / (2 * |α|))
  have h12α : 1 ≤ 1 / (2 * |α|) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hH1 : 1 ≤ H := Nat.le_floor h12α
  have hH_le : (H : ℝ) ≤ 1 / (2 * |α|) := Nat.floor_le (by positivity)
  have hH_ge : 1 / (4 * |α|) ≤ (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / (2 * |α|))
    have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    have h2 : (1 : ℝ) / (2 * |α|) ≤ 2 * (H : ℝ) := by linarith
    have hhalf : 1 / (4 * |α|) = (1 / (2 * |α|)) / 2 := by ring
    linarith
  have hHα : (H : ℝ) * |α| ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hH_le hα.le).trans_eq (by field_simp [hα.ne'])
  set K : ℕ := (2 * U + 1) / H + 1
  have hcov : Finset.Icc (-(U : ℤ)) (U : ℤ) ⊆
      (Finset.range K).biUnion (fun b =>
        Finset.Icc (-(U : ℤ) + (b : ℤ) * (H : ℤ)) (-(U : ℤ) + (b : ℤ) * (H : ℤ) + (H : ℤ) - 1)) := by
    intro μ hμ
    rw [Finset.mem_Icc] at hμ
    set b : ℕ := (μ + (U : ℤ)).toNat / H
    have hlt : b < K := by
      have h1 : (μ + (U : ℤ)).toNat ≤ 2 * U := by omega
      have h2 : b ≤ (2 * U + 1) / H := Nat.div_le_div_right (by omega)
      omega
    have hmod : H * b + (μ + (U : ℤ)).toNat % H = (μ + (U : ℤ)).toNat := Nat.div_add_mod _ _
    have hrem : (μ + (U : ℤ)).toNat % H < H := Nat.mod_lt _ (by omega)
    have htoNat : ((μ + (U : ℤ)).toNat : ℤ) = μ + (U : ℤ) := Int.toNat_of_nonneg (by omega)
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr hlt, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have h2 : H * b ≤ (μ + (U : ℤ)).toNat := by omega
      have h3 : (H : ℤ) * (b : ℤ) ≤ ((μ + (U : ℤ)).toNat : ℤ) := by exact_mod_cast h2
      linarith
    · have h2 : (μ + (U : ℤ)).toNat + 1 ≤ H * b + H := by omega
      have h3 : ((μ + (U : ℤ)).toNat : ℤ) + 1 ≤ (H : ℤ) * (b : ℤ) + (H : ℤ) := by exact_mod_cast h2
      linarith
  have hbiU_le : ∀ (S : Finset ℕ) (f : ℕ → Finset ℤ),
      ∑ μ ∈ S.biUnion f, geomBound V (α * (μ : ℝ)) ≤ ∑ b ∈ S, ∑ μ ∈ f b, geomBound V (α * (μ : ℝ)) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert b S hb ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hb]
      have hui := Finset.sum_union_inter (s₁ := f b) (s₂ := S.biUnion f)
        (f := fun μ => geomBound V (α * (μ : ℝ)))
      have hnn : 0 ≤ ∑ μ ∈ f b ∩ S.biUnion f, geomBound V (α * (μ : ℝ)) :=
        Finset.sum_nonneg fun _ _ => geomBound_nonneg V _
      linarith
  have hsum_le : ∑ μ ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), geomBound V (α * (μ : ℝ)) ≤
      (K : ℝ) * (4 * (2 * (V : ℝ) + 1) + (2 / |α|) * (1 + Real.log (H : ℝ))) := by
    calc ∑ μ ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), geomBound V (α * (μ : ℝ))
        ≤ ∑ μ ∈ (Finset.range K).biUnion (fun b =>
            Finset.Icc (-(U : ℤ) + (b : ℤ) * (H : ℤ)) (-(U : ℤ) + (b : ℤ) * (H : ℤ) + (H : ℤ) - 1)),
            geomBound V (α * (μ : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => geomBound_nonneg V _
      _ ≤ ∑ b ∈ Finset.range K, ∑ μ ∈
            Finset.Icc (-(U : ℤ) + (b : ℤ) * (H : ℤ)) (-(U : ℤ) + (b : ℤ) * (H : ℤ) + (H : ℤ) - 1),
            geomBound V (α * (μ : ℝ)) := hbiU_le _ _
      _ ≤ ∑ _b ∈ Finset.range K, (4 * (2 * (V : ℝ) + 1) + (2 / |α|) * (1 + Real.log (H : ℝ))) :=
          Finset.sum_le_sum fun b _ => sum_geomBound_block_le hH1 hα hHα _
      _ = (K : ℝ) * (4 * (2 * (V : ℝ) + 1) + (2 / |α|) * (1 + Real.log (H : ℝ))) := by simp [mul_add]
  have hK_le : (K : ℝ) ≤ 8 * (U : ℝ) * |α| + 2 := by
    have hdiv : (((2 * U + 1) / H : ℕ) : ℝ) ≤ (2 * (U : ℝ) + 1) / (H : ℝ) := by
      exact_mod_cast (Nat.cast_div_le (m := 2 * U + 1) (n := H) (α := ℝ))
    have hdiv2 : (2 * (U : ℝ) + 1) / (H : ℝ) ≤ 8 * (U : ℝ) * |α| + 1 := by
      rw [add_div]
      have hA : (2 * (U : ℝ)) / (H : ℝ) ≤ 8 * (U : ℝ) * |α| := by
        calc (2 * (U : ℝ)) / (H : ℝ) ≤ (2 * (U : ℝ)) / (1 / (4 * |α|)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hH_ge
          _ = 8 * (U : ℝ) * |α| := by field_simp [hα.ne']; ring
      have hB : 1 / (H : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (by omega : 0 < H))).mpr (by exact_mod_cast hH1)
      linarith
    dsimp only [K]; push_cast; linarith
  have hlog_le : 1 + Real.log (H : ℝ) ≤ 2 * Real.log (2 / |α|) := by
    have h2α : 4 ≤ 2 / |α| := by rw [le_div_iff₀ hα]; linarith
    have hlog4 : 1 ≤ Real.log (2 / |α|) := by
      have he : Real.exp 1 ≤ 2 / |α| := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
    have hH2α : (H : ℝ) ≤ 2 / |α| := hH_le.trans (by
      rw [div_le_div_iff₀ (by positivity) hα]; linarith)
    have hlogH : Real.log (H : ℝ) ≤ Real.log (2 / |α|) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < H)) hH2α
    linarith
  have hVR : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  have hB_le : 4 * (2 * (V : ℝ) + 1) + (2 / |α|) * (1 + Real.log (H : ℝ)) ≤
      12 * (V : ℝ) + (4 / |α|) * Real.log (2 / |α|) := by
    have h1 : (2 / |α|) * (1 + Real.log (H : ℝ)) ≤ (4 / |α|) * Real.log (2 / |α|) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 / |α|)
      have heq : (2 / |α|) * (2 * Real.log (2 / |α|)) = (4 / |α|) * Real.log (2 / |α|) := by ring
      linarith
    linarith
  exact hsum_le.trans (mul_le_mul hK_le hB_le (by
    have : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
    positivity) (by positivity))

/-! ### Part 2: Exact Taylor Bound for `Real.log (1 + u)` -/

/-- Exact Taylor bound for `log(1 + u)` on `0 ≤ u ≤ 1/2`:
`|Real.log (1 + u) - ∑ j : Fin k, ((-1)^j / (j+1)) * u^(j+1)| ≤ u^(k+1) / (k+1)`. -/
theorem log_one_add_taylor_bound {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1 / 2) (k : ℕ) :
    |Real.log (1 + u) - ∑ j : Fin k, ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ)) * u ^ ((j : ℕ) + 1)| ≤
      u ^ (k + 1) / ((k : ℝ) + 1) := by
  let R : ℝ → ℝ := fun w =>
    Real.log (1 + w) - ∑ j : Fin k, ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ)) * w ^ ((j : ℕ) + 1)
  have hR0 : R 0 = 0 := by simp [R, zero_pow (Nat.succ_ne_zero _)]
  have hR_deriv : ∀ w ≥ (0 : ℝ), HasDerivAt R ((-1 : ℝ) ^ k * (w ^ k / (1 + w))) w := by
    intro w hw
    have hw1 : 1 + w ≠ 0 := by linarith
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 + w)⁻¹ w := by
      have hc := (Real.hasDerivAt_log hw1).comp w ((hasDerivAt_id w).const_add 1)
      simpa [Function.comp_def] using hc
    have hsum : HasDerivAt
        (fun x : ℝ => ∑ j : Fin k, ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ)) * x ^ ((j : ℕ) + 1))
        (∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) * w ^ (j : ℕ)) w := by
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun j _ => by
        have hp := (hasDerivAt_pow ((j : ℕ) + 1) w).const_mul ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ))
        have hne : ((j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
        convert hp using 1; push_cast; field_simp [hne]
    convert hlog.sub hsum using 1
    have hgeom : (1 + w) * ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) * w ^ (j : ℕ) = 1 - (-1 : ℝ) ^ k * w ^ k := by
      have h1 := geom_sum_mul (-w) k
      have h2 : ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) * w ^ (j : ℕ) = ∑ j ∈ Finset.range k, (-w) ^ j := by
        rw [Fin.sum_univ_eq_sum_range (fun j => (-1 : ℝ) ^ j * w ^ j)]
        refine Finset.sum_congr rfl fun j _ => by rw [show -w = (-1 : ℝ) * w by ring, mul_pow]
      rw [h2, show (-1 : ℝ) ^ k * w ^ k = (-w) ^ k by rw [show -w = (-1 : ℝ) * w by ring, mul_pow]]
      linear_combination -h1
    field_simp [hw1]; linarith
  have hB_deriv : ∀ w : ℝ, HasDerivAt (fun x : ℝ => x ^ (k + 1) / ((k : ℝ) + 1)) (w ^ k) w := by
    intro w
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    convert (hasDerivAt_pow (k + 1) w).div_const ((k : ℝ) + 1) using 1
    push_cast; field_simp [hne]
  have hmono_sign : ∀ s : ℝ, |s| = 1 → 0 ≤ u ^ (k + 1) / ((k : ℝ) + 1) + s * R u := by
    intro s hs
    let F : ℝ → ℝ := fun w => w ^ (k + 1) / ((k : ℝ) + 1) + s * R w
    have hF0 : F 0 = 0 := by simp [F, hR0, zero_pow (Nat.succ_ne_zero _)]
    have hF_mono : MonotoneOn F (Set.Icc 0 u) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
        (f' := fun w => w ^ k + s * ((-1 : ℝ) ^ k * (w ^ k / (1 + w)))) ?_ ?_ ?_
      · exact fun w hw => ((hB_deriv w).add ((hR_deriv w hw.1).const_mul s)).continuousAt.continuousWithinAt
      · intro w hw
        exact ((hB_deriv w).add ((hR_deriv w (interior_subset hw).1).const_mul s)).hasDerivWithinAt
      · intro w hw
        have hw0 : 0 ≤ w := (interior_subset hw).1
        have hcoef : |s * (-1 : ℝ) ^ k / (1 + w)| ≤ 1 := by
          rw [abs_div, abs_mul, hs, one_mul, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by linarith : 0 < 1 + w)]
          exact div_le_one_of_le₀ (by linarith) (by linarith)
        have h1 : 0 ≤ 1 + s * (-1 : ℝ) ^ k / (1 + w) := by linarith [(abs_le.mp hcoef).1]
        have hfac : w ^ k + s * ((-1 : ℝ) ^ k * (w ^ k / (1 + w))) =
            w ^ k * (1 + s * (-1 : ℝ) ^ k / (1 + w)) := by ring
        rw [hfac]; exact mul_nonneg (pow_nonneg hw0 k) h1
    have hge := hF_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simpa [F, hF0] using hge
  have hpos := hmono_sign 1 (by norm_num)
  have hneg := hmono_sign (-1) (by norm_num)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Non-vacuity witness for `ExpSumHelpers`. -/
example : ‖eReal 0‖ = 1 := norm_eReal 0

end BallotBessel.NonPretentious
