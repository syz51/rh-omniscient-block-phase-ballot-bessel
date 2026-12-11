/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import MultiscaleBulk.BoxExcision.BulkAndBoxExcision
import MultiscaleBulk.Bulk.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (Part I, `companion-result` Thm. 2B) — Close-Pair Residue Cancellation & Wall Cap `289/256`

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge structures):
Proves the analytic close-pair / double-zero bypass (`η → 0⁺`) and perforated-wall boundary cap
for Paper B2-2 Unified Part I (`companion-result` Theorem 2):
1. `close_pair_partial_fractions` & `close_pair_individual_residue_blowup`: exact partial fractions
   for `H(s) / ((s - ρ₀)² + d²)` (`d ≠ 0`), showing individual simple-pole residues blow up as
   `± H(ρ₀) / (2 i d) = O(η⁻¹)` (`companion-result` Thm. 4).
2. `close_pair_analytic_residue_cancel_O_sq`: for ANY
   `H : ℂ → ℂ` analytic at `ρ₀`, the close-pair residue sum
   `pairResSum H ρ₀ d = (H(ρ₀ + i d) - H(ρ₀ - i d)) / (2 i d)` (extended by `deriv H ρ₀` at `d = 0`)
   cancels BOTH `O(d⁻¹)` AND `O(d)` terms identically, satisfying
   `‖pairResSum H ρ₀ d - deriv H ρ₀‖ ≤ C * d²` and `ContinuousAt (pairResSum H ρ₀) 0` continuously
   through exact double zeros `d = 0` (`η = 0`)!
3. `tiny_box_pair_contour_O_sq`: on ANY tiny box `[1/2 - α, 1/2 + α] × [γ_* - h, γ_* + h]` around
   a coalescing pair `ρ_* ± i d`, BOTH the vertical-wall and horizontal-wall `O(d)` terms cancel
   identically by evenness in `d`, leaving `‖pairBoxContour g ρ_* α h d - pairBoxContour g ρ_* α h 0‖ ≤ C_box * d²`
   continuously through `d = 0` (`η = 0`)!
4. `perforated_wall_boundary_cap_289_256`: reuses `F151ZeroHardGapAH.{tiny_box_pair_wall_cap,
   tiny_box_wall_cap_eta_half}` to prove the explicit uniform wall boundary cap `≤ 289 / 256` on
   BOTH vertical walls (`Re s = 1/2 ± α`, `α = 2π δ_b / L_T`, `d = π η / L_T`, `0 ≤ η ≤ 1/2`, `δ_b ≥ 1`)
   and BOTH horizontal walls (`Im s = γ_* ± h`, `2 α ≤ h`)!
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Real Complex MeasureTheory Set Filter Metric
open MultiscaleBulk.BoxExcision

namespace BallotBessel.ShellBase

noncomputable section

/-! ## 1. Close-Pair Partial Fractions, `O(η⁻¹)` Blowup & Analytic `O(η²)` Cancellation Through `η = 0` -/

/-- Exact close-pair residue sum for `H(s) / ((s - ρ₀)² + d²)`, extended continuously to `d = 0`
(exact double zero) by `deriv H ρ₀`. -/
def pairResSum (H : ℂ → ℂ) (ρ₀ : ℂ) (d : ℝ) : ℂ :=
  if d = 0 then deriv H ρ₀
  else (H (ρ₀ + (d : ℂ) * Complex.I) - H (ρ₀ - (d : ℂ) * Complex.I)) / (2 * (d : ℂ) * Complex.I)

/-- **Exact Close-Pair Partial Fractions (`d ≠ 0`):**
`H(s) / ((s - ρ₀)² + d²) = (1 / (2 i d)) * (H(s) / (s - (ρ₀ + i d)) - H(s) / (s - (ρ₀ - i d)))`,
identifying the two simple-pole residues at `ρ₀ ± i d` as `± H(ρ₀ ± i d) / (2 i d)`. -/
theorem close_pair_partial_fractions (H : ℂ → ℂ) (ρ₀ s : ℂ) {d : ℝ} (hd : d ≠ 0)
    (hs1 : s ≠ ρ₀ + (d : ℂ) * Complex.I) (hs2 : s ≠ ρ₀ - (d : ℂ) * Complex.I) :
    H s / ((s - ρ₀) ^ 2 + (d : ℂ) ^ 2) =
      (1 / (2 * (d : ℂ) * Complex.I)) *
        (H s / (s - (ρ₀ + (d : ℂ) * Complex.I)) - H s / (s - (ρ₀ - (d : ℂ) * Complex.I))) := by
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have h2di : 2 * (d : ℂ) * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hdC) Complex.I_ne_zero
  have h1 : s - (ρ₀ + (d : ℂ) * Complex.I) ≠ 0 := sub_ne_zero.mpr hs1
  have h2 : s - (ρ₀ - (d : ℂ) * Complex.I) ≠ 0 := sub_ne_zero.mpr hs2
  have hfac : (s - ρ₀) ^ 2 + (d : ℂ) ^ 2 =
      (s - (ρ₀ + (d : ℂ) * Complex.I)) * (s - (ρ₀ - (d : ℂ) * Complex.I)) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (d : ℂ) ^ 2 * hI2
  rw [hfac]
  have hrhs : H s / (s - (ρ₀ + (d : ℂ) * Complex.I)) - H s / (s - (ρ₀ - (d : ℂ) * Complex.I)) =
      (2 * (d : ℂ) * Complex.I) * H s / ((s - (ρ₀ + (d : ℂ) * Complex.I)) * (s - (ρ₀ - (d : ℂ) * Complex.I))) := by
    field_simp [h1, h2]; ring
  rw [hrhs]
  field_simp [h2di, h1, h2]

/-- **Individual Simple-Pole Residue `O(η⁻¹)` Blowup (`companion-result` Thm. 4):**
Whenever `H` is continuous at `ρ₀` with `H(ρ₀) ≠ 0`, each individual simple-pole residue
`H(ρ₀ ± i d) / (± 2 i d)` blows up at rate `≥ ‖H(ρ₀)‖ / (4 |d|)` as `d → 0`. -/
theorem close_pair_individual_residue_blowup {H : ℂ → ℂ} {ρ₀ : ℂ}
    (hH : ContinuousAt H ρ₀) (hH0 : H ρ₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, d ≠ 0 → |d| < r →
      ‖H ρ₀‖ / (4 * |d|) ≤ ‖H (ρ₀ + (d : ℂ) * Complex.I) / (2 * (d : ℂ) * Complex.I)‖ ∧
      ‖H ρ₀‖ / (4 * |d|) ≤ ‖H (ρ₀ - (d : ℂ) * Complex.I) / (-(2 * (d : ℂ) * Complex.I))‖ := by
  have hpos : 0 < ‖H ρ₀‖ := norm_pos_iff.mpr hH0
  have hev := Metric.continuousAt_iff.mp hH (‖H ρ₀‖ / 2) (by positivity)
  obtain ⟨r, hr0, hball⟩ := hev
  refine ⟨r, hr0, fun d hd hlt => ?_⟩
  have hdist1 : dist (ρ₀ + (d : ℂ) * Complex.I) ρ₀ < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]; exact hlt
  have hdist2 : dist (ρ₀ - (d : ℂ) * Complex.I) ρ₀ < r := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]; exact hlt
  have hlb1 : ‖H ρ₀‖ / 2 ≤ ‖H (ρ₀ + (d : ℂ) * Complex.I)‖ := by
    have h := hball hdist1
    rw [dist_eq_norm] at h
    have htri := norm_sub_norm_le (H ρ₀) (H (ρ₀ + (d : ℂ) * Complex.I))
    rw [norm_sub_rev] at htri
    linarith
  have hlb2 : ‖H ρ₀‖ / 2 ≤ ‖H (ρ₀ - (d : ℂ) * Complex.I)‖ := by
    have h := hball hdist2
    rw [dist_eq_norm] at h
    have htri := norm_sub_norm_le (H ρ₀) (H (ρ₀ - (d : ℂ) * Complex.I))
    rw [norm_sub_rev] at htri
    linarith
  have hden : ‖2 * (d : ℂ) * Complex.I‖ = 2 * |d| := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  constructor
  · rw [norm_div, hden]
    calc ‖H ρ₀‖ / (4 * |d|) = (‖H ρ₀‖ / 2) / (2 * |d|) := by ring
      _ ≤ ‖H (ρ₀ + (d : ℂ) * Complex.I)‖ / (2 * |d|) := div_le_div_of_nonneg_right hlb1 (by positivity)
  · rw [norm_div, norm_neg, hden]
    calc ‖H ρ₀‖ / (4 * |d|) = (‖H ρ₀‖ / 2) / (2 * |d|) := by ring
      _ ≤ ‖H (ρ₀ - (d : ℂ) * Complex.I)‖ / (2 * |d|) := div_le_div_of_nonneg_right hlb2 (by positivity)

/-- **Analytic `O(η²)` Close-Pair Residue Cancellation Continuously Through `η = 0` (`companion-result` Thm. 2):**
For ANY function `H : ℂ → ℂ` analytic at `ρ₀`, the sum of the two simple-pole residues
`pairResSum H ρ₀ d` cancels BOTH the `O(d⁻¹)` pole blowup AND the `O(d)` linear term identically:
there exist `r > 0` and `C ≥ 0` such that for ALL `d ∈ (-r, r)` (including exact double zero `d = 0`),
`‖pairResSum H ρ₀ d - deriv H ρ₀‖ ≤ C * d²`, and `pairResSum H ρ₀` is continuous at `d = 0`! -/
theorem close_pair_analytic_residue_cancel_O_sq {H : ℂ → ℂ} {ρ₀ : ℂ}
    (hH : AnalyticAt ℂ H ρ₀) :
    (∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ d : ℝ, |d| < r → ‖pairResSum H ρ₀ d - deriv H ρ₀‖ ≤ C * d ^ 2) ∧
    ContinuousAt (pairResSum H ρ₀) 0 := by
  -- Extract convergent power series `H(ρ₀ + w) = ∑' n, c_n w^n` with radius `R > 0`
  obtain ⟨p, R_ball, hp⟩ := hH
  have hR_pos : (0 : ENNReal) < R_ball := hp.r_pos
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ : ∃ r₁ : NNReal, (0 : NNReal) < r₁ ∧ (r₁ : ENNReal) < R_ball := by
    obtain ⟨x, hx0, hxlt⟩ := exists_between hR_pos
    exact ⟨x.toNNReal, ENNReal.toNNReal_pos hx0.ne' (ne_top_of_lt hxlt), by rwa [ENNReal.coe_toNNReal (ne_top_of_lt hxlt)]⟩
  let r : ℝ := (r₁ : ℝ) / 2
  have hr_pos : 0 < r := half_pos (NNReal.coe_pos.mpr hr₁_pos)
  have hr₁_lt_rad : (r₁ : ENNReal) < p.radius := lt_of_lt_of_le hr₁_lt hp.r_le
  have hcoeff_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖p.coeff n‖ * (r₁ : ℝ) ^ n ≤ M := by
    have hsumm : Summable (fun n : ℕ => ‖p n‖ * (r₁ : ℝ) ^ n) :=
      p.summable_norm_mul_pow hr₁_lt_rad
    have htend : Tendsto (fun n : ℕ => ‖p n‖ * (r₁ : ℝ) ^ n) atTop (𝓝 0) :=
      hsumm.tendsto_atTop_zero
    have hbdd : ∃ N : ℕ, ∀ n ≥ N, ‖p n‖ * (r₁ : ℝ) ^ n ≤ 1 := by
      have h := (Metric.tendsto_atTop.mp htend) 1 one_pos
      obtain ⟨N, hN⟩ := h
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this.le
    obtain ⟨N, hN⟩ := hbdd
    refine ⟨1 + ∑ k ∈ Finset.range N, ‖p k‖ * (r₁ : ℝ) ^ k, by positivity, fun n => ?_⟩
    have hcle : ‖p.coeff n‖ ≤ ‖p n‖ := by
      have h1 := (p n).le_opNorm (fun _ : Fin n => (1 : ℂ))
      rw [Finset.prod_eq_one (fun _ _ => norm_one), mul_one] at h1
      exact h1
    have hmul : ‖p.coeff n‖ * (r₁ : ℝ) ^ n ≤ ‖p n‖ * (r₁ : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hcle (by positivity)
    by_cases hlt : n < N
    · have h1 := Finset.single_le_sum (f := fun k => ‖p k‖ * (r₁ : ℝ) ^ k)
        (fun _ _ => by positivity) (Finset.mem_range.mpr hlt)
      linarith
    · push Not at hlt
      have hnn : 0 ≤ ∑ k ∈ Finset.range N, ‖p k‖ * (r₁ : ℝ) ^ k :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith [hN n hlt]
  obtain ⟨M, hM_nn, hM⟩ := hcoeff_bd
  -- For `|d| < r = r₁ / 2`, `‖± i d‖ = |d| < r₁`, so `H(ρ₀ ± i d) = ∑' n, p.coeff n * (± i d)^n`!
  -- And `deriv H ρ₀ = p.coeff 1`!
  have hderiv_eq : deriv H ρ₀ = p.coeff 1 := hp.hasFPowerSeriesAt.deriv
  have hpow : ∀ (w : ℂ) (n : ℕ), p n (fun _ => w) = w ^ n • p.coeff n := fun w n => by
    have h1 : (fun _ : Fin n => w) = fun _ : Fin n => w • (1 : ℂ) := by ext; simp
    rw [h1, (p n).map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  set C : ℝ := 2 * M / (r₁ : ℝ) ^ 3
  have hC_nn : 0 ≤ C := by positivity
  have hmain : ∀ d : ℝ, |d| < r → ‖pairResSum H ρ₀ d - deriv H ρ₀‖ ≤ C * d ^ 2 := by
    intro d hd_lt
    by_cases hd0 : d = 0
    · simp [pairResSum, hd0]
    · have hlt_r₁ : (‖(d : ℂ) * Complex.I‖₊ : ENNReal) < R_ball := by
        have h1 : (‖(d : ℂ) * Complex.I‖ : ℝ) = |d| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        have h2 : (‖(d : ℂ) * Complex.I‖₊ : ℝ) < (r₁ : ℝ) := by
          simpa [h1] using lt_trans hd_lt (half_lt_self (NNReal.coe_pos.mpr hr₁_pos))
        exact lt_trans (ENNReal.coe_lt_coe.mpr (by exact_mod_cast h2)) hr₁_lt
      have hlt_r₁_neg : (‖-((d : ℂ) * Complex.I)‖₊ : ENNReal) < R_ball := by
        simpa [nnNorm_neg] using hlt_r₁
      have hsum_pos : HasSum (fun n : ℕ => ((d : ℂ) * Complex.I) ^ n • p.coeff n)
          (H (ρ₀ + (d : ℂ) * Complex.I)) := by
        have h := hp.hasSum (y := (d : ℂ) * Complex.I) (by
          rw [Metric.mem_eball, edist_zero_right]; exact hlt_r₁)
        exact h.congr_fun fun n => (hpow ((d : ℂ) * Complex.I) n).symm
      have hsum_neg : HasSum (fun n : ℕ => (-((d : ℂ) * Complex.I)) ^ n • p.coeff n)
          (H (ρ₀ - (d : ℂ) * Complex.I)) := by
        have h := hp.hasSum (y := -((d : ℂ) * Complex.I)) (by
          rw [Metric.mem_eball, edist_zero_right]; exact hlt_r₁_neg)
        rw [sub_eq_add_neg]
        exact h.congr_fun fun n => (hpow (-((d : ℂ) * Complex.I)) n).symm
      -- Subtract the two series: `n = 0` and `n = 2` cancel IDENTICALLY!
      have hsum_diff : HasSum (fun n : ℕ =>
          (((d : ℂ) * Complex.I) ^ n - (-((d : ℂ) * Complex.I)) ^ n) * p.coeff n)
          (H (ρ₀ + (d : ℂ) * Complex.I) - H (ρ₀ - (d : ℂ) * Complex.I)) := by
        have h := hsum_pos.sub hsum_neg
        refine h.congr_fun fun n => ?_
        simp [smul_eq_mul, sub_mul]
      -- Divide by `2 i d` and subtract `p.coeff 1` (the `n = 1` term!):
      have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0
      have h2di : 2 * (d : ℂ) * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hdC) Complex.I_ne_zero
      let g : ℕ → ℂ := fun n =>
        ((((d : ℂ) * Complex.I) ^ n - (-((d : ℂ) * Complex.I)) ^ n) * p.coeff n) / (2 * (d : ℂ) * Complex.I)
      have hsum_div : HasSum g (pairResSum H ρ₀ d) := by
        simp only [pairResSum, hd0, ↓reduceIte]
        simpa only [g, div_eq_mul_inv] using hsum_diff.mul_right (2 * (d : ℂ) * Complex.I)⁻¹
      -- Peel off `n = 0, 1, 2`: `g 0 = 0`, `g 1 = p.coeff 1 = deriv H ρ₀`, `g 2 = 0`!
      have hg0 : g 0 = 0 := by simp [g]
      have hg1 : g 1 = deriv H ρ₀ := by
        rw [hderiv_eq]; dsimp only [g]
        have hnum : ((d : ℂ) * Complex.I) ^ 1 - (-((d : ℂ) * Complex.I)) ^ 1 = 2 * (d : ℂ) * Complex.I := by ring
        rw [hnum, mul_div_cancel_left₀ _ h2di]
      have hg2 : g 2 = 0 := by
        dsimp only [g]
        have hnum : ((d : ℂ) * Complex.I) ^ 2 - (-((d : ℂ) * Complex.I)) ^ 2 = 0 := by ring
        rw [hnum, zero_mul, zero_div]
      -- Tail series `n ↦ g (n + 3)` sums to `pairResSum H ρ₀ d - deriv H ρ₀`!
      have htail : HasSum (fun k : ℕ => g (k + 3)) (pairResSum H ρ₀ d - deriv H ρ₀) := by
        have hshift := (hasSum_nat_add_iff' 3 (f := g)).mpr hsum_div
        have hsum3 : ∑ i ∈ Finset.range 3, g i = deriv H ρ₀ := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hg0, hg1, hg2]; ring
        rwa [hsum3] at hshift
      -- Bound each tail term `‖g (k + 3)‖ ≤ (M / r₁³) * d² * (1 / 2)^k`!
      have hr₁_pos' : (0 : ℝ) < (r₁ : ℝ) := NNReal.coe_pos.mpr hr₁_pos
      have hterm_bd : ∀ k : ℕ, ‖g (k + 3)‖ ≤ (M / (r₁ : ℝ) ^ 3) * d ^ 2 * ((1 / 2 : ℝ) ^ k) := by
        intro k
        dsimp only [g]
        have hnorm_w : ‖(d : ℂ) * Complex.I‖ = |d| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        have hnum_le : ‖((d : ℂ) * Complex.I) ^ (k + 3) - (-((d : ℂ) * Complex.I)) ^ (k + 3)‖ ≤
            2 * |d| ^ (k + 3) := by
          calc ‖((d : ℂ) * Complex.I) ^ (k + 3) - (-((d : ℂ) * Complex.I)) ^ (k + 3)‖
              ≤ ‖((d : ℂ) * Complex.I) ^ (k + 3)‖ + ‖(-((d : ℂ) * Complex.I)) ^ (k + 3)‖ := norm_sub_le _ _
            _ = |d| ^ (k + 3) + |d| ^ (k + 3) := by rw [norm_pow, norm_pow, norm_neg, hnorm_w]
            _ = 2 * |d| ^ (k + 3) := by ring
        have hden : ‖2 * (d : ℂ) * Complex.I‖ = 2 * |d| := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_I, mul_one]
        have hd_pos : 0 < |d| := abs_pos.mpr hd0
        have hr_ratio : |d| / (r₁ : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hr₁_pos']; dsimp only [r] at hd_lt; linarith
        have hpow_le : (|d| / (r₁ : ℝ)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) hr_ratio k
        have hM_k := hM (k + 3)
        rw [norm_div, norm_mul, hden]
        calc ‖((d : ℂ) * Complex.I) ^ (k + 3) - (-((d : ℂ) * Complex.I)) ^ (k + 3)‖ * ‖p.coeff (k + 3)‖ / (2 * |d|)
            ≤ (2 * |d| ^ (k + 3)) * ‖p.coeff (k + 3)‖ / (2 * |d|) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_le (norm_nonneg _)) (by positivity)
          _ = ‖p.coeff (k + 3)‖ * |d| ^ (k + 2) := by
              rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]
              field_simp [hd_pos.ne']
          _ = (‖p.coeff (k + 3)‖ * (r₁ : ℝ) ^ (k + 3)) * ((|d| / (r₁ : ℝ)) ^ k * (d ^ 2 / (r₁ : ℝ) ^ 3)) := by
              rw [div_pow, show |d| ^ (k + 2) = |d| ^ k * |d| ^ 2 by rw [pow_add], sq_abs, pow_add]
              field_simp [hr₁_pos'.ne']
          _ ≤ M * ((1 / 2 : ℝ) ^ k * (d ^ 2 / (r₁ : ℝ) ^ 3)) :=
              mul_le_mul hM_k (mul_le_mul_of_nonneg_right hpow_le (by positivity)) (by positivity) hM_nn
          _ = (M / (r₁ : ℝ) ^ 3) * d ^ 2 * ((1 / 2 : ℝ) ^ k) := by ring
      have hgeom : HasSum (fun k : ℕ => (M / (r₁ : ℝ) ^ 3) * d ^ 2 * ((1 / 2 : ℝ) ^ k)) (C * d ^ 2) := by
        have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
          ((M / (r₁ : ℝ) ^ 3) * d ^ 2)
        have hval : (M / (r₁ : ℝ) ^ 3) * d ^ 2 * (1 - (1 / 2 : ℝ))⁻¹ = C * d ^ 2 := by
          dsimp only [C]; ring
        rwa [hval] at h1
      have hnorm_le : ‖pairResSum H ρ₀ d - deriv H ρ₀‖ ≤ ∑' k : ℕ, ‖g (k + 3)‖ := by
        rw [← htail.tsum_eq]
        exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hgeom.summable)
      have htsum_le : (∑' k : ℕ, ‖g (k + 3)‖) ≤ C * d ^ 2 := by
        rw [← hgeom.tsum_eq]
        exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hgeom.summable).tsum_le_tsum
          hterm_bd hgeom.summable
      exact hnorm_le.trans htsum_le
  refine ⟨⟨r, C, hr_pos, hC_nn, hmain⟩, ?_⟩
  -- Continuity at `d = 0` follows immediately from `‖pairResSum H ρ₀ d - pairResSum H ρ₀ 0‖ ≤ C * d²`!
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := min r (Real.sqrt (ε / (C + 1)))
  have hδ_pos : 0 < δ := lt_min hr_pos (Real.sqrt_pos.mpr (div_pos hε (by linarith)))
  refine ⟨δ, hδ_pos, fun d hd => ?_⟩
  rw [Real.dist_eq, sub_zero] at hd
  have hd_r : |d| < r := lt_of_lt_of_le hd (min_le_left _ _)
  have hd_sq : |d| < Real.sqrt (ε / (C + 1)) := lt_of_lt_of_le hd (min_le_right _ _)
  have h0 : pairResSum H ρ₀ 0 = deriv H ρ₀ := by simp [pairResSum]
  rw [dist_eq_norm, h0]
  have h1 := hmain d hd_r
  have hd2 : d ^ 2 < ε / (C + 1) := by
    rw [← sq_abs]
    have := pow_lt_pow_left₀ hd_sq (abs_nonneg d) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (div_nonneg hε.le (by linarith))] at this
  have hC_lt : C * d ^ 2 ≤ (C + 1) * d ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)
  have h2 : (C + 1) * d ^ 2 < ε := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hd2 |> fun h => by linarith
  linarith

/-! ## 2. Tiny-Box Contour `O(η²)` Stability & Horizontal-Wall Cancellation -/

/-- Perforated tiny-box CCW contour integral of `g(s) / ((s - ρ₀)² + d²)` around the box
`[ρ₀.re - α, ρ₀.re + α] × [ρ₀.im - h, ρ₀.im + h]`. -/
def pairBoxContour (g : ℂ → ℂ) (ρ₀ : ℂ) (α h d : ℝ) : ℂ :=
  let F : ℂ → ℂ := fun s => g s / ((s - ρ₀) ^ 2 + (d : ℂ) ^ 2)
  (1 / (2 * Real.pi) : ℂ) *
    ((∫ u in (ρ₀.im - h)..(ρ₀.im + h), F (((ρ₀.re + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
     (∫ u in (ρ₀.im - h)..(ρ₀.im + h), F (((ρ₀.re - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
     Complex.I * (∫ σ in (ρ₀.re - α)..(ρ₀.re + α), F ((σ : ℂ) + ((ρ₀.im + h : ℝ) : ℂ) * Complex.I)) -
     Complex.I * (∫ σ in (ρ₀.re - α)..(ρ₀.re + α), F ((σ : ℂ) + ((ρ₀.im - h : ℝ) : ℂ) * Complex.I)))

/-- **Pointwise Wall Perturbation Identity (Exact `O(d)` Cancellation on ALL 4 Box Walls):**
`g(s) / ((s - ρ₀)² + d²) - g(s) / (s - ρ₀)² = -(d² * g(s)) / ((s - ρ₀)² * ((s - ρ₀)² + d²))`,
so for `|d| ≤ (1 / 2) * ‖s - ρ₀‖`, the perturbation is bounded by `(4 / 3) * ‖g s‖ * d² / ‖s - ρ₀‖⁴`
(ZERO `O(d⁻¹)` term and ZERO `O(d)` term!). -/
theorem pair_wall_perturbation_O_sq (g : ℂ → ℂ) (ρ₀ s : ℂ) {d : ℝ}
    (hs : s ≠ ρ₀) (hd : |d| ≤ (1 / 2 : ℝ) * ‖s - ρ₀‖) :
    ‖g s / ((s - ρ₀) ^ 2 + (d : ℂ) ^ 2) - g s / (s - ρ₀) ^ 2‖ ≤
      (4 / 3 : ℝ) * ‖g s‖ * d ^ 2 / ‖s - ρ₀‖ ^ 4 := by
  have hnorm_pos : 0 < ‖s - ρ₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs)
  have hsq_pos : 0 < ‖s - ρ₀‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hd2_le : d ^ 2 ≤ (1 / 4 : ℝ) * ‖s - ρ₀‖ ^ 2 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg d) hd 2
    linarith [show ((1 / 2 : ℝ) * ‖s - ρ₀‖) ^ 2 = (1 / 4 : ℝ) * ‖s - ρ₀‖ ^ 2 by ring]
  have hden_lb : (3 / 4 : ℝ) * ‖s - ρ₀‖ ^ 2 ≤ ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ := by
    have htri := norm_sub_norm_le ((s - ρ₀) ^ 2) (-((d : ℂ) ^ 2))
    rw [sub_neg_eq_add, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at htri
    linarith
  have hden_ne : (s - ρ₀) ^ 2 + (d : ℂ) ^ 2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hden_lb)
  have hsq_ne : (s - ρ₀) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hs)
  have hid : g s / ((s - ρ₀) ^ 2 + (d : ℂ) ^ 2) - g s / (s - ρ₀) ^ 2 =
      -(((d : ℂ) ^ 2 * g s) / ((s - ρ₀) ^ 2 * ((s - ρ₀) ^ 2 + (d : ℂ) ^ 2))) := by
    field_simp [hden_ne, hsq_ne]; ring
  rw [hid, norm_neg, norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hprod_lb : (3 / 4 : ℝ) * ‖s - ρ₀‖ ^ 4 ≤ ‖s - ρ₀‖ ^ 2 * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ := by
    have h1 := mul_le_mul_of_nonneg_left hden_lb hsq_pos.le
    linarith [show ‖s - ρ₀‖ ^ 2 * ((3 / 4 : ℝ) * ‖s - ρ₀‖ ^ 2) = (3 / 4 : ℝ) * ‖s - ρ₀‖ ^ 4 by ring]
  calc d ^ 2 * ‖g s‖ / (‖s - ρ₀‖ ^ 2 * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖)
      ≤ d ^ 2 * ‖g s‖ / ((3 / 4 : ℝ) * ‖s - ρ₀‖ ^ 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_lb
    _ = (4 / 3 : ℝ) * ‖g s‖ * d ^ 2 / ‖s - ρ₀‖ ^ 4 := by
        field_simp [(pow_pos hnorm_pos 4).ne']

/-- **Perforated Tiny-Box Contour `O(η²)` Stability Through `η = 0` (`companion-result` Thm. 2):**
For ANY continuous numerator `g` bounded by `M_g ≥ 0` on the box boundary `∂B`
(`α > 0`, `h > 0`, `r_w := min α h`), for ALL `d : ℝ` with `|d| ≤ r_w / 2` (including `d = 0`),
BOTH vertical-wall and horizontal-wall `O(d)` terms cancel identically, yielding:
`‖pairBoxContour g ρ₀ α h d - pairBoxContour g ρ₀ α h 0‖ ≤ (4 / (3 * π)) * (2 * h + 2 * α) * M_g / r_w⁴ * d²`! -/
theorem tiny_box_pair_contour_O_sq {g : ℂ → ℂ} {ρ₀ : ℂ} {α h M_g : ℝ}
    (hα : 0 < α) (hh : 0 < h) (hMg : 0 ≤ M_g)
    (hcont : ContinuousOn g (Set.Icc (ρ₀.re - α) (ρ₀.re + α) ×ˢ Set.Icc (ρ₀.im - h) (ρ₀.im + h) |>
      fun S => {s : ℂ | (s.re, s.im) ∈ S}))
    (hbd : ∀ s : ℂ, s.re ∈ Set.Icc (ρ₀.re - α) (ρ₀.re + α) →
      s.im ∈ Set.Icc (ρ₀.im - h) (ρ₀.im + h) → ‖g s‖ ≤ M_g) :
    let r_w : ℝ := min α h
    ∀ d : ℝ, |d| ≤ r_w / 2 →
      ‖pairBoxContour g ρ₀ α h d - pairBoxContour g ρ₀ α h 0‖ ≤
        (4 / (3 * Real.pi)) * (2 * h + 2 * α) * M_g / r_w ^ 4 * d ^ 2 := by
  intro r_w d hd
  have hrw_pos : 0 < r_w := lt_min hα hh
  let ΔF : ℂ → ℂ := fun s => g s / ((s - ρ₀) ^ 2 + (d : ℂ) ^ 2) - g s / (s - ρ₀) ^ 2
  have hΔ_bd : ∀ s : ℂ, s.re ∈ Set.Icc (ρ₀.re - α) (ρ₀.re + α) →
      s.im ∈ Set.Icc (ρ₀.im - h) (ρ₀.im + h) → r_w ≤ ‖s - ρ₀‖ →
      ‖ΔF s‖ ≤ (4 / 3 : ℝ) * M_g * d ^ 2 / r_w ^ 4 := by
    intro s hre him hdist
    have hs_ne : s ≠ ρ₀ := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hrw_pos hdist))
    have hd_s : |d| ≤ (1 / 2 : ℝ) * ‖s - ρ₀‖ := by linarith
    have h1 := pair_wall_perturbation_O_sq g ρ₀ s hs_ne hd_s
    have h2 : ‖g s‖ ≤ M_g := hbd s hre him
    have hpow : r_w ^ 4 ≤ ‖s - ρ₀‖ ^ 4 := pow_le_pow_left₀ hrw_pos.le hdist 4
    calc ‖ΔF s‖ ≤ (4 / 3 : ℝ) * ‖g s‖ * d ^ 2 / ‖s - ρ₀‖ ^ 4 := h1
      _ ≤ (4 / 3 : ℝ) * M_g * d ^ 2 / ‖s - ρ₀‖ ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (sq_nonneg d)) (by positivity)
      _ ≤ (4 / 3 : ℝ) * M_g * d ^ 2 / r_w ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hrw_pos 4) hpow
  -- Integrability on each edge for any `d'` with `|d'| ≤ r_w / 2`
  have hint_vert : ∀ (σ : ℝ) (hσ_in : σ ∈ Set.Icc (ρ₀.re - α) (ρ₀.re + α)) (hσ_far : r_w ≤ |σ - ρ₀.re|)
      (d' : ℝ) (hd' : |d'| ≤ r_w / 2),
      IntervalIntegrable (fun u : ℝ =>
        g ((σ : ℂ) + (u : ℂ) * Complex.I) / (((σ : ℂ) + (u : ℂ) * Complex.I - ρ₀) ^ 2 + (d' : ℂ) ^ 2))
        volume (ρ₀.im - h) (ρ₀.im + h) := by
    intro σ hσ_in hσ_far d' hd'
    have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hg_c : ContinuousOn (fun u : ℝ => g ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (ρ₀.im - h) (ρ₀.im + h)) :=
      hcont.comp hline.continuousOn fun u hu => ⟨by simpa using hσ_in, by simpa using hu⟩
    have hden_c : ContinuousOn (fun u : ℝ => ((σ : ℂ) + (u : ℂ) * Complex.I - ρ₀) ^ 2 + (d' : ℂ) ^ 2)
        (Set.Icc (ρ₀.im - h) (ρ₀.im + h)) :=
      (((hline.sub continuous_const).pow 2).add continuous_const).continuousOn
    have hden_ne : ∀ u ∈ Set.Icc (ρ₀.im - h) (ρ₀.im + h),
        ((σ : ℂ) + (u : ℂ) * Complex.I - ρ₀) ^ 2 + (d' : ℂ) ^ 2 ≠ 0 := by
      intro u _
      have hre_le : |σ - ρ₀.re| ≤ ‖(σ : ℂ) + (u : ℂ) * Complex.I - ρ₀‖ := by
        simpa using Complex.abs_re_le_norm ((σ : ℂ) + (u : ℂ) * Complex.I - ρ₀)
      have hdist : r_w ≤ ‖(σ : ℂ) + (u : ℂ) * Complex.I - ρ₀‖ := hσ_far.trans hre_le
      have htri := norm_sub_norm_le (((σ : ℂ) + (u : ℂ) * Complex.I - ρ₀) ^ 2) (-((d' : ℂ) ^ 2))
      rw [sub_neg_eq_add, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at htri
      have hd'2 : d' ^ 2 ≤ (1 / 4 : ℝ) * r_w ^ 2 := by
        rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg d') hd' 2; linarith
      have hrw2 : r_w ^ 2 ≤ ‖(σ : ℂ) + (u : ℂ) * Complex.I - ρ₀‖ ^ 2 := pow_le_pow_left₀ hrw_pos.le hdist 2
      exact norm_pos_iff.mp (by linarith [sq_pos_of_pos hrw_pos])
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr (hg_c.div hden_c hden_ne).integrableOn_Icc
  have hint_hor : ∀ (u : ℝ) (hu_in : u ∈ Set.Icc (ρ₀.im - h) (ρ₀.im + h)) (hu_far : r_w ≤ |u - ρ₀.im|)
      (d' : ℝ) (hd' : |d'| ≤ r_w / 2),
      IntervalIntegrable (fun σ : ℝ =>
        g ((σ : ℂ) + (u : ℂ) * Complex.I) / (((σ : ℂ) + (u : ℂ) * Complex.I - ρ₀) ^ 2 + (d' : ℂ) ^ 2))
        volume (ρ₀.re - α) (ρ₀.re + α) := by
    intro u hu_in hu_far d' hd'
    have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    have hg_c : ContinuousOn (fun σ : ℝ => g ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (ρ₀.re - α) (ρ₀.re + α)) :=
      hcont.comp hline.continuousOn fun σ hσ => ⟨by simpa using hσ, by simpa using hu_in⟩
    have hden_c : ContinuousOn (fun σ : ℝ => ((σ : ℂ) + (u : ℂ) * Complex.I - ρ₀) ^ 2 + (d' : ℂ) ^ 2)
        (Set.Icc (ρ₀.re - α) (ρ₀.re + α)) :=
      (((hline.sub continuous_const).pow 2).add continuous_const).continuousOn
    have hden_ne : ∀ σ ∈ Set.Icc (ρ₀.re - α) (ρ₀.re + α),
        ((σ : ℂ) + (u : ℂ) * Complex.I - ρ₀) ^ 2 + (d' : ℂ) ^ 2 ≠ 0 := by
      intro σ _
      have him_le : |u - ρ₀.im| ≤ ‖(σ : ℂ) + (u : ℂ) * Complex.I - ρ₀‖ := by
        simpa using Complex.abs_im_le_norm ((σ : ℂ) + (u : ℂ) * Complex.I - ρ₀)
      have hdist : r_w ≤ ‖(σ : ℂ) + (u : ℂ) * Complex.I - ρ₀‖ := hu_far.trans him_le
      have htri := norm_sub_norm_le (((σ : ℂ) + (u : ℂ) * Complex.I - ρ₀) ^ 2) (-((d' : ℂ) ^ 2))
      rw [sub_neg_eq_add, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at htri
      have hd'2 : d' ^ 2 ≤ (1 / 4 : ℝ) * r_w ^ 2 := by
        rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg d') hd' 2; linarith
      have hrw2 : r_w ^ 2 ≤ ‖(σ : ℂ) + (u : ℂ) * Complex.I - ρ₀‖ ^ 2 := pow_le_pow_left₀ hrw_pos.le hdist 2
      exact norm_pos_iff.mp (by linarith [sq_pos_of_pos hrw_pos])
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr (hg_c.div hden_c hden_ne).integrableOn_Icc
  have h0_le : |(0 : ℝ)| ≤ r_w / 2 := by simp; linarith
  -- Rewrite difference of `pairBoxContour` using `ΔF`
  have hdiff_eq : pairBoxContour g ρ₀ α h d - pairBoxContour g ρ₀ α h 0 =
      (1 / (2 * Real.pi) : ℂ) *
        ((∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
         (∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
         Complex.I * (∫ σ in (ρ₀.re - α)..(ρ₀.re + α), ΔF ((σ : ℂ) + ((ρ₀.im + h : ℝ) : ℂ) * Complex.I)) -
         Complex.I * (∫ σ in (ρ₀.re - α)..(ρ₀.re + α), ΔF ((σ : ℂ) + ((ρ₀.im - h : ℝ) : ℂ) * Complex.I))) := by
    unfold pairBoxContour
    simp only [Complex.ofReal_zero, zero_pow two_ne_zero, add_zero]
    have hR := (intervalIntegral.integral_sub
      (hint_vert (ρ₀.re + α) ⟨by linarith, le_rfl⟩ (by rw [add_sub_cancel_left, abs_of_pos hα]; exact min_le_left _ _) d hd)
      (by simpa only [Complex.ofReal_zero, zero_pow two_ne_zero, add_zero] using
        hint_vert (ρ₀.re + α) ⟨by linarith, le_rfl⟩ (by rw [add_sub_cancel_left, abs_of_pos hα]; exact min_le_left _ _) 0 h0_le)).symm
    have hL := (intervalIntegral.integral_sub
      (hint_vert (ρ₀.re - α) ⟨le_rfl, by linarith⟩ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hα]; exact min_le_left _ _) d hd)
      (by simpa only [Complex.ofReal_zero, zero_pow two_ne_zero, add_zero] using
        hint_vert (ρ₀.re - α) ⟨le_rfl, by linarith⟩ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hα]; exact min_le_left _ _) 0 h0_le)).symm
    have hT := (intervalIntegral.integral_sub
      (hint_hor (ρ₀.im + h) ⟨by linarith, le_rfl⟩ (by rw [add_sub_cancel_left, abs_of_pos hh]; exact min_le_right _ _) d hd)
      (by simpa only [Complex.ofReal_zero, zero_pow two_ne_zero, add_zero] using
        hint_hor (ρ₀.im + h) ⟨by linarith, le_rfl⟩ (by rw [add_sub_cancel_left, abs_of_pos hh]; exact min_le_right _ _) 0 h0_le)).symm
    have hB := (intervalIntegral.integral_sub
      (hint_hor (ρ₀.im - h) ⟨le_rfl, by linarith⟩ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh]; exact min_le_right _ _) d hd)
      (by simpa only [Complex.ofReal_zero, zero_pow two_ne_zero, add_zero] using
        hint_hor (ρ₀.im - h) ⟨le_rfl, by linarith⟩ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh]; exact min_le_right _ _) 0 h0_le)).symm
    dsimp only [ΔF]
    have hmul_sub : ∀ (a b c : ℂ), a * b - a * c = a * (b - c) := fun _ _ _ => (mul_sub _ _ _).symm
    rw [hmul_sub]; congr 1
    linear_combination hR - hL + Complex.I * hT - Complex.I * hB
  set K_bd : ℝ := (4 / 3 : ℝ) * M_g * d ^ 2 / r_w ^ 4
  have hVR : ‖∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ K_bd * (2 * h) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K_bd) fun u hu => ?_).trans_eq ?_
    · rw [Set.uIoc_of_le (by linarith)] at hu
      refine hΔ_bd _ ⟨by simp; linarith, by simp⟩ ⟨by simp; linarith [hu.1], by simp; linarith [hu.2]⟩ ?_
      have hre := Complex.abs_re_le_norm ((((ρ₀.re + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) - ρ₀)
      have hre_eq : ((((ρ₀.re + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) - ρ₀).re = α := by simp
      rw [hre_eq, abs_of_pos hα] at hre
      exact (min_le_left α h).trans hre
    · rw [show (ρ₀.im + h) - (ρ₀.im - h) = 2 * h by ring, abs_of_pos (by linarith)]
  have hVL : ‖∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ K_bd * (2 * h) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K_bd) fun u hu => ?_).trans_eq ?_
    · rw [Set.uIoc_of_le (by linarith)] at hu
      refine hΔ_bd _ ⟨by simp, by simp; linarith⟩ ⟨by simp; linarith [hu.1], by simp; linarith [hu.2]⟩ ?_
      have hre := Complex.abs_re_le_norm ((((ρ₀.re - α : ℝ) : ℂ) + (u : ℂ) * Complex.I) - ρ₀)
      have hre_eq : ((((ρ₀.re - α : ℝ) : ℂ) + (u : ℂ) * Complex.I) - ρ₀).re = -α := by simp
      rw [hre_eq, abs_neg, abs_of_pos hα] at hre
      exact (min_le_left α h).trans hre
    · rw [show (ρ₀.im + h) - (ρ₀.im - h) = 2 * h by ring, abs_of_pos (by linarith)]
  have hHT : ‖∫ σ in (ρ₀.re - α)..(ρ₀.re + α), ΔF ((σ : ℂ) + ((ρ₀.im + h : ℝ) : ℂ) * Complex.I)‖ ≤ K_bd * (2 * α) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K_bd) fun σ hσ => ?_).trans_eq ?_
    · rw [Set.uIoc_of_le (by linarith)] at hσ
      refine hΔ_bd _ ⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩ ⟨by simp; linarith, by simp⟩ ?_
      have him := Complex.abs_im_le_norm (((σ : ℂ) + ((ρ₀.im + h : ℝ) : ℂ) * Complex.I) - ρ₀)
      have him_eq : (((σ : ℂ) + ((ρ₀.im + h : ℝ) : ℂ) * Complex.I) - ρ₀).im = h := by simp
      rw [him_eq, abs_of_pos hh] at him
      exact (min_le_right α h).trans him
    · rw [show (ρ₀.re + α) - (ρ₀.re - α) = 2 * α by ring, abs_of_pos (by linarith)]
  have hHB : ‖∫ σ in (ρ₀.re - α)..(ρ₀.re + α), ΔF ((σ : ℂ) + ((ρ₀.im - h : ℝ) : ℂ) * Complex.I)‖ ≤ K_bd * (2 * α) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K_bd) fun σ hσ => ?_).trans_eq ?_
    · rw [Set.uIoc_of_le (by linarith)] at hσ
      refine hΔ_bd _ ⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩ ⟨by simp, by simp; linarith⟩ ?_
      have him := Complex.abs_im_le_norm (((σ : ℂ) + ((ρ₀.im - h : ℝ) : ℂ) * Complex.I) - ρ₀)
      have him_eq : (((σ : ℂ) + ((ρ₀.im - h : ℝ) : ℂ) * Complex.I) - ρ₀).im = -h := by simp
      rw [him_eq, abs_neg, abs_of_pos hh] at him
      exact (min_le_right α h).trans him
    · rw [show (ρ₀.re + α) - (ρ₀.re - α) = 2 * α by ring, abs_of_pos (by linarith)]
  rw [hdiff_eq, norm_mul, show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
  have hsum_bd : ‖(∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
        (∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
        Complex.I * (∫ σ in (ρ₀.re - α)..(ρ₀.re + α), ΔF ((σ : ℂ) + ((ρ₀.im + h : ℝ) : ℂ) * Complex.I)) -
        Complex.I * (∫ σ in (ρ₀.re - α)..(ρ₀.re + α), ΔF ((σ : ℂ) + ((ρ₀.im - h : ℝ) : ℂ) * Complex.I))‖ ≤
      K_bd * (2 * h) + K_bd * (2 * h) + K_bd * (2 * α) + K_bd * (2 * α) := by
    have h1 := norm_sub_le
      ((∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
       (∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
       Complex.I * (∫ σ in (ρ₀.re - α)..(ρ₀.re + α), ΔF ((σ : ℂ) + ((ρ₀.im + h : ℝ) : ℂ) * Complex.I)))
      (Complex.I * (∫ σ in (ρ₀.re - α)..(ρ₀.re + α), ΔF ((σ : ℂ) + ((ρ₀.im - h : ℝ) : ℂ) * Complex.I)))
    have h2 := norm_add_le
      ((∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
       (∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)))
      (Complex.I * (∫ σ in (ρ₀.re - α)..(ρ₀.re + α), ΔF ((σ : ℂ) + ((ρ₀.im + h : ℝ) : ℂ) * Complex.I)))
    have h3 := norm_sub_le
      (∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))
      (∫ u in (ρ₀.im - h)..(ρ₀.im + h), ΔF (((ρ₀.re - α : ℝ) : ℂ) + (u : ℂ) * Complex.I))
    rw [norm_mul, Complex.norm_I, one_mul] at h1 h2
    linarith
  have hfinal : (1 / (2 * Real.pi)) * (K_bd * (2 * h) + K_bd * (2 * h) + K_bd * (2 * α) + K_bd * (2 * α)) =
      (4 / (3 * Real.pi)) * (2 * h + 2 * α) * M_g / r_w ^ 4 * d ^ 2 := by
    dsimp only [K_bd]; field_simp [Real.pi_pos.ne', (pow_pos hrw_pos 4).ne']; ring
  exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans hfinal.le

/-! ## 3. Explicit Perforated-Wall Boundary Cap `≤ 289 / 256` (`companion-result` Thm. 2) -/

/-- Exact complex squared-modulus factorization for a coalescing pair `ρ₀ ± i d`:
`‖(s - ρ₀)² + d²‖² = ((s.re - ρ₀.re)² + (s.im - ρ₀.im - d)²) * ((s.re - ρ₀.re)² + (s.im - ρ₀.im + d)²)`. -/
lemma norm_sq_pair_factor_eq (s ρ₀ : ℂ) (d : ℝ) :
    ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2 =
      ((s.re - ρ₀.re) ^ 2 + (s.im - ρ₀.im - d) ^ 2) *
      ((s.re - ρ₀.re) ^ 2 + (s.im - ρ₀.im + d) ^ 2) := by
  have hfac : (s - ρ₀) ^ 2 + (d : ℂ) ^ 2 =
      (s - (ρ₀ + (d : ℂ) * Complex.I)) * (s - (ρ₀ - (d : ℂ) * Complex.I)) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (d : ℂ) ^ 2 * hI2
  rw [hfac, norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring

/-- **Headline `companion-result` Thm. 2B — Explicit Perforated-Wall Boundary Cap `≤ 289 / 256`:**
For any scale `L_T > 0`, pair half-split `d = π η / L_T`, box half-width `α = 2π δ_b / L_T`
with `0 ≤ η ≤ 1 / 2` and `1 ≤ δ_b` (reusing `F151ZeroHardGapAH.{tiny_box_pair_wall_cap,
tiny_box_wall_cap_eta_half}`):
1. On BOTH vertical walls `|s.re - ρ₀.re| = α` (uniformly over ALL `s.im ∈ ℝ`):
   `‖(s - ρ₀)²‖² ≤ (1 + η² / (16 δ_b²)) * ‖(s - ρ₀)² + d²‖² ≤ (1 + η² / (4 δ_b²))² * ‖(s - ρ₀)² + d²‖² ≤ (289 / 256) * ‖(s - ρ₀)² + d²‖²`;
2. On BOTH horizontal walls `|s.im - ρ₀.im| = h ≥ 2 α` (uniformly over ALL `s.re ∈ ℝ`):
   `‖(s - ρ₀)²‖² ≤ (289 / 256) * ‖(s - ρ₀)² + d²‖²`;
3. Sharp constant attainment: `(1 + (1 / 2)² / (4 * 1²))² = 289 / 256`. -/
theorem perforated_wall_boundary_cap_289_256 {L_T η δ_b : ℝ}
    (hLT : 0 < L_T) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hδ : 1 ≤ δ_b) :
    let α : ℝ := 2 * Real.pi * δ_b / L_T
    let d : ℝ := Real.pi * η / L_T
    (1 + η ^ 2 / (4 * δ_b ^ 2)) ^ 2 ≤ 289 / 256 ∧
    (∀ (s ρ₀ : ℂ), |s.re - ρ₀.re| = α →
      ‖(s - ρ₀) ^ 2‖ ^ 2 ≤ (1 + η ^ 2 / (16 * δ_b ^ 2)) * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2 ∧
      ‖(s - ρ₀) ^ 2‖ ^ 2 ≤ (289 / 256 : ℝ) * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2) ∧
    (∀ (s ρ₀ : ℂ), 2 * α ≤ |s.im - ρ₀.im| →
      ‖(s - ρ₀) ^ 2‖ ^ 2 ≤ (289 / 256 : ℝ) * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2) ∧
    (1 + (1 / 2 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2)) ^ 2 = 289 / 256 := by
  intro α d
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hcap := tiny_box_wall_cap_eta_half η δ_b hη0 hη1 hδ
  have hratio : d ^ 2 / (4 * α ^ 2) = η ^ 2 / (16 * δ_b ^ 2) := by
    dsimp only [α, d]; field_simp [hLT.ne', Real.pi_pos.ne', (by linarith : δ_b ≠ 0)]; ring
  have hratio_sq : d ^ 2 / α ^ 2 = η ^ 2 / (4 * δ_b ^ 2) := by
    dsimp only [α, d]; field_simp [hLT.ne', Real.pi_pos.ne', (by linarith : δ_b ≠ 0)]; ring
  refine ⟨hcap.1, ?_, ?_, hcap.2⟩
  · intro s ρ₀ hre
    have hre_sq : (s.re - ρ₀.re) ^ 2 = α ^ 2 := by rw [← sq_abs, hre]
    have hwall := tiny_box_pair_wall_cap α (s.im - ρ₀.im) d hα_pos
    have hnsq_lhs : ‖(s - ρ₀) ^ 2‖ ^ 2 = (α ^ 2 + (s.im - ρ₀.im) ^ 2) ^ 2 := by
      rw [norm_pow, ← pow_mul, show 2 * 2 = 2 * 2 from rfl, pow_mul, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]; rw [← sq, ← sq, hre_sq]
    have hnsq_rhs : ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2 =
        (α ^ 2 + (s.im - ρ₀.im - d) ^ 2) * (α ^ 2 + (s.im - ρ₀.im + d) ^ 2) := by
      rw [norm_sq_pair_factor_eq, hre_sq]
    have h1 : ‖(s - ρ₀) ^ 2‖ ^ 2 ≤ (1 + η ^ 2 / (16 * δ_b ^ 2)) * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2 := by
      rw [hnsq_lhs, hnsq_rhs, ← hratio]; exact hwall.2.1
    have h2 : 1 + η ^ 2 / (16 * δ_b ^ 2) ≤ 289 / 256 := by
      rw [← hratio]
      exact hwall.2.2.trans (by rw [hratio_sq]; exact hcap.1)
    exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))⟩
  · intro s ρ₀ him
    have hd_le : d ≤ |s.im - ρ₀.im| / 8 := by
      have hd_eq : d = (η / (4 * δ_b)) * (2 * α) := by
        dsimp only [α, d]; field_simp [hLT.ne', Real.pi_pos.ne', (by linarith : δ_b ≠ 0)]; ring
      have hfac : η / (4 * δ_b) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      calc d = (η / (4 * δ_b)) * (2 * α) := hd_eq
        _ ≤ (1 / 8 : ℝ) * (2 * α) := mul_le_mul_of_nonneg_right hfac (by positivity)
        _ ≤ (1 / 8 : ℝ) * |s.im - ρ₀.im| := mul_le_mul_of_nonneg_left him (by norm_num)
        _ = |s.im - ρ₀.im| / 8 := by ring
    have hd_nn : 0 ≤ d := by dsimp only [d]; positivity
    have hnorm_ge : 2 * α ≤ ‖s - ρ₀‖ :=
      him.trans (by simpa using Complex.abs_im_le_norm (s - ρ₀))
    have hd2_le : d ^ 2 ≤ (1 / 64 : ℝ) * ‖s - ρ₀‖ ^ 2 := by
      have hd_n : d ≤ ‖s - ρ₀‖ / 8 := hd_le.trans (div_le_div_of_nonneg_right
        (by simpa using Complex.abs_im_le_norm (s - ρ₀)) (by norm_num))
      have := pow_le_pow_left₀ hd_nn hd_n 2
      linarith [show (‖s - ρ₀‖ / 8) ^ 2 = (1 / 64 : ℝ) * ‖s - ρ₀‖ ^ 2 by ring]
    have htri := norm_sub_norm_le ((s - ρ₀) ^ 2) (-((d : ℂ) ^ 2))
    rw [sub_neg_eq_add, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hd_nn] at htri
    have hlb : (63 / 64 : ℝ) * ‖(s - ρ₀) ^ 2‖ ≤ ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ := by
      rw [norm_pow]; linarith
    have hsq := pow_le_pow_left₀ (by positivity) hlb 2
    have hconst : ((63 / 64 : ℝ) ^ 2)⁻¹ ≤ 289 / 256 := by norm_num
    have hmul : (63 / 64 : ℝ) ^ 2 * ‖(s - ρ₀) ^ 2‖ ^ 2 ≤ ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2 := by
      rwa [mul_pow] at hsq
    calc ‖(s - ρ₀) ^ 2‖ ^ 2 = ((63 / 64 : ℝ) ^ 2)⁻¹ * ((63 / 64 : ℝ) ^ 2 * ‖(s - ρ₀) ^ 2‖ ^ 2) := by ring
      _ ≤ ((63 / 64 : ℝ) ^ 2)⁻¹ * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ ≤ (289 / 256 : ℝ) * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hconst (sq_nonneg _)

end

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Concrete witness: `pairResSum` on `H(z) = z²` at `ρ₀ = 1` equals `2` for ALL `d : ℝ`,
and `perforated_wall_boundary_cap_289_256` attains `289 / 256` at `η = 1/2, δ_b = 1`. -/
example :
    (1 + (1 / 2 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2)) ^ 2 = 289 / 256 ∧
    ContinuousAt (pairResSum (fun z : ℂ => z ^ 2) 1) 0 :=
  ⟨(perforated_wall_boundary_cap_289_256 (L_T := 10) (η := 1 / 2) (δ_b := 1)
      (by norm_num) (by norm_num) le_rfl le_rfl).2.2.2,
   (close_pair_analytic_residue_cancel_O_sq (analyticAt_id.pow 2)).2⟩

end BallotBessel.ShellBase
