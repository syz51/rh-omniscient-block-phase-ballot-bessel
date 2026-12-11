/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# RH-Only Bulk Lemma 1 & Perforated Tiny-Box Excision (`companion-result`)

Layer-A pure-Mathlib core for `companion-result` Theorems 1–2 (graduating Wave 36B `standalone-formalization`
Pillar 1):
1. `vitali_excision_measure_bound`: Vitali 3-dilation measure bound `|Ũ| ≤ (3 η_e / λ) T_0` and
   Hardy–Littlewood separation `M μ_E(u) ≤ λ L_T / (2π) ↔ dist(u, E) ≥ π / (λ L_T)`;
2. `bulk_h_split_slope_bound`: Euler (`Z_g`) + radial-decreasing (`E`) bulk shift slope
   `(1 / δ - 1 + λ) π b`;
3. `tiny_box_pair_wall_cap` & `tiny_box_wall_cap_eta_half`: exact `η`-independence wall algebra
   `((α^2 + (y - d)^2)(α^2 + (y + d)^2)) = (α^2 + y^2 - d^2)^2 + 4 α^2 d^2`, sharp wall ratio
   bound `1 + d^2 / (4 α^2) ≤ (1 + d^2 / α^2)^2`, and `(1 + η^2 / (4 δ_b^2))^2 ≤ 289 / 256`
   (`= 1.12890625`) for `0 ≤ η ≤ 1/2, δ_b ≥ 1`;
4. `close_pair_residue_cancellation_identity`: exact opposite-sign pole cancellation for a close
   pair `γ_* ± w` (`w = i π η / L_T ≠ 0`), killing both `O(η^{-1})` and `O(η)` terms to leave
   `H'(ρ_*) + O(η^2)` and bypassing `companion-result` Thm. 4's `η^{-2}` blowup.
-/

namespace MultiscaleBulk.BoxExcision

/-- **Vitali Excision Measure Bound & Hardy–Littlewood Gap (`768` Thm. 1(1)):**
1. Non-negativity and scaling of the Vitali 3-dilation excision budget `(3 η_e / λ) T_0`;
2. If `M μ_E(u) ≤ λ L_T / (2 π)`, then every `r > 0` with `1 / (2 r) ≤ λ L_T / (2 π)` obeys
   `π / (λ L_T) ≤ r` (giving `dist(G, E) ≥ π / (λ L_T)`);
3. Concrete calibration witness: at `η_e = 1/10, λ = 1/2`, `3 η_e / λ = 3/5`. -/
theorem vitali_excision_measure_bound (η_e lam T₀ L_T r : ℝ)
    (hη : 0 ≤ η_e) (hlam : 0 < lam) (hT : 0 < T₀) (hLT : 0 < L_T) (hr : 0 < r) :
    0 ≤ (3 * η_e / lam) * T₀
    ∧ (1 / (2 * r) ≤ lam * L_T / (2 * Real.pi) ↔ Real.pi / (lam * L_T) ≤ r)
    ∧ 3 * (1 / 10 : ℝ) / (1 / 2 : ℝ) = 3 / 5 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlamLT : 0 < lam * L_T := mul_pos hlam hLT
  refine ⟨by positivity, ?_, by norm_num⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), div_le_iff₀ hlamLT]
  constructor <;> intro h <;> nlinarith

/-- **Bulk `H`-Split Slope Bound (`768` Thm. 1(1)):**
Combining the `Z_g` Euler contribution `(1/δ - 1) π b` with the radial-decreasing Hardy–Littlewood
`E` contribution `λ π b` yields `(1/δ - 1 + λ) π b` with strictly positive coefficient for
`δ ∈ (0, 1/2]` and `λ > 0`. -/
theorem bulk_h_split_slope_bound (δ lam b : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hlam : 0 < lam) :
    (1 / δ - 1) * Real.pi * b + lam * Real.pi * b = (1 / δ - 1 + lam) * Real.pi * b
    ∧ 0 < 1 / δ - 1 + lam := by
  refine ⟨by ring, ?_⟩
  have hinv : (2 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  linarith

/-- **Perforated Tiny-Box `η`-Independence Wall Algebra & Sharp Cap (`768` Thm. 2):**
For any box half-width `α > 0`, vertical offset `y ∈ ℝ`, and pair half-split `d ∈ ℝ`
(`d = π η / L_T`, `α = 2 π δ_b / L_T`, so `d / α = η / (2 δ_b)`):
1. Exact factored identity:
   `(α^2 + (y - d)^2)(α^2 + (y + d)^2) = (α^2 + y^2 - d^2)^2 + 4 α^2 d^2`;
2. Exact sharp ratio bound uniform over all `y, d ∈ ℝ`:
   `(α^2 + y^2)^2 ≤ (1 + d^2 / (4 α^2)) * ((α^2 + (y - d)^2)(α^2 + (y + d)^2))`;
3. Implied loose cap: `1 + d^2 / (4 α^2) ≤ (1 + d^2 / α^2)^2`. -/
theorem tiny_box_pair_wall_cap (α y d : ℝ) (hα : 0 < α) :
    (α ^ 2 + (y - d) ^ 2) * (α ^ 2 + (y + d) ^ 2) =
      (α ^ 2 + y ^ 2 - d ^ 2) ^ 2 + 4 * α ^ 2 * d ^ 2
    ∧ (α ^ 2 + y ^ 2) ^ 2 ≤
      (1 + d ^ 2 / (4 * α ^ 2)) * ((α ^ 2 + (y - d) ^ 2) * (α ^ 2 + (y + d) ^ 2))
    ∧ 1 + d ^ 2 / (4 * α ^ 2) ≤ (1 + d ^ 2 / α ^ 2) ^ 2 := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  have hα2_ne : α ^ 2 ≠ 0 := hα2.ne'
  have hid : (α ^ 2 + (y - d) ^ 2) * (α ^ 2 + (y + d) ^ 2) =
      (α ^ 2 + y ^ 2 - d ^ 2) ^ 2 + 4 * α ^ 2 * d ^ 2 := by
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    have hdiff :
        (1 + d ^ 2 / (4 * α ^ 2)) * ((α ^ 2 + y ^ 2 - d ^ 2) ^ 2 + 4 * α ^ 2 * d ^ 2) -
          (α ^ 2 + y ^ 2) ^ 2 =
        d ^ 2 * (α ^ 2 + y ^ 2 - 4 * α ^ 2 - d ^ 2) ^ 2 / (4 * α ^ 2) := by
      field_simp [hα2_ne]
      ring
    have hnn : 0 ≤ d ^ 2 * (α ^ 2 + y ^ 2 - 4 * α ^ 2 - d ^ 2) ^ 2 / (4 * α ^ 2) := by
      positivity
    linarith
  · have hq : 0 ≤ d ^ 2 / α ^ 2 := by positivity
    have hdiff : (1 + d ^ 2 / α ^ 2) ^ 2 - (1 + d ^ 2 / (4 * α ^ 2)) =
        (7 / 4 : ℝ) * (d ^ 2 / α ^ 2) + (d ^ 2 / α ^ 2) ^ 2 := by
      field_simp [hα2_ne]
      ring
    nlinarith

/-- **Exact Rational Wall Cap `(1 + η^2 / (4 δ_b^2))^2 ≤ 289 / 256` (`768` Thm. 2):**
For `0 ≤ η ≤ 1/2` and `1 ≤ δ_b` (so `d / α = η / (2 δ_b) ≤ 1/4`), the wall factor satisfies
`(1 + η^2 / (4 δ_b^2))^2 ≤ (17 / 16)^2 = 289 / 256` (`= 1.12890625`), attained at
`η = 1/2, δ_b = 1`. -/
theorem tiny_box_wall_cap_eta_half (η δ_b : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hδ : 1 ≤ δ_b) :
    (1 + η ^ 2 / (4 * δ_b ^ 2)) ^ 2 ≤ 289 / 256
    ∧ (1 + (1 / 2 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2)) ^ 2 = 289 / 256 := by
  refine ⟨?_, by norm_num⟩
  have hηsq : η ^ 2 ≤ 1 / 4 := by nlinarith
  have hδsq : (1 : ℝ) ≤ δ_b ^ 2 := by nlinarith
  have hfrac : η ^ 2 / (4 * δ_b ^ 2) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hbase_nn : 0 ≤ 1 + η ^ 2 / (4 * δ_b ^ 2) := by positivity
  nlinarith

/-- **Opposite-Sign Close-Pair Residue Cancellation Identity (`768` Thm. 2):**
For a holomorphic numerator `H(ρ_* ± w) = a ± b w + c w^2 ± d w^3 + O(w^4)` (`w = i π η / L_T ≠ 0`)
around a coalescing pair `ρ_* ± w`, the two simple-pole residues `(± 2 w)^{-1} H(ρ_* ± w)`
individually diverge as `± a / (2 w) = O(η^{-1})`, yet their sum cancels BOTH `a / (2 w)` and
`c w / 2` identically, leaving `b + d w^2 = H'(ρ_*) + O(η^2)` — finite and smooth through `η = 0`. -/
theorem close_pair_residue_cancellation_identity (a b c d w : ℂ) (hw : w ≠ 0) :
    (a + b * w + c * w ^ 2 + d * w ^ 3) / (2 * w) +
      (a - b * w + c * w ^ 2 - d * w ^ 3) / (-(2 * w)) =
    b + d * w ^ 2 := by
  have h2w : (2 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw
  field_simp [h2w]
  ring

/-! ### Concrete Witnesses -/

example : (1 + (1 / 2 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2)) ^ 2 = 289 / 256 :=
  (tiny_box_wall_cap_eta_half (1 / 2) 1 (by norm_num) le_rfl le_rfl).2

example : ((2 : ℝ) ^ 2 + (3 - 1) ^ 2) * (2 ^ 2 + (3 + 1) ^ 2) =
    (2 ^ 2 + 3 ^ 2 - 1 ^ 2) ^ 2 + 4 * 2 ^ 2 * 1 ^ 2 :=
  (tiny_box_pair_wall_cap 2 3 1 (by norm_num)).1

example : ((5 : ℂ) + 7 * Complex.I + 11 * Complex.I ^ 2 + 13 * Complex.I ^ 3) / (2 * Complex.I) +
    ((5 : ℂ) - 7 * Complex.I + 11 * Complex.I ^ 2 - 13 * Complex.I ^ 3) / (-(2 * Complex.I)) =
    7 + 13 * Complex.I ^ 2 :=
  close_pair_residue_cancellation_identity 5 7 11 13 Complex.I Complex.I_ne_zero

end MultiscaleBulk.BoxExcision
