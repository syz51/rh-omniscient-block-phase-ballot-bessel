/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option autoImplicit false

/-!
# Spread `Adv A` Exact Peak `c_* = 2√2` & Universal `B₂(C₀)` Shift Collapse (`companion-result`, Thms. 1 & 3 Core)

Certifies the Layer-A core of Spread `Adv A` sharpness and Theorem 3 (`B₂` Collapse):
1. Exact unique stationarity `c_* = 2√2` of `ψ(c) = (1/c) ∫₁² log(1 + c²/t²) dt` with
   exact closed form `ψ_max = 2 (arctan(1/√2) - arctan(1/(2√2)))` and global sign flip;
2. Exact `BFH` 9-RH cutoff exponent `((2k - 1)/(2k)) * (4k / (4k - 1)) = 1 - 1/(4k - 1) < 1`
   (`2/3` at `k = 1`, slack `1/3 > 0`, forcing `Θ_AdvA = 0`);
3. Exact universal elementary `B₂` shift-kernel inequality
   `log(1 + (b² + 2b)/(1 + u²)) ≤ (b² + 2b) log(1 + u⁻²)` for all `b ≥ 1, u > 0`,
   summed over any `Finset` of shifted zeros;
4. Exact `B₂` collapse threshold `max(0, 2 - 1/k - 1) = 0 ↔ k ≤ 1` (`Θ_{B₂}(1, 0, 1) = 0`).
-/

namespace MultiscaleBulk.OptHarper

open scoped BigOperators

/-- Spread `Adv A` normalized shift-excess function
`ψ(c) = (1/c) ∫₁² log(1 + c²/t²) dt`. -/
noncomputable def psiSpread (c : ℝ) : ℝ :=
  (2 * Real.log (1 + c ^ 2 / 4) - Real.log (1 + c ^ 2)) / c
    + 2 * (Real.arctan (2 / c) - Real.arctan (1 / c))

/-- Exact maximizer `c_* = 2 √2`. -/
noncomputable def cStarSpread : ℝ :=
  2 * Real.sqrt 2

/-- **Theorem 3A (Spread `Adv A` Exact Unique Peak `c_* = 2√2` & Closed Form `ψ_max`):**
The numerator `N(c) := 2 log(1 + c²/4) - log(1 + c²)` of `-c² ψ'(c)` vanishes uniquely
at `c_* = 2√2` on `(0, ∞)`, is strictly negative on `(0, 2√2)` (`ψ` increasing) and
strictly positive on `(2√2, ∞)` (`ψ` decreasing), and gives the exact closed form
`ψ(2√2) = 2 (arctan(1/√2) - arctan(1/(2√2)))`. -/
theorem spread_advA_c_star_exact_stationarity :
    0 < cStarSpread
    ∧ cStarSpread ^ 2 = 8
    ∧ 2 * Real.log (1 + cStarSpread ^ 2 / 4) - Real.log (1 + cStarSpread ^ 2) = 0
    ∧ (∀ c : ℝ, 0 < c → c < cStarSpread →
        2 * Real.log (1 + c ^ 2 / 4) - Real.log (1 + c ^ 2) < 0)
    ∧ (∀ c : ℝ, cStarSpread < c →
        0 < 2 * Real.log (1 + c ^ 2 / 4) - Real.log (1 + c ^ 2))
    ∧ psiSpread cStarSpread =
        2 * (Real.arctan (1 / Real.sqrt 2) - Real.arctan (1 / (2 * Real.sqrt 2))) := by
  have hsr2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc_pos : 0 < cStarSpread := by unfold cStarSpread; positivity
  have hc_sq : cStarSpread ^ 2 = 8 := by
    unfold cStarSpread
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hlog_id : ∀ c : ℝ, 2 * Real.log (1 + c ^ 2 / 4) - Real.log (1 + c ^ 2) =
      Real.log ((1 + c ^ 2 / 4) ^ 2 / (1 + c ^ 2)) := by
    intro c
    have h1 : 0 < 1 + c ^ 2 / 4 := by positivity
    have h2 : 0 < 1 + c ^ 2 := by positivity
    rw [Real.log_div (pow_pos h1 2).ne' h2.ne', Real.log_pow]
    ring
  have hzero : 2 * Real.log (1 + cStarSpread ^ 2 / 4) - Real.log (1 + cStarSpread ^ 2) = 0 := by
    rw [hlog_id, hc_sq]
    norm_num
  have hlt : ∀ c : ℝ, 0 < c → c < cStarSpread →
      2 * Real.log (1 + c ^ 2 / 4) - Real.log (1 + c ^ 2) < 0 := by
    intro c hc0 hclt
    rw [hlog_id]
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
    have hc2_lt : c ^ 2 < 8 := by nlinarith
    have hdiff : (1 + c ^ 2) - (1 + c ^ 2 / 4) ^ 2 = c ^ 2 * (8 - c ^ 2) / 16 := by ring
    have hnum_lt : (1 + c ^ 2 / 4) ^ 2 < 1 + c ^ 2 := by
      have : 0 < c ^ 2 * (8 - c ^ 2) / 16 := by positivity
      linarith
    have hden_pos : 0 < 1 + c ^ 2 := by positivity
    have hq_pos : 0 < (1 + c ^ 2 / 4) ^ 2 / (1 + c ^ 2) := by positivity
    have hq_lt1 : (1 + c ^ 2 / 4) ^ 2 / (1 + c ^ 2) < 1 := (div_lt_one hden_pos).mpr hnum_lt
    exact Real.log_neg hq_pos hq_lt1
  have hgt : ∀ c : ℝ, cStarSpread < c →
      0 < 2 * Real.log (1 + c ^ 2 / 4) - Real.log (1 + c ^ 2) := by
    intro c hcgt
    rw [hlog_id]
    have hc0 : 0 < c := lt_trans hc_pos hcgt
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
    have hc2_gt : 8 < c ^ 2 := by nlinarith
    have hdiff : (1 + c ^ 2 / 4) ^ 2 - (1 + c ^ 2) = c ^ 2 * (c ^ 2 - 8) / 16 := by ring
    have hnum_gt : 1 + c ^ 2 < (1 + c ^ 2 / 4) ^ 2 := by
      have : 0 < c ^ 2 * (c ^ 2 - 8) / 16 := by positivity
      linarith
    have hden_pos : 0 < 1 + c ^ 2 := by positivity
    have hq_gt1 : 1 < (1 + c ^ 2 / 4) ^ 2 / (1 + c ^ 2) := (one_lt_div hden_pos).mpr hnum_gt
    exact Real.log_pos hq_gt1
  have hpsi : psiSpread cStarSpread =
      2 * (Real.arctan (1 / Real.sqrt 2) - Real.arctan (1 / (2 * Real.sqrt 2))) := by
    unfold psiSpread
    rw [hzero, zero_div, zero_add]
    unfold cStarSpread
    have h2over : (2 : ℝ) / (2 * Real.sqrt 2) = 1 / Real.sqrt 2 := by
      field_simp [hsr2_pos.ne']
    rw [h2over]
  exact ⟨hc_pos, hc_sq, hzero, hlt, hgt, hpsi⟩

/-- **Theorem 3B (Spread `Adv A` 9-RH Sublinear Cutoff & `Θ_AdvA = 0`):**
For every `k > 1/2`, the `BFH` #5 survival cutoff `M < b_k^{4k/(4k-1)}` with
`b_k ≍ L_T^{1 - 1/(2k)} L_2^{-1}` caps the `L_T`-exponent of `M` strictly below `1`:
`((2k - 1)/(2k)) * (4k / (4k - 1)) = 1 - 1 / (4k - 1) < 1` (`2/3` with slack `1/3` at `k = 1`). -/
theorem spread_advA_bfh_cutoff_exponent {k : ℝ} (hk : 1 / 2 < k) :
    ((2 * k - 1) / (2 * k)) * ((4 * k) / (4 * k - 1)) = 1 - 1 / (4 * k - 1)
    ∧ 1 - 1 / (4 * k - 1) < 1
    ∧ (k = 1 → (1 : ℝ) - 1 / (4 * k - 1) = 2 / 3) := by
  have hk0 : 0 < k := by linarith
  have h4k : 0 < 4 * k - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h2k : (2 * k : ℝ) ≠ 0 := by linarith
    have h4kne : (4 * k - 1 : ℝ) ≠ 0 := by linarith
    calc ((2 * k - 1) / (2 * k)) * ((4 * k) / (4 * k - 1))
        = (2 * (2 * k - 1)) / (4 * k - 1) := by field_simp [h2k, h4kne]; ring
      _ = ((4 * k - 1) - 1) / (4 * k - 1) := by ring
      _ = 1 - 1 / (4 * k - 1) := by rw [sub_div, div_self h4kne]
  · have : 0 < 1 / (4 * k - 1) := div_pos zero_lt_one h4k
    linarith
  · intro hk1; rw [hk1]; norm_num

/-- Elementary real Bernoulli inequality: for `A ≥ 1` and `x ≥ 0`, `1 + A x ≤ (1 + x)^A`. -/
lemma real_bernoulli_rpow {A x : ℝ} (hA : 1 ≤ A) (hx : 0 ≤ x) :
    1 + A * x ≤ (1 + x) ^ A := by
  let g : ℝ → ℝ := fun t => (1 + t) ^ A - 1 - A * t
  have hcont : ContinuousOn g (Set.Ici 0) := by
    intro t ht
    have h1t : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have h1 : ContinuousAt (fun s : ℝ => (1 + s) ^ A) t :=
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1t.ne'))
    have h2 : ContinuousAt (fun s : ℝ => 1 + A * s) t :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have : g = fun s => (1 + s) ^ A - 1 - A * s := rfl
    have hsub : ContinuousAt g t := (h1.sub continuousAt_const).sub (continuousAt_const.mul continuousAt_id)
    exact hsub.continuousWithinAt
  have hderiv_nn : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => (1 + s) ^ A) (1 * A * (1 + t) ^ (A - 1)) t := by
      have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 t := (hasDerivAt_id t).const_add 1
      exact ha.rpow_const (Or.inl h1t.ne')
    have hd : HasDerivAt g (A * (1 + t) ^ (A - 1) - A) t := by
      have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
      have hlin : HasDerivAt (fun s : ℝ => A * s) (A * 1) t := (hasDerivAt_id t).const_mul A
      have hcomb := (hd1.sub hconst).sub hlin
      convert hcomb using 1
      ring
    rw [hd.deriv]
    have hpow_ge : 1 ≤ (1 + t) ^ (A - 1) :=
      Real.one_le_rpow (by linarith) (by linarith)
    nlinarith
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht => by
        rw [interior_Ici] at ht
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have h1t : (0 : ℝ) < 1 + t := by linarith
        have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 t := (hasDerivAt_id t).const_add 1
        have hd1 : HasDerivAt (fun s : ℝ => (1 + s) ^ A) (1 * A * (1 + t) ^ (A - 1)) t :=
          ha.rpow_const (Or.inl h1t.ne')
        have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
        have hlin : HasDerivAt (fun s : ℝ => A * s) (A * 1) t := (hasDerivAt_id t).const_mul A
        exact ((hd1.sub hconst).sub hlin).differentiableAt.differentiableWithinAt)
      hderiv_nn
  have h0le : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hg0 : g 0 = 0 := by
    dsimp [g]
    simp
  dsimp [g] at h0le
  linarith

/-- **Theorem 3C (Universal Elementary `B₂` Shift-Kernel Inequality):**
For every `b ≥ 1` and `u ≠ 0`:
`log(((1 + b)² + u²) / (1 + u²)) = log(1 + (b² + 2b)/(1 + u²)) ≤ (b² + 2b) log(1 + 1 / u²)`. -/
theorem b2_universal_shift_kernel_bound {b u : ℝ} (hb : 1 ≤ b) (hu : u ≠ 0) :
    Real.log (((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2)) ≤
      (b ^ 2 + 2 * b) * Real.log (1 + 1 / u ^ 2) := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hA : 1 ≤ b ^ 2 + 2 * b := by nlinarith
  have hA_pos : 0 < b ^ 2 + 2 * b := by linarith
  have hrew : ((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2) = 1 + (b ^ 2 + 2 * b) / (1 + u ^ 2) := by
    field_simp [(show 1 + u ^ 2 ≠ 0 by linarith)]
    ring
  rw [hrew]
  have hstep1 : 1 + (b ^ 2 + 2 * b) / (1 + u ^ 2) ≤ 1 + (b ^ 2 + 2 * b) * (1 / u ^ 2) := by
    have hinv : (1 : ℝ) / (1 + u ^ 2) ≤ 1 / u ^ 2 := by
      exact one_div_le_one_div_of_le hu2 (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hinv hA_pos.le
    have : (b ^ 2 + 2 * b) / (1 + u ^ 2) = (b ^ 2 + 2 * b) * (1 / (1 + u ^ 2)) := by ring
    linarith
  have hstep2 : 1 + (b ^ 2 + 2 * b) * (1 / u ^ 2) ≤ (1 + 1 / u ^ 2) ^ (b ^ 2 + 2 * b) :=
    real_bernoulli_rpow hA (div_pos zero_lt_one hu2).le
  have hlhs_pos : 0 < 1 + (b ^ 2 + 2 * b) / (1 + u ^ 2) := by positivity
  have hbase_pos : 0 < 1 + 1 / u ^ 2 := by positivity
  calc Real.log (1 + (b ^ 2 + 2 * b) / (1 + u ^ 2))
      ≤ Real.log ((1 + 1 / u ^ 2) ^ (b ^ 2 + 2 * b)) :=
        Real.log_le_log hlhs_pos (le_trans hstep1 hstep2)
    _ = (b ^ 2 + 2 * b) * Real.log (1 + 1 / u ^ 2) :=
        Real.log_rpow hbase_pos _

/-- **Corollary 3D (Finite-Sum `B₂(C₀)` Universal Shift Bound):**
Summing `b2_universal_shift_kernel_bound` over any finite set `s` of nonzero shifted zeros
`u_m ≠ 0` with `∑_{m ∈ s} log(1 + u_m⁻²) ≤ log C₀` yields
`H_n(b) ≤ (1/2) (b² + 2b) log C₀ + log(1 + b) - π b` for all `b ≥ 1`. -/
theorem b2_finite_sum_shift_bound {ι : Type*} (s : Finset ι) (u : ι → ℝ) {b C₀ : ℝ}
    (hb : 1 ≤ b) (hu : ∀ m ∈ s, u m ≠ 0)
    (hC₀ : ∑ m ∈ s, Real.log (1 + 1 / (u m) ^ 2) ≤ Real.log C₀) :
    (1 / 2 : ℝ) * (∑ m ∈ s, Real.log (((1 + b) ^ 2 + (u m) ^ 2) / (1 + (u m) ^ 2)))
      + Real.log (1 + b) - Real.pi * b ≤
      (1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ + Real.log (1 + b) - Real.pi * b := by
  have hA_nn : 0 ≤ b ^ 2 + 2 * b := by nlinarith
  have hsum : ∑ m ∈ s, Real.log (((1 + b) ^ 2 + (u m) ^ 2) / (1 + (u m) ^ 2)) ≤
      ∑ m ∈ s, (b ^ 2 + 2 * b) * Real.log (1 + 1 / (u m) ^ 2) :=
    Finset.sum_le_sum (fun m hm => b2_universal_shift_kernel_bound hb (hu m hm))
  rw [← Finset.mul_sum] at hsum
  have hmul : (b ^ 2 + 2 * b) * (∑ m ∈ s, Real.log (1 + 1 / (u m) ^ 2)) ≤
      (b ^ 2 + 2 * b) * Real.log C₀ :=
    mul_le_mul_of_nonneg_left hC₀ hA_nn
  linarith

/-- **Theorem 3E (`B₂` Collapse Threshold `k ≤ 1` & `Θ_{B₂}(1, 0, 1) = 0`):**
With `b_k ≍ L_T^{1 - 1/(2k)} L_2^{-1}`, `b_k² ≍ L_T^{2 - 1/k} L_2^{-2}` stays `o(L_T)` iff
`2 - 1/k ≤ 1`, i.e., `k ≤ 1` (excess `max(0, 2 - 1/k - 1)` is `0` at `k = 3/4, 1` and
`1/3` at `k = 3/2`). -/
theorem b2_collapse_exponent_vanishes_iff {k : ℝ} (hk : 0 < k) :
    (max (0 : ℝ) (2 - 1 / k - 1) = 0 ↔ k ≤ 1)
    ∧ (k = 1 → max (0 : ℝ) (2 - 1 / k - 1) = 0)
    ∧ (k = 3 / 2 → max (0 : ℝ) (2 - 1 / k - 1) = 1 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hle : 2 - 1 / k - 1 ≤ 0 := by
        have h1 := le_max_right (0 : ℝ) (2 - 1 / k - 1)
        linarith
      have hdiv : 1 ≤ 1 / k := by linarith
      have := (le_div_iff₀ hk).mp hdiv
      linarith
    · intro hk1
      have hdiv : 1 ≤ 1 / k := (le_div_iff₀ hk).mpr (by linarith)
      exact max_eq_left (by linarith)
  · intro hk1; rw [hk1]; norm_num
  · intro hk32; rw [hk32]; norm_num

/-- Concrete witness for `SpreadAdvAAndB2Collapse`: `c_*² = 8` and universal `B₂`
kernel bound at `b = 64, u = 10`. -/
example : cStarSpread ^ 2 = 8
    ∧ Real.log (((1 + (64 : ℝ)) ^ 2 + (10 : ℝ) ^ 2) / (1 + (10 : ℝ) ^ 2)) ≤
        ((64 : ℝ) ^ 2 + 2 * 64) * Real.log (1 + 1 / (10 : ℝ) ^ 2) :=
  ⟨spread_advA_c_star_exact_stationarity.2.1,
    b2_universal_shift_kernel_bound (by norm_num) (by norm_num)⟩

end MultiscaleBulk.OptHarper
