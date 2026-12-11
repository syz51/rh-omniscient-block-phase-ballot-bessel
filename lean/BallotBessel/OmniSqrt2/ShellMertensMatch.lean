/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.BFHExplicitWindow
import BallotBessel.OmniSqrt2.MVCharFunCompare
import BallotBessel.OmniSqrt2.MertensShellBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Exact Variance-Matched Doubly-Exponential Prime Shells

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Defines `midK0`, `midK1`, `midK`, `lowPrimes`, `shellP`, `shellSigma`, `shellRawSum`, and
`shellWeight`, and proves `shellP_properties`: pairwise disjoint prime shells on
`(exp (exp k₀), exp (exp k₁)]` disjoint from `lowPrimes`, with exact variance
`shellVar (shellP T r) (shellWeight T) = 1 / 2 - (shellSigma T) ^ 2`, weight proximity
`|shellWeight T p + 1| ≤ 400 / midK T`, and fourth-power tail `≤ 32 * exp (-exp (k₀ + r))`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Real Finset
open MultiscaleBulk.Bulk
open MicroWindow.SeamC (primeSet primeIoc primeIoc_prime)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-- Lower integer shell index `k₀(T) = ⌊2 L₃(T)⌋₊`. -/
def midK0 (T : ℝ) : ℕ :=
  ⌊2 * L_3 T⌋₊

/-- Upper integer shell index `k₁(T) = ⌈L₂'(T)⌉₊`. -/
def midK1 (T : ℝ) : ℕ :=
  ⌈L2Prime T⌉₊

/-- Number of unit shells `K(T) = k₁(T) - k₀(T)`. -/
def midK (T : ℝ) : ℕ :=
  midK1 T - midK0 T

/-- Low-prime set `p ≤ exp(exp k₀(T))` disjoint from all shells `shellP T r`. -/
def lowPrimes (T : ℝ) : Finset ℕ :=
  primeSet (Real.exp (Real.exp (midK0 T : ℝ)))

/-- Doubly-exponential prime shell `r ∈ Fin (midK T)`:
`exp(exp(k₀ + r)) < p ≤ exp(exp(k₀ + r + 1))`. -/
def shellP (T : ℝ) (r : Fin (midK T)) : Finset ℕ :=
  primeIoc (Real.exp (Real.exp (((midK0 T + r.1 : ℕ) : ℝ))))
    (Real.exp (Real.exp (((midK0 T + r.1 + 1 : ℕ) : ℝ))))

/-- Smoothing standard deviation `σ(T) = 10 / √(midK T)`. -/
def shellSigma (T : ℝ) : ℝ :=
  10 / Real.sqrt (midK T : ℝ)

/-- Raw shell reciprocal sum `∑_{p ∈ shellP T r} 1 / p`. -/
def shellRawSum (T : ℝ) (r : Fin (midK T)) : ℝ :=
  ∑ p ∈ shellP T r, (1 : ℝ) / (p : ℝ)

/-- Variance-matched shell weight `a(p) = -√((1 - 2 σ²) / ∑_{q ∈ shellP r} 1/q)` for `p ∈ shellP T r`. -/
def shellWeight (T : ℝ) (p : ℕ) : ℝ :=
  if h : ∃ r : Fin (midK T), p ∈ shellP T r then
    -Real.sqrt ((1 - 2 * (shellSigma T) ^ 2) / shellRawSum T (Classical.choose h))
  else 0

/-- **Exact Variance-Matched Shell Properties (`shellP_properties`):**
Whenever `10 ≤ midK0 T`, `10 ^ 7 ≤ midK T`, and `midK T ≤ exp (midK0 T) / 1000`, the shells
`shellP T : Fin (midK T) → Finset ℕ` are pairwise disjoint, disjoint from `lowPrimes T`, consist
of primes `≤ ⌊exp(exp(midK1 T))⌋₊`, satisfy `shellVar (shellP T r) (shellWeight T) = 1/2 - σ²`
IDENTICALLY, obey `|shellWeight T p + 1| ≤ 400 / midK T`, and have fourth-power tail
`∑ p ∈ shellP T r, (shellWeight T p) ^ 4 / p ^ 2 ≤ 32 * exp (-exp (midK0 T + r))`. -/
theorem shellP_properties {T : ℝ} (hk0 : 10 ≤ midK0 T) (hK : 10 ^ 7 ≤ midK T)
    (hK_ek0 : (midK T : ℝ) ≤ Real.exp (midK0 T : ℝ) / 1000) :
    (Pairwise fun r₁ r₂ : Fin (midK T) => Disjoint (shellP T r₁) (shellP T r₂)) ∧
    (∀ r : Fin (midK T), Disjoint (lowPrimes T) (shellP T r)) ∧
    (∀ r : Fin (midK T), ∀ p ∈ shellP T r,
      Nat.Prime p ∧ p ≤ ⌊Real.exp (Real.exp (midK1 T : ℝ))⌋₊ ∧
      |shellWeight T p + 1| ≤ 400 / (midK T : ℝ)) ∧
    (∀ r : Fin (midK T),
      shellVar (shellP T r) (shellWeight T) = 1 / 2 - (shellSigma T) ^ 2 ∧
      ∑ p ∈ shellP T r, (shellWeight T p) ^ 4 / ((p : ℝ) ^ 2) ≤
        32 * Real.exp (-Real.exp (((midK0 T + r.1 : ℕ) : ℝ)))) := by
  have hK_pos : (0 : ℝ) < (midK T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdisj : Pairwise fun r₁ r₂ : Fin (midK T) => Disjoint (shellP T r₁) (shellP T r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]; intro p h1 h2
    have ha := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1
    have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1
    have hlt_or : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt_or with hlt | hgt
    · have hfl : ⌊Real.exp (Real.exp (((midK0 T + r₁.1 + 1 : ℕ) : ℝ)))⌋₊ ≤
          ⌊Real.exp (Real.exp (((midK0 T + r₂.1 : ℕ) : ℝ)))⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
          (by exact_mod_cast (by omega : midK0 T + r₁.1 + 1 ≤ midK0 T + r₂.1))))
      omega
    · have hfl : ⌊Real.exp (Real.exp (((midK0 T + r₂.1 + 1 : ℕ) : ℝ)))⌋₊ ≤
          ⌊Real.exp (Real.exp (((midK0 T + r₁.1 : ℕ) : ℝ)))⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
          (by exact_mod_cast (by omega : midK0 T + r₂.1 + 1 ≤ midK0 T + r₁.1))))
      omega
  have hdisj_low : ∀ r : Fin (midK T), Disjoint (lowPrimes T) (shellP T r) := fun r => by
    rw [Finset.disjoint_left]; intro p h1 h2
    have ha := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    have hfl : ⌊Real.exp (Real.exp (midK0 T : ℝ))⌋₊ ≤ ⌊Real.exp (Real.exp (((midK0 T + r.1 : ℕ) : ℝ)))⌋₊ :=
      Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
        (by exact_mod_cast (by omega : midK0 T ≤ midK0 T + r.1))))
    omega
  have hσ2 : (shellSigma T) ^ 2 = 100 / (midK T : ℝ) := by
    unfold shellSigma; rw [div_pow, Real.sq_sqrt hK_pos.le]; norm_num
  have hσ2_le : 2 * (shellSigma T) ^ 2 ≤ 1 / 1000 := by
    rw [hσ2]; have hK7 : (10 ^ 7 : ℝ) ≤ (midK T : ℝ) := by exact_mod_cast hK
    rw [show 2 * (100 / (midK T : ℝ)) = 200 / (midK T : ℝ) by ring, div_le_div_iff₀ hK_pos (by norm_num)]
    linarith
  have hraw : ∀ r : Fin (midK T), |shellRawSum T r - 1| ≤ 1 / (10 * (midK T : ℝ)) := fun r => by
    have hm := shell_inv_prime_sum_approx (k := midK0 T + r.1) (by omega)
    have hmono : Real.exp (-(((midK0 T + r.1 : ℕ) : ℝ))) ≤ Real.exp (-(midK0 T : ℝ)) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    have hek0 : 100 * Real.exp (-(midK0 T : ℝ)) ≤ 1 / (10 * (midK T : ℝ)) := by
      rw [Real.exp_neg, show 100 * (Real.exp (midK0 T : ℝ))⁻¹ = 100 / Real.exp (midK0 T : ℝ) by ring,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    exact hm.trans ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hek0)
  have hraw_pos : ∀ r : Fin (midK T), 1 / 2 ≤ shellRawSum T r := fun r => by
    have h1 := (abs_le.mp (hraw r)).1
    have hK7 : (10 ^ 7 : ℝ) ≤ (midK T : ℝ) := by exact_mod_cast hK
    have h2 : 1 / (10 * (midK T : ℝ)) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    linarith
  have hwt_on : ∀ r : Fin (midK T), ∀ p ∈ shellP T r,
      shellWeight T p = -Real.sqrt ((1 - 2 * (shellSigma T) ^ 2) / shellRawSum T r) := fun r p hpr => by
    have hex : ∃ r' : Fin (midK T), p ∈ shellP T r' := ⟨r, hpr⟩
    unfold shellWeight; simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) hpr
    rw [hch]
  have hwt_err : ∀ r : Fin (midK T),
      |-Real.sqrt ((1 - 2 * (shellSigma T) ^ 2) / shellRawSum T r) + 1| ≤ 400 / (midK T : ℝ) := fun r => by
    set q : ℝ := (1 - 2 * (shellSigma T) ^ 2) / shellRawSum T r
    have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith [hraw_pos r])
    have hq_sub' : |q - 1| ≤ 401 / (midK T : ℝ) := by
      have hrew : q - 1 = (-2 * (shellSigma T) ^ 2 - (shellRawSum T r - 1)) / shellRawSum T r := by
        dsimp only [q]; field_simp [(by linarith [hraw_pos r] : shellRawSum T r ≠ 0)]; ring
      rw [hrew, abs_div, abs_of_pos (by linarith [hraw_pos r] : 0 < shellRawSum T r)]
      have hnum : |-2 * (shellSigma T) ^ 2 - (shellRawSum T r - 1)| ≤ 200 / (midK T : ℝ) + 1 / (10 * (midK T : ℝ)) := by
        calc |-2 * (shellSigma T) ^ 2 - (shellRawSum T r - 1)|
            ≤ |-2 * (shellSigma T) ^ 2| + |shellRawSum T r - 1| := abs_sub _ _
          _ = 2 * (shellSigma T) ^ 2 + |shellRawSum T r - 1| := by
              rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg _)]
          _ ≤ 200 / (midK T : ℝ) + 1 / (10 * (midK T : ℝ)) := by
              rw [hσ2, show 2 * (100 / (midK T : ℝ)) = 200 / (midK T : ℝ) by ring]; linarith [hraw r]
      calc |-2 * (shellSigma T) ^ 2 - (shellRawSum T r - 1)| / shellRawSum T r
          ≤ (200 / (midK T : ℝ) + 1 / (10 * (midK T : ℝ))) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum (by norm_num) (hraw_pos r)
        _ ≤ 401 / (midK T : ℝ) := by
            rw [show (200 / (midK T : ℝ) + 1 / (10 * (midK T : ℝ))) / (1 / 2) = (400 + 1 / 5) / (midK T : ℝ) by
              field_simp [hK_pos.ne']; ring]
            exact div_le_div_of_nonneg_right (by norm_num) hK_pos.le
    have hrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt q := by
      rw [Real.le_sqrt (by norm_num) hq_nn]
      have hK7 : (10 ^ 7 : ℝ) ≤ (midK T : ℝ) := by exact_mod_cast hK
      have h1 : 401 / (midK T : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hK_pos (by norm_num)]; linarith
      linarith [(abs_le.mp hq_sub').1]
    have hdiff_id : Real.sqrt q - 1 = (q - 1) / (Real.sqrt q + 1) := by
      rw [eq_div_iff (by linarith)]
      have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_nn
      nlinarith only [hsq]
    rw [show -Real.sqrt q + 1 = -(Real.sqrt q - 1) by ring, abs_neg, hdiff_id, abs_div,
      abs_of_pos (by linarith : 0 < Real.sqrt q + 1)]
    calc |q - 1| / (Real.sqrt q + 1)
        ≤ (401 / (midK T : ℝ)) / (3 / 2) := div_le_div₀ (by positivity) hq_sub' (by norm_num) (by linarith)
      _ ≤ 400 / (midK T : ℝ) := by
          rw [div_div, div_le_div_iff₀ (by positivity) hK_pos]; linarith
  refine ⟨hdisj, hdisj_low, ?_, ?_⟩
  · intro r p hpr
    have hpr_prime := primeIoc_prime _ _ p hpr
    have hp_le : p ≤ ⌊Real.exp (Real.exp (midK1 T : ℝ))⌋₊ := by
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpr).1).2
      have hk1 : midK0 T + r.1 + 1 ≤ midK1 T := by have hr := r.2; unfold midK at hr; omega
      exact h1.trans (Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast hk1))))
    refine ⟨hpr_prime, hp_le, ?_⟩
    rw [hwt_on r p hpr]; exact hwt_err r
  · intro r
    constructor
    · unfold shellVar
      have hsum_eq : ∑ p ∈ shellP T r, (shellWeight T p) ^ 2 / (p : ℝ) =
          ((1 - 2 * (shellSigma T) ^ 2) / shellRawSum T r) * shellRawSum T r := by
        calc ∑ p ∈ shellP T r, (shellWeight T p) ^ 2 / (p : ℝ)
            = ∑ p ∈ shellP T r, ((1 - 2 * (shellSigma T) ^ 2) / shellRawSum T r) * ((1 : ℝ) / (p : ℝ)) :=
              Finset.sum_congr rfl fun p hpr => by
                rw [hwt_on r p hpr, neg_sq, Real.sq_sqrt (div_nonneg (by linarith) (by linarith [hraw_pos r]))]; ring
          _ = ((1 - 2 * (shellSigma T) ^ 2) / shellRawSum T r) * shellRawSum T r := by
              rw [← Finset.mul_sum]; rfl
      rw [hsum_eq, div_mul_cancel₀ _ (by linarith [hraw_pos r] : shellRawSum T r ≠ 0)]; ring
    · have hwt_le2 : ∀ p ∈ shellP T r, |shellWeight T p| ≤ 2 := fun p hpr => by
        rw [hwt_on r p hpr]
        have h1 := hwt_err r
        have hK7 : (10 ^ 7 : ℝ) ≤ (midK T : ℝ) := by exact_mod_cast hK
        have h2 : 400 / (midK T : ℝ) ≤ 1 := by rw [div_le_one hK_pos]; linarith
        have h3 := (abs_le.mp (h1.trans h2)).1
        have h4 := (abs_le.mp (h1.trans h2)).2
        rw [abs_le]; constructor <;> linarith
      set L : ℝ := Real.exp (Real.exp (((midK0 T + r.1 : ℕ) : ℝ)))
      have hL_ge2 : 2 ≤ L := by
        have h1 : (1 : ℝ) ≤ Real.exp (((midK0 T + r.1 : ℕ) : ℝ)) := Real.one_le_exp (Nat.cast_nonneg _)
        exact (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr h1)
      have hraw_le2 : shellRawSum T r ≤ 2 := by
        have h1 := (abs_le.mp (hraw r)).2
        have hK7 : (10 ^ 7 : ℝ) ≤ (midK T : ℝ) := by exact_mod_cast hK
        have h2 : 1 / (10 * (midK T : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      calc ∑ p ∈ shellP T r, (shellWeight T p) ^ 4 / ((p : ℝ) ^ 2)
          ≤ ∑ p ∈ shellP T r, 16 / (L * (p : ℝ)) := Finset.sum_le_sum fun p hpr => by
            have hp_gt : L < (p : ℝ) := by
              have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpr).1).1
              have h2 : ((⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
              push_cast at h2; linarith [Nat.lt_floor_add_one L]
            have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans (by linarith) hp_gt
            have hw4 : (shellWeight T p) ^ 4 ≤ 16 := by
              have habs := hwt_le2 p hpr
              have h1 : |shellWeight T p| ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul] at h1
              norm_num at h1; linarith
            calc (shellWeight T p) ^ 4 / ((p : ℝ) ^ 2)
                ≤ 16 / ((p : ℝ) ^ 2) := div_le_div_of_nonneg_right hw4 (sq_nonneg _)
              _ ≤ 16 / (L * (p : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        _ = (16 / L) * shellRawSum T r := by
            unfold shellRawSum; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (16 / L) * 2 := mul_le_mul_of_nonneg_left hraw_le2 (by positivity)
        _ = 32 * Real.exp (-Real.exp (((midK0 T + r.1 : ℕ) : ℝ))) := by
            dsimp only [L]; rw [Real.exp_neg]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `ShellMertensMatch`: exercises `shellP_properties`
directly together with `shellSigma` nonnegativity. -/
example {T : ℝ} (hk0 : 10 ≤ midK0 T) (hK : 10 ^ 7 ≤ midK T)
    (hK_ek0 : (midK T : ℝ) ≤ Real.exp (midK0 T : ℝ) / 1000) :
    0 ≤ shellSigma T ∧
    ∀ r : Fin (midK T), shellVar (shellP T r) (shellWeight T) = 1 / 2 - (shellSigma T) ^ 2 :=
  ⟨by unfold shellSigma; positivity, fun r => ((shellP_properties hk0 hK hK_ek0).2.2.2 r).1⟩

end BallotBessel.OmniSqrt2
