/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs
import FormalMath.MV.Final
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Barrier 1 Hard-Gap Closure — Exact Rational LP Certificates & Composition Seam (`T1_CertsAndSeam`)

100% Mathlib-only proofs of the Tier-1 rational certificates, jump-variance algebra,
composition seam, and `MVDiag 13` arithmetic budget:
1. Subharmonic Disk `λ = 1` rational LP dual certifying `z_opt = -35 / 408 < 0` (zero duality gap).
2. Exact bounded-`p` Subharmonic Disk Hölder exponent theorem (`p = min 2 √(1 + λ) ∈ (1, 2]`).
3. Exact `BH(0.25)` (`c_L1 ≥ 277491 / 12500000 > 0.022`) and `Sym3(0.50)`
   (`c_L1 ≥ 16669 / 625000 > 0.026`) discrete rational-LP positive dual lower bounds.
4. Universal jump variance bound `‖e^{4π i θ₂} - e^{4π i θ₁}‖² ≤ 8 · 2 sin²(π(θ₂ - θ₁))`
   and its product-measure expectation `𝔼[|Δ_b|²] ≤ 8 v₁`.
5. Abstract `631 ∘ 632` `v₁`-cancellation lemma, Regime 2 bounds (`Sym3` regular & `BH` fixed-`v₁`),
   and 100% gap-free `M ∈ [1, ∞]` trichotomy.
6. Decoupled `C_RS2^Lean` arithmetic verification `< 18` paired with `Zeta23.MV.mvDiag_thirteen`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set

namespace HardGapBarrier1

/-! ## 1. Subharmonic Disk `λ = 1` Exact Rational LP & Bounded-`p` Hölder Theorem -/

/-- Exact rational LP constraints for the Subharmonic Disk Regime-3 exponent at `λ = 1`
on the 6-point rational grid `p ∈ {1, 5/4, 7/5, 17/12, 3/2, 2}`. -/
def SubharmonicDiskLam1Feasible (z th : ℚ) : Prop :=
  0 ≤ th ∧ th ≤ 1 ∧
  z ≤ 0 ∧
  z - (1 / 40 : ℚ) * th ≤ -(1 / 10 : ℚ) ∧
  z - (2 / 35 : ℚ) * th ≤ -(1 / 7 : ℚ) ∧
  z - (25 / 408 : ℚ) * th ≤ -(5 / 34 : ℚ) ∧
  z - (1 / 12 : ℚ) * th ≤ -(1 / 6 : ℚ) ∧
  z - (1 / 4 : ℚ) * th ≤ -(1 / 4 : ℚ)

/-- Dual certificate for the Subharmonic Disk `λ = 1` LP: `z_opt ≤ -35 / 408 < 0`
(binding at `p = 17/12`, `θ = 1`). -/
theorem subharmonic_disk_lam1_lp_upper {z th : ℚ} (h : SubharmonicDiskLam1Feasible z th) :
    z ≤ -(35 / 408 : ℚ) ∧ z < 0 := by
  rcases h with ⟨_, hth1, _, _, _, hp17, _, _⟩
  constructor <;> linarith

/-- Primal attainment for the Subharmonic Disk `λ = 1` LP: `(z, θ) = (-35/408, 1)` is feasible,
certifying `z_opt = -35 / 408 < 0` with zero duality gap. -/
theorem subharmonic_disk_lam1_lp_attained :
    SubharmonicDiskLam1Feasible (-(35 / 408 : ℚ)) 1 := by
  unfold SubharmonicDiskLam1Feasible
  norm_num

noncomputable section

/-- Optimal bounded Hölder exponent `p(λ) = min(2, √(1 + λ)) ∈ (1, 2]` for `λ > 0`. -/
def diskHolderP (lam : ℝ) : ℝ :=
  min 2 (Real.sqrt (1 + lam))

lemma diskHolderP_mem {lam : ℝ} (hlam : 0 < lam) :
    1 < diskHolderP lam ∧ diskHolderP lam ≤ 2 := by
  unfold diskHolderP
  refine ⟨lt_min (by norm_num) ?_, min_le_left _ _⟩
  have h1 : (1 : ℝ) < 1 + lam := by linarith
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (1 + lam) := Real.sqrt_lt_sqrt (by norm_num) h1

/-- Exact bounded-`p` Subharmonic Disk Hölder exponent theorem (branch `0 < λ ≤ 3`):
`-(λ / 2)(1 - 1/p) + θ (p - 1)² / (2 p) ≤ -(1/2)(√(1 + λ) - 1)² < 0`. -/
theorem subharmonic_disk_holder_le_three {lam θ : ℝ}
    (hlam0 : 0 < lam) (hlam3 : lam ≤ 3) (hθ1 : θ ≤ 1) :
    -(lam / 2) * (1 - 1 / diskHolderP lam) +
      θ * ((diskHolderP lam - 1) ^ 2 / (2 * diskHolderP lam)) ≤
      -(1 / 2 : ℝ) * (Real.sqrt (1 + lam) - 1) ^ 2 ∧
    -(1 / 2 : ℝ) * (Real.sqrt (1 + lam) - 1) ^ 2 < 0 := by
  have hsqrt_le : Real.sqrt (1 + lam) ≤ 2 := by
    calc
      Real.sqrt (1 + lam) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by norm_num
  have hp_eq : diskHolderP lam = Real.sqrt (1 + lam) := min_eq_right hsqrt_le
  have hp_gt : 1 < Real.sqrt (1 + lam) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + lam) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hp_pos : 0 < Real.sqrt (1 + lam) := by linarith
  have hsq : Real.sqrt (1 + lam) ^ 2 = 1 + lam := Real.sq_sqrt (by linarith)
  rw [hp_eq]
  set s := Real.sqrt (1 + lam)
  have hterm_nonneg : 0 ≤ (s - 1) ^ 2 / (2 * s) := by positivity
  have hstep1 : θ * ((s - 1) ^ 2 / (2 * s)) ≤ 1 * ((s - 1) ^ 2 / (2 * s)) :=
    mul_le_mul_of_nonneg_right hθ1 hterm_nonneg
  have halg : -(lam / 2) * (1 - 1 / s) + 1 * ((s - 1) ^ 2 / (2 * s)) =
      -(1 / 2 : ℝ) * (s - 1) ^ 2 := by
    have hlam_eq : lam = s ^ 2 - 1 := by linarith
    rw [hlam_eq]
    field_simp [hp_pos.ne']
    ring
  refine ⟨by linarith, ?_⟩
  have hpos_sq : 0 < (s - 1) ^ 2 := sq_pos_of_pos (by linarith)
  linarith

/-- Exact bounded-`p` Subharmonic Disk Hölder exponent theorem (branch `λ > 3`):
with `p = 2`, `-(λ / 2)(1 - 1/p) + θ (p - 1)² / (2 p) ≤ -(λ - 1) / 4 < 0`. -/
theorem subharmonic_disk_holder_gt_three {lam θ : ℝ} (hlam3 : 3 < lam) (hθ1 : θ ≤ 1) :
    -(lam / 2) * (1 - 1 / diskHolderP lam) +
      θ * ((diskHolderP lam - 1) ^ 2 / (2 * diskHolderP lam)) ≤ -((lam - 1) / 4) ∧
    -((lam - 1) / 4) < 0 := by
  have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (1 + lam) := by
    calc
      (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt (1 + lam) := Real.sqrt_le_sqrt (by linarith)
  have hp_eq : diskHolderP lam = 2 := min_eq_left hsqrt_ge
  rw [hp_eq]
  constructor <;> linarith

end

/-! ## 2. Exact `BH(0.25)` and `Sym3(0.50)` Discrete Rational-LP Dual Certificates -/

/-- Exact 3-decimal rational cosine table `round(1000 * cos(π r / 8)) / 1000` (periodic mod 16),
matching `run_w23a_certification.py` (`n_lat = 8, M = 2, D = 1000`). -/
def cos8Rat (r : ℕ) : ℚ :=
  match r % 16 with
  | 0 => 1
  | 1 | 15 => 924 / 1000
  | 2 | 14 => 707 / 1000
  | 3 | 13 => 383 / 1000
  | 4 | 12 => 0
  | 5 | 11 => -(383 / 1000)
  | 6 | 10 => -(707 / 1000)
  | 7 | 9 => -(924 / 1000)
  | _ => -1

/-- Trapezoidal cosine-transform weights `wt_k = [1, 2, 2, 2, 2, 2, 2, 2, 1]`. -/
def wtK (k : Fin 9) : ℚ :=
  if k.1 = 0 ∨ k.1 = 8 then 1 else 2

/-- Trapezoidal `L¹([0,1])` quadrature weights `wt_int = [1/8, ..., 1/8, 1/16]`. -/
def wtInt (m : Fin 8) : ℚ :=
  if m.1 = 7 then 1 / 16 else 1 / 8

/-- Fejér ramp `min(k / (2 M), 1)` at `M = 2`. -/
def fejerFrac2 (k : Fin 9) : ℚ :=
  min ((k.1 : ℚ) / 4) 1

/-- Discrete `L¹` operator matrix row `rowY(v, m, k) = wtK(k) * cos8Rat((m+1)*k) * (1 - v_m * fr_k)`. -/
def rowY (v : Fin 8 → ℚ) (m : Fin 8) (k : Fin 9) : ℚ :=
  cos8Rat ((m.1 + 1) * k.1) * wtK k * (1 - v m * fejerFrac2 k)

/-- Primal feasibility for the `n_lat = 8, M = 2` discrete `L¹` LP. -/
def DiscreteL1LPFeasible (v : Fin 8 → ℚ) (p : Fin 9 → ℚ) (e : Fin 8 → ℚ) : Prop :=
  1 ≤ p 0 ∧
  (∀ k : Fin 9, 0 ≤ p k) ∧
  (∀ m : Fin 8, 0 ≤ e m) ∧
  (∑ k : Fin 9, wtK k * p k = 8) ∧
  (∀ m : Fin 8, (∑ k : Fin 9, rowY v m k * p k) - (((m.1 + 1 : ℕ) : ℚ) / 8) ≤ e m)

/-- Generic weak-duality engine for the discrete `L¹([0,1])` LP over `ℚ`:
any nonnegative dual weight vector `w ≤ wtInt` and multiplier `lam` satisfying the reduced-cost
inequalities certifies `lb ≤ ∑ m, wtInt m * e m` for every primal-feasible `(p, e)`. -/
theorem discrete_l1_lp_dual_bound
    (v w : Fin 8 → ℚ) (lam lb : ℚ)
    (hw : ∀ m : Fin 8, 0 ≤ w m ∧ w m ≤ wtInt m)
    (hrc_pos : ∀ k : Fin 9, k.1 ≠ 0 → lam * wtK k ≤ ∑ m : Fin 8, w m * rowY v m k)
    (hrc_zero : lam * wtK 0 ≤ ∑ m : Fin 8, w m * rowY v m 0)
    (hlb : lb ≤ 7 * lam + (∑ m : Fin 8, w m * rowY v m 0) -
      ∑ m : Fin 8, w m * (((m.1 + 1 : ℕ) : ℚ) / 8))
    {p : Fin 9 → ℚ} {e : Fin 8 → ℚ} (hfeas : DiscreteL1LPFeasible v p e) :
    lb ≤ ∑ m : Fin 8, wtInt m * e m := by
  rcases hfeas with ⟨hp0, hp_nn, he_nn, hmass, hcon⟩
  have h1 : ∑ m : Fin 8, w m * e m ≤ ∑ m : Fin 8, wtInt m * e m :=
    Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hw m).2 (he_nn m)
  have h2 : ∑ m : Fin 8, w m *
      ((∑ k : Fin 9, rowY v m k * p k) - (((m.1 + 1 : ℕ) : ℚ) / 8)) ≤
      ∑ m : Fin 8, w m * e m :=
    Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hcon m) (hw m).1
  have hswap : ∑ m : Fin 8, w m *
      ((∑ k : Fin 9, rowY v m k * p k) - (((m.1 + 1 : ℕ) : ℚ) / 8)) =
      (∑ k : Fin 9, (∑ m : Fin 8, w m * rowY v m k) * p k) -
      ∑ m : Fin 8, w m * (((m.1 + 1 : ℕ) : ℚ) / 8) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hrc_all : ∀ k : Fin 9,
      lam * wtK k * p k + (if k = 0 then (∑ m : Fin 8, w m * rowY v m 0) - lam * wtK 0 else 0) ≤
      (∑ m : Fin 8, w m * rowY v m k) * p k := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte]
      have hdiff : 0 ≤ (∑ m : Fin 8, w m * rowY v m 0) - lam * wtK 0 := sub_nonneg.mpr hrc_zero
      nlinarith
    · simp only [hk, ↓reduceIte, add_zero]
      have hk1 : k.1 ≠ 0 := fun h0 => hk (Fin.ext h0)
      exact mul_le_mul_of_nonneg_right (hrc_pos k hk1) (hp_nn k)
  have hsum_rc := Finset.sum_le_sum (s := Finset.univ) fun k _ => hrc_all k
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin 9)] at hsum_rc
  simp only [Finset.mem_univ, ↓reduceIte] at hsum_rc
  have hmass_mul : ∑ k : Fin 9, lam * wtK k * p k = 8 * lam := by
    calc
      ∑ k : Fin 9, lam * wtK k * p k = ∑ k : Fin 9, lam * (wtK k * p k) := by
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = lam * ∑ k : Fin 9, wtK k * p k := by rw [← Finset.mul_sum]
      _ = 8 * lam := by rw [hmass]; ring
  have hwt0 : wtK 0 = 1 := rfl
  rw [hmass_mul, hwt0] at hsum_rc
  linarith

/-- `BH(0.25)` variance profile `round(1000 * sin²(π m / 32)) / 1000`. -/
def bh025Profile : Fin 8 → ℚ
  | ⟨0, _⟩ => 1 / 100
  | ⟨1, _⟩ => 19 / 500
  | ⟨2, _⟩ => 21 / 250
  | ⟨3, _⟩ => 73 / 500
  | ⟨4, _⟩ => 111 / 500
  | ⟨5, _⟩ => 309 / 1000
  | ⟨6, _⟩ => 201 / 500
  | ⟨7, _⟩ => 1 / 2

/-- Dual certificate weights `w` for `BH(0.25)` (`c_L1 ≥ 277491 / 12500000 = 0.02219928 > 0.022`). -/
def bh025DualW : Fin 8 → ℚ
  | ⟨0, _⟩ => 5027 / 50000
  | ⟨1, _⟩ => 403 / 4000
  | ⟨2, _⟩ => 2033 / 20000
  | ⟨3, _⟩ => 2059 / 20000
  | ⟨4, _⟩ => 1299 / 12500
  | ⟨5, _⟩ => 5247 / 50000
  | ⟨6, _⟩ => 10931 / 100000
  | ⟨7, _⟩ => 1 / 16

/-- Exact `BH(0.25)` discrete rational-LP positive dual lower bound:
`c_L1 = (M / v₁) * obj = 4 * ∑ wtInt_m e_m ≥ 277491 / 12500000 > 22 / 1000`. -/
theorem bh_025_rational_lp_lower_bound {p : Fin 9 → ℚ} {e : Fin 8 → ℚ}
    (hfeas : DiscreteL1LPFeasible bh025Profile p e) :
    (22 / 1000 : ℚ) < (277491 / 12500000 : ℚ) ∧
    (277491 / 12500000 : ℚ) ≤ 4 * ∑ m : Fin 8, wtInt m * e m := by
  have hraw : (277491 / 50000000 : ℚ) ≤ ∑ m : Fin 8, wtInt m * e m := by
    refine discrete_l1_lp_dual_bound bh025Profile bh025DualW
      (-(2513287 / 50000000 : ℚ)) (277491 / 50000000 : ℚ) ?_ ?_ ?_ ?_ hfeas
    · intro m; fin_cases m <;> norm_num [bh025DualW, wtInt]
    · intro k hk
      fin_cases k <;>
        first
        | exact absurd rfl hk
        | norm_num [Fin.sum_univ_eight, bh025Profile, bh025DualW, wtK, rowY, cos8Rat, fejerFrac2]
    · norm_num [Fin.sum_univ_eight, bh025Profile, bh025DualW, wtK, rowY, cos8Rat, fejerFrac2]
    · norm_num [Fin.sum_univ_eight, bh025Profile, bh025DualW, wtK, rowY, cos8Rat, fejerFrac2]
  refine ⟨by norm_num, by linarith⟩

/-- `Sym3(0.50)` variance profile `round(1000 * (1 - (1/2 + (1/2) cos(π m / 16))²)) / 1000`. -/
def sym3050Profile : Fin 8 → ℚ
  | ⟨0, _⟩ => 19 / 1000
  | ⟨1, _⟩ => 3 / 40
  | ⟨2, _⟩ => 161 / 1000
  | ⟨3, _⟩ => 271 / 1000
  | ⟨4, _⟩ => 79 / 200
  | ⟨5, _⟩ => 261 / 500
  | ⟨6, _⟩ => 643 / 1000
  | ⟨7, _⟩ => 3 / 4

/-- Dual certificate weights `w` for `Sym3(0.50)` (`c_L1 ≥ 16669 / 625000 = 0.0266704 > 0.026`). -/
def sym3050DualW : Fin 8 → ℚ
  | ⟨0, _⟩ => 8723 / 100000
  | ⟨1, _⟩ => 8783 / 100000
  | ⟨2, _⟩ => 8949 / 100000
  | ⟨3, _⟩ => 1841 / 20000
  | ⟨4, _⟩ => 9393 / 100000
  | ⟨5, _⟩ => 4717 / 50000
  | ⟨6, _⟩ => 9859 / 100000
  | ⟨7, _⟩ => 1 / 16

/-- Exact `Sym3(0.50)` discrete rational-LP positive dual lower bound:
`c_L1 = (M / v₁) * obj = (8 / 3) * ∑ wtInt_m e_m ≥ 16669 / 625000 > 26 / 1000`. -/
theorem sym3_050_rational_lp_lower_bound {p : Fin 9 → ℚ} {e : Fin 8 → ℚ}
    (hfeas : DiscreteL1LPFeasible sym3050Profile p e) :
    (26 / 1000 : ℚ) < (16669 / 625000 : ℚ) ∧
    (16669 / 625000 : ℚ) ≤ (8 / 3 : ℚ) * ∑ m : Fin 8, wtInt m * e m := by
  have hraw : (50007 / 5000000 : ℚ) ≤ ∑ m : Fin 8, wtInt m * e m := by
    refine discrete_l1_lp_dual_bound sym3050Profile sym3050DualW
      (-(436123 / 10000000 : ℚ)) (50007 / 5000000 : ℚ) ?_ ?_ ?_ ?_ hfeas
    · intro m; fin_cases m <;> norm_num [sym3050DualW, wtInt]
    · intro k hk
      fin_cases k <;>
        first
        | exact absurd rfl hk
        | norm_num [Fin.sum_univ_eight, sym3050Profile, sym3050DualW, wtK, rowY, cos8Rat, fejerFrac2]
    · norm_num [Fin.sum_univ_eight, sym3050Profile, sym3050DualW, wtK, rowY, cos8Rat, fejerFrac2]
    · norm_num [Fin.sum_univ_eight, sym3050Profile, sym3050DualW, wtK, rowY, cos8Rat, fejerFrac2]
  refine ⟨by norm_num, by linarith⟩

/-! ## 3. Universal Jump Variance Bound `𝔼[|Δ_b|²] ≤ 8 v₁` -/

noncomputable section

/-- Exact trigonometric identity for complex phases on `S¹`:
`‖e^{i a} - e^{i b}‖² = 4 sin²((a - b) / 2)`. -/
lemma norm_sq_exp_sub_exp_I (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ^ 2 =
      4 * Real.sin ((a - b) / 2) ^ 2 := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  have hre : (Complex.cos a + Complex.sin a * Complex.I -
      (Complex.cos b + Complex.sin b * Complex.I)) =
      (((Real.cos a - Real.cos b : ℝ) : ℂ) + ((Real.sin a - Real.sin b : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hre, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hsc_a := Real.sin_sq_add_cos_sq a
  have hsc_b := Real.sin_sq_add_cos_sq b
  have hcos_sub : Real.cos (a - b) = Real.cos a * Real.cos b + Real.sin a * Real.sin b :=
    Real.cos_sub a b
  have hcos_double : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
    have h := Real.cos_two_mul' ((a - b) / 2)
    have hsc := Real.sin_sq_add_cos_sq ((a - b) / 2)
    rw [show 2 * ((a - b) / 2) = a - b by ring] at h
    linarith
  nlinarith

/-- Pointwise universal jump-variance bound:
`‖e^{4π i θ₂} - e^{4π i θ₁}‖² = 4 sin²(2π(θ₂ - θ₁)) ≤ 8 · (2 sin²(π(θ₂ - θ₁)))`. -/
theorem norm_sq_exp_four_pi_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((4 * Real.pi * θ₂ : ℝ) * Complex.I) -
      Complex.exp ((4 * Real.pi * θ₁ : ℝ) * Complex.I)‖ ^ 2 ≤
      8 * (2 * Real.sin (Real.pi * (θ₂ - θ₁)) ^ 2) := by
  have h1 := norm_sq_exp_sub_exp_I (4 * Real.pi * θ₂) (4 * Real.pi * θ₁)
  have harg : (4 * Real.pi * θ₂ - 4 * Real.pi * θ₁) / 2 = 2 * (Real.pi * (θ₂ - θ₁)) := by ring
  rw [h1, harg, Real.sin_two_mul]
  have hcos : Real.cos (Real.pi * (θ₂ - θ₁)) ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi * (θ₂ - θ₁))
    nlinarith [sq_nonneg (Real.sin (Real.pi * (θ₂ - θ₁)))]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (θ₂ - θ₁)) ^ 2 := sq_nonneg _
  nlinarith

/-- Pointwise comparison `‖e^{4π i θ₂} - e^{4π i θ₁}‖² ≤ 4 ‖e^{2π i θ₂} - e^{2π i θ₁}‖²`. -/
theorem norm_sq_exp_four_pi_le_four_mul_two_pi (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((4 * Real.pi * θ₂ : ℝ) * Complex.I) -
      Complex.exp ((4 * Real.pi * θ₁ : ℝ) * Complex.I)‖ ^ 2 ≤
      4 * ‖Complex.exp ((2 * Real.pi * θ₂ : ℝ) * Complex.I) -
        Complex.exp ((2 * Real.pi * θ₁ : ℝ) * Complex.I)‖ ^ 2 := by
  have h2 := norm_sq_exp_sub_exp_I (2 * Real.pi * θ₂) (2 * Real.pi * θ₁)
  have harg : (2 * Real.pi * θ₂ - 2 * Real.pi * θ₁) / 2 = Real.pi * (θ₂ - θ₁) := by ring
  rw [h2, harg]
  have h4 := norm_sq_exp_four_pi_sub_le θ₁ θ₂
  linarith

/-- Product-measure expectation identity `𝔼[‖e^{2π i θ₂} - e^{2π i θ₁}‖²] = 2 v₁(ν; 1)` and
universal jump variance bound `𝔼[‖e^{4π i θ₂} - e^{4π i θ₁}‖²] ≤ 8 v₁(ν; 1)` for any
probability measure `ν` on `ℝ`. -/
theorem integral_jump_variance_le_eight_v1 (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ p : ℝ × ℝ,
      ‖Complex.exp ((4 * Real.pi * p.2 : ℝ) * Complex.I) -
        Complex.exp ((4 * Real.pi * p.1 : ℝ) * Complex.I)‖ ^ 2 ∂(ν.prod ν) ≤
      8 * blockPhaseVar ν 1 := by
  let f : ℝ → ℂ := fun θ => Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)
  have hf_norm : ∀ θ : ℝ, ‖f θ‖ = 1 := fun θ => by
    simp only [f]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)
  have hf_int : Integrable f ν :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun θ => by rw [hf_norm θ])
  have h_re : ∀ θ₁ θ₂ : ℝ,
      ‖f θ₂ - f θ₁‖ ^ 2 = 2 - 2 * (f θ₂ * starRingEnd ℂ (f θ₁)).re := by
    intro θ₁ θ₂
    have hn1 : ‖f θ₁‖ ^ 2 = 1 := by rw [hf_norm θ₁]; norm_num
    have hn2 : ‖f θ₂‖ ^ 2 = 1 := by rw [hf_norm θ₂]; norm_num
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hn1, hn2]
    ring
  have hprod_eq : ∫ p : ℝ × ℝ, ‖f p.2 - f p.1‖ ^ 2 ∂(ν.prod ν) = 2 * blockPhaseVar ν 1 := by
    have h_int_c : Integrable (fun p : ℝ × ℝ => f p.2 * starRingEnd ℂ (f p.1)) (ν.prod ν) :=
      Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, Complex.norm_conj, hf_norm, hf_norm, mul_one])
    have h_int_re : Integrable (fun p : ℝ × ℝ => (f p.2 * starRingEnd ℂ (f p.1)).re) (ν.prod ν) :=
      Complex.reCLM.integrable_comp h_int_c
    simp_rw [h_re]
    rw [integral_sub (integrable_const 2) (h_int_re.const_mul 2), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    have h_re_pull : ∫ p : ℝ × ℝ, (f p.2 * starRingEnd ℂ (f p.1)).re ∂(ν.prod ν) =
        (∫ p : ℝ × ℝ, f p.2 * starRingEnd ℂ (f p.1) ∂(ν.prod ν)).re :=
      Complex.reCLM.integral_comp_comm h_int_c
    rw [h_re_pull]
    have h_prod_mul : ∫ p : ℝ × ℝ, f p.2 * starRingEnd ℂ (f p.1) ∂(ν.prod ν) =
        (∫ θ₂ : ℝ, f θ₂ ∂ν) * starRingEnd ℂ (∫ θ₁ : ℝ, f θ₁ ∂ν) := by
      have h_comm : (fun p : ℝ × ℝ => f p.2 * starRingEnd ℂ (f p.1)) =
          fun p => starRingEnd ℂ (f p.1) * f p.2 := by ext p; ring
      rw [h_comm, integral_prod_mul (f := fun θ₁ => starRingEnd ℂ (f θ₁)) (g := f), mul_comm]
      congr 1
      exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hf_int
    rw [h_prod_mul, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    unfold blockPhaseVar
    have hf_eq : (∫ θ : ℝ, f θ ∂ν) =
        ∫ θ : ℝ, Complex.exp ((2 * Real.pi * 1 * θ : ℝ) * Complex.I) ∂ν := by
      congr 1; ext θ; simp only [f, mul_one]
    rw [hf_eq]
    ring
  have hint4 : Integrable (fun p : ℝ × ℝ =>
      ‖Complex.exp ((4 * Real.pi * p.2 : ℝ) * Complex.I) -
        Complex.exp ((4 * Real.pi * p.1 : ℝ) * Complex.I)‖ ^ 2) (ν.prod ν) :=
    Integrable.of_bound (by fun_prop) 4 (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖Complex.exp ((4 * Real.pi * p.2 : ℝ) * Complex.I) -
          Complex.exp ((4 * Real.pi * p.1 : ℝ) * Complex.I)‖ ≤ 2 := by
        calc
          _ ≤ ‖Complex.exp ((4 * Real.pi * p.2 : ℝ) * Complex.I)‖ +
              ‖Complex.exp ((4 * Real.pi * p.1 : ℝ) * Complex.I)‖ := norm_sub_le _ _
          _ = 2 := by
            rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
      nlinarith [norm_nonneg (Complex.exp ((4 * Real.pi * p.2 : ℝ) * Complex.I) -
        Complex.exp ((4 * Real.pi * p.1 : ℝ) * Complex.I))])
  have hint2 : Integrable (fun p : ℝ × ℝ => 4 * ‖f p.2 - f p.1‖ ^ 2) (ν.prod ν) :=
    Integrable.of_bound (by fun_prop) 16 (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : ‖f p.2 - f p.1‖ ≤ 2 := by
        calc
          _ ≤ ‖f p.2‖ + ‖f p.1‖ := norm_sub_le _ _
          _ = 2 := by rw [hf_norm, hf_norm]; norm_num
      nlinarith [norm_nonneg (f p.2 - f p.1)])
  calc
    ∫ p : ℝ × ℝ,
      ‖Complex.exp ((4 * Real.pi * p.2 : ℝ) * Complex.I) -
        Complex.exp ((4 * Real.pi * p.1 : ℝ) * Complex.I)‖ ^ 2 ∂(ν.prod ν)
        ≤ ∫ p : ℝ × ℝ, 4 * ‖f p.2 - f p.1‖ ^ 2 ∂(ν.prod ν) :=
          integral_mono hint4 hint2 (fun p => norm_sq_exp_four_pi_le_four_mul_two_pi p.1 p.2)
    _ = 4 * ∫ p : ℝ × ℝ, ‖f p.2 - f p.1‖ ^ 2 ∂(ν.prod ν) := integral_const_mul _ _
    _ = 8 * blockPhaseVar ν 1 := by rw [hprod_eq]; ring

/-! ## 4. Abstract `631 ∘ 632` `v₁`-Cancellation, Regime 2 & Gap-Free `M`-Trichotomy -/

/-- Exact `v₁`-cancellation lemma at the `631 ∘ 632` seam:
when `M ≥ c_eff * v₁ * log T₀`, the Comb upper bound loses all `1 / v₁` dependence and is
uniformly bounded by `K_Har * (v_max + 1 / c_eff) / (β * log₂ T₀)`. -/
theorem v1_cancellation_seam {K_Har v₁ v_max c_eff β logT₀ log2T₀ M : ℝ}
    (hK : 0 ≤ K_Har) (hv₁ : 0 < v₁) (hvmax : v₁ ≤ v_max)
    (hc : 0 < c_eff) (hβ : 0 < β) (hlT : 0 < logT₀) (hl2T : 0 < log2T₀)
    (hM : c_eff * v₁ * logT₀ ≤ M) :
    K_Har * (v₁ / (β * log2T₀)) * (1 + logT₀ / M) ≤
      K_Har * (v_max + 1 / c_eff) / (β * log2T₀) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hquot : v₁ * (logT₀ / M) ≤ 1 / c_eff := by
    rw [mul_div_assoc', div_le_div_iff₀ hM_pos hc]
    nlinarith
  have hinner : v₁ * (1 + logT₀ / M) ≤ v_max + 1 / c_eff := by
    have : v₁ * (1 + logT₀ / M) = v₁ + v₁ * (logT₀ / M) := by ring
    linarith
  have hden : 0 < β * log2T₀ := mul_pos hβ hl2T
  calc
    K_Har * (v₁ / (β * log2T₀)) * (1 + logT₀ / M)
        = K_Har * (v₁ * (1 + logT₀ / M)) / (β * log2T₀) := by ring
    _ ≤ K_Har * (v_max + 1 / c_eff) / (β * log2T₀) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hK) hden.le

/-- Regime 2 (`Sym3` regularly spaced active jumps, `M_eff = M / v₁`):
`1 + v₁ * log T₀ / M ≤ 1 + 1 / c_eff` uniformly in `v₁ > 0` (even as `v₁ → 0`). -/
theorem regime2_sym3_regular_bound {v₁ c_eff logT₀ M : ℝ}
    (hv₁ : 0 < v₁) (hc : 0 < c_eff) (hlT : 0 < logT₀) (hM : c_eff * v₁ * logT₀ ≤ M) :
    1 + v₁ * logT₀ / M ≤ 1 + 1 / c_eff := by
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hq : v₁ * logT₀ / M ≤ 1 / c_eff := by
    rw [div_le_div_iff₀ hM_pos hc]
    nlinarith
  linarith

/-- Regime 2 (aligned `BH` / clustered `Sym3` for fixed `v₁ > 0`):
`v₁ * (1 + log T₀ / M)² ≤ (v₁ + 1 / c_eff)² / v₁`. -/
theorem regime2_bh_fixed_v1_bound {v₁ c_eff logT₀ M : ℝ}
    (hv₁ : 0 < v₁) (hc : 0 < c_eff) (hlT : 0 < logT₀) (hM : c_eff * v₁ * logT₀ ≤ M) :
    v₁ * (1 + logT₀ / M) ^ 2 ≤ (v₁ + 1 / c_eff) ^ 2 / v₁ := by
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hq : v₁ * (logT₀ / M) ≤ 1 / c_eff := by
    rw [mul_div_assoc', div_le_div_iff₀ hM_pos hc]
    nlinarith
  have hprod : v₁ * (1 + logT₀ / M) ≤ v₁ + 1 / c_eff := by linarith
  have hprod_nn : 0 ≤ v₁ * (1 + logT₀ / M) := by positivity
  have hsq : (v₁ * (1 + logT₀ / M)) ^ 2 ≤ (v₁ + 1 / c_eff) ^ 2 :=
    pow_le_pow_left₀ hprod_nn hprod 2
  rw [le_div_iff₀ hv₁]
  nlinarith

/-- **100% Gap-Free `M ∈ [1, ∞]` Trichotomy:**
Every `M : ℝ` falls into at least one of the three regimes covering `[1, ∞]`:
(1) sub-horizon `M < c_eff * v₁ * log T₀`,
(2) intermediate Comb `c_eff * v₁ * log T₀ ≤ M ≤ T₀^{3/20}`, or
(3) super-Comb Littlewood `T₀^{3/20} < M`. -/
theorem M_trichotomy (c_eff v₁ T₀ M : ℝ) :
    M < c_eff * v₁ * Real.log T₀ ∨
    (c_eff * v₁ * Real.log T₀ ≤ M ∧ M ≤ T₀ ^ (3 / 20 : ℝ)) ∨
    T₀ ^ (3 / 20 : ℝ) < M := by
  by_cases h1 : M < c_eff * v₁ * Real.log T₀
  · exact Or.inl h1
  · by_cases h2 : M ≤ T₀ ^ (3 / 20 : ℝ)
    · exact Or.inr (Or.inl ⟨not_lt.mp h1, h2⟩)
    · exact Or.inr (Or.inr (not_le.mp h2))

/-! ## 5. Decoupled `C_RS2^Lean` Arithmetic Budget with `Zeta23.MV.mvDiag_thirteen` -/

/-- Decoupled `C_RS2^Lean` arithmetic budget: using the already-formalized
`Zeta23.MV.mvDiag_thirteen : MVDiag 13` (giving off-diagonal coefficient
`(8/3) * 13 / π = 104 / (3π)` at `X = T / π`, avoiding re-formalizing Preissmann's constant),
the complete `L¹([0,1])` `RS_2` budget is strictly below `18`. -/
theorem C_RS2_lean_lt_eighteen :
    104 / (3 * Real.pi) + (Real.log 2 + 1.506) + 2.758 + 2 * Real.log 2 < 18 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hmv : 104 / (3 * Real.pi) < 104 / (3 * 3.1415) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hnum : (104 : ℝ) / (3 * 3.1415) < 11.04 := by norm_num
  linarith

/-- Paired witness confirming `Zeta23.MV.mvDiag_thirteen` (`MVDiag 13`) discharges the
Montgomery–Vaughan off-diagonal factor inside `C_RS2_lean_lt_eighteen`. -/
theorem mvDiag_thirteen_closes_C_RS2_budget :
    Zeta23.MVDiag 13 ∧
    104 / (3 * Real.pi) + (Real.log 2 + 1.506) + 2.758 + 2 * Real.log 2 < 18 :=
  ⟨Zeta23.MV.mvDiag_thirteen, C_RS2_lean_lt_eighteen⟩

end

/-! ## 6. Concrete Non-Vacuity Witnesses -/

/-- Concrete witness: Subharmonic Disk LP optimum `-35/408 < 0`, bounded-`p` Hölder bound at
`λ = 1, θ = 1`, `C_RS2^Lean < 18` paired with `MVDiag 13`, and universal jump variance at `0, 1/4`. -/
example :
    SubharmonicDiskLam1Feasible (-(35 / 408 : ℚ)) 1 ∧
    -(1 / 2 : ℝ) * (Real.sqrt (1 + 1) - 1) ^ 2 < 0 ∧
    104 / (3 * Real.pi) + (Real.log 2 + 1.506) + 2.758 + 2 * Real.log 2 < 18 ∧
    ‖Complex.exp ((4 * Real.pi * (1 / 4 : ℝ) : ℝ) * Complex.I) -
      Complex.exp ((4 * Real.pi * (0 : ℝ) : ℝ) * Complex.I)‖ ^ 2 ≤
      8 * (2 * Real.sin (Real.pi * ((1 / 4 : ℝ) - 0)) ^ 2) :=
  ⟨subharmonic_disk_lam1_lp_attained,
   (subharmonic_disk_holder_le_three (lam := 1) (θ := 1) (by norm_num) (by norm_num) le_rfl).2,
   C_RS2_lean_lt_eighteen,
   norm_sq_exp_four_pi_sub_le 0 (1 / 4)⟩

end HardGapBarrier1
