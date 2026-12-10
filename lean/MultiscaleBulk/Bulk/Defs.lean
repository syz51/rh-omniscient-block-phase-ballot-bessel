/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import FormalMath.Zeta23.Statement.SeamClosed
import MicroWindow.SeamC.F141CoreDefs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Paper B2-5 Multi-Scale Bulk — Raw-Mathlib Observables, Bulk Sets & Moments (`Defs`)

100% pure-Mathlib core definitions (`Bucket B = 0`, zero analytic-bridge `structure`s, zero `sorry`,
standard axioms only) wired directly to Mathlib's `riemannZeta`, `deriv riemannZeta`,
`Zeta23.zerosIn_finite`, `Zeta23.zeroMult`, and `Zeta23.Ncount`.

Designed for clean downstream reuse by BOTH Paper B2-5 tracks (`W2A` `B25OptLambdaHarper`,
`W2B` `B25B2Collapse`) AND Paper B2-2 Unified (`standalone-formalization`):
1. Logarithmic scales `L_T`, `L_2`, `L_3`, `L_4`, unit spacing `alpha0`, shift ceiling `b_max`,
   and unfolded gap `unfoldedGap`.
2. Genuine Hadamard local repulsion observables `logC1`, `C1` and shifted Hadamard log-ratio
   `H_shift` over `Zeta23.zetaZeroConfig.carrier`.
3. Bulk sets `B_1`, `B_2`, `B_L`, `B_W`, `B_Whit`, plus exact tail predicates `tail1_loc`
   and `tail2_shift`.
4. Subset-parameterized negative and horizontal moments `J_neg_subset`, `M_hor_subset`,
   `I_neg_subset` (and total shortcuts) with nonnegativity, monotonicity, and union bounds.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set

namespace MultiscaleBulk.Bulk

noncomputable section

/-! ## 1. Logarithmic Scales, Unit Spacing & Unfolded Gaps -/

/-- Dyadic-scale zero-density logarithm `L_T(T) = log (T / (2π))`. -/
def L_T (T : ℝ) : ℝ := Real.log (T / (2 * Real.pi))

/-- Double logarithm `L_2(T) = log (log T)`. -/
def L_2 (T : ℝ) : ℝ := Real.log (Real.log T)

/-- Triple logarithm `L_3(T) = log (L_2(T))`. -/
def L_3 (T : ℝ) : ℝ := Real.log (L_2 T)

/-- Quadruple logarithm `L_4(T) = log (L_3(T))`. -/
def L_4 (T : ℝ) : ℝ := Real.log (L_3 T)

/-- Unit mean zero spacing `α₀(T) = 2π / L_T(T)`. -/
def alpha0 (T : ℝ) : ℝ := 2 * Real.pi / L_T T

/-- Multi-scale shift ceiling `b_max(T) = L_T(T) / (2π L_2(T))`. -/
def b_max (T : ℝ) : ℝ := L_T T / (2 * Real.pi * L_2 T)

/-- Unfolded vertical gap `u_{m,n} = (γ₁ - γ₂) * L_T(T) / (2π)`. -/
def unfoldedGap (T γ₁ γ₂ : ℝ) : ℝ := (γ₁ - γ₂) * L_T T / (2 * Real.pi)

lemma L_T_pos {T : ℝ} (hT : 2 * Real.pi < T) : 0 < L_T T := by
  unfold L_T
  exact Real.log_pos ((one_lt_div (by positivity)).mpr hT)

lemma L_T_le_log {T : ℝ} (hT : 0 < T) : L_T T ≤ Real.log T := by
  unfold L_T
  apply Real.log_le_log (by positivity)
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  exact div_le_self hT.le hpi

lemma one_le_L_T {T : ℝ} (hT : 20 ≤ T) : 1 ≤ L_T T := by
  unfold L_T
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hexp0 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma half_log_le_L_T {T : ℝ} (hT : 100 ≤ T) : Real.log T / 2 ≤ L_T T := by
  unfold L_T
  have hTpos : 0 < T := by linarith
  have hsq : (2 * Real.pi) ^ 2 ≤ T := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hlog : 2 * Real.log (2 * Real.pi) ≤ Real.log T := by
    have h1 := Real.log_le_log (by positivity) hsq
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  rw [Real.log_div hTpos.ne' (by positivity)]
  linarith

lemma L_2_pos {T : ℝ} (hT : 100 ≤ T) : 0 < L_2 T := by
  unfold L_2
  apply Real.log_pos
  have h1 : Real.exp 1 < T := lt_trans Real.exp_one_lt_d9 (by linarith)
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

lemma alpha0_pos {T : ℝ} (hT : 2 * Real.pi < T) : 0 < alpha0 T :=
  div_pos (by positivity) (L_T_pos hT)

lemma alpha0_mul_L_T {T : ℝ} (hT : 2 * Real.pi < T) :
    alpha0 T * L_T T = 2 * Real.pi := by
  unfold alpha0
  exact div_mul_cancel₀ _ (L_T_pos hT).ne'

lemma b_max_pos {T : ℝ} (hT : 100 ≤ T) : 0 < b_max T := by
  unfold b_max
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2 : 0 < L_2 T := L_2_pos hT
  positivity

lemma unfoldedGap_eq_div_alpha0 {T γ₁ γ₂ : ℝ} (hT : 2 * Real.pi < T) :
    unfoldedGap T γ₁ γ₂ = (γ₁ - γ₂) / alpha0 T := by
  unfold unfoldedGap alpha0
  have hLT : L_T T ≠ 0 := (L_T_pos hT).ne'
  field_simp [hLT, Real.pi_pos.ne']

lemma alpha0_div_gap_eq_inv_unfolded {T γ₁ γ₂ : ℝ} (hT : 2 * Real.pi < T) :
    alpha0 T ^ 2 / (γ₁ - γ₂) ^ 2 = 1 / (unfoldedGap T γ₁ γ₂) ^ 2 := by
  rw [unfoldedGap_eq_div_alpha0 hT]
  by_cases h0 : γ₁ - γ₂ = 0
  · simp [h0]
  · have hα : alpha0 T ≠ 0 := (alpha0_pos hT).ne'
    field_simp [h0, hα]

/-! ## 2. Genuine Raw-Mathlib Repulsion `C_n(1)` & Shifted Hadamard Ratio `H_n(b)` -/

/-- Simplicity predicate for a nontrivial zero of `riemannZeta`. -/
def IsSimpleZero (ρ : ℂ) : Prop :=
  Zeta23.IsNontrivialZero ρ ∧ Zeta23.zeroMult ρ = 1

/-- Full Hadamard local repulsion log-product
`log C_n(1) = ∑'_{ρ ≠ ρ₀} m_ρ * log (1 + u_{ρ, ρ₀}⁻²)`, wired directly to
`Zeta23.zetaZeroConfig.carrier` and `Zeta23.zeroMult`. -/
def logC1 (T : ℝ) (ρ₀ : ℂ) : ℝ :=
  ∑' ρ : Zeta23.zetaZeroConfig.carrier,
    if (ρ : ℂ) = ρ₀ then (0 : ℝ)
    else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      Real.log (1 + (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2)

/-- Full Hadamard local repulsion product `C_n(1) = exp (log C_n(1)) = ∏'_{ρ ≠ ρ₀} (1 + u⁻²)^{m_ρ}`. -/
def C1 (T : ℝ) (ρ₀ : ℂ) : ℝ := Real.exp (logC1 T ρ₀)

lemma C1_pos (T : ℝ) (ρ₀ : ℂ) : 0 < C1 T ρ₀ := Real.exp_pos _

lemma logC1_nonneg (T : ℝ) (ρ₀ : ℂ) : 0 ≤ logC1 T ρ₀ := by
  unfold logC1
  refine tsum_nonneg fun ρ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg (alpha0 T)) (sq_nonneg (ρ₀.im - (ρ : ℂ).im))]))

lemma one_le_C1 (T : ℝ) (ρ₀ : ℂ) : 1 ≤ C1 T ρ₀ := by
  unfold C1
  exact Real.one_le_exp (logC1_nonneg T ρ₀)

lemma C1_le_iff_logC1_le {T C₀ : ℝ} {ρ₀ : ℂ} (hC₀ : 0 < C₀) :
    C1 T ρ₀ ≤ C₀ ↔ logC1 T ρ₀ ≤ Real.log C₀ := by
  unfold C1
  rw [← Real.exp_log hC₀, Real.exp_le_exp, Real.log_exp]

lemma logC1_eq_unfolded {T : ℝ} (hT : 2 * Real.pi < T) (ρ₀ : ℂ) :
    logC1 T ρ₀ =
      ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        if (ρ : ℂ) = ρ₀ then (0 : ℝ)
        else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          Real.log (1 + 1 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) := by
  unfold logC1
  refine tsum_congr fun ρ => ?_
  split_ifs
  · rfl
  · rw [alpha0_div_gap_eq_inv_unfolded hT]

/-- Exact Hadamard shift kernel `φ_b(u) = (1/2) log (((1 + b)² + u²) / (1 + u²))`. -/
def shiftKernel (b u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2))

lemma shiftKernel_nonneg {b : ℝ} (hb : 0 ≤ b) (u : ℝ) : 0 ≤ shiftKernel b u := by
  unfold shiftKernel
  have hden : 0 < 1 + u ^ 2 := by positivity
  have hge1 : 1 ≤ ((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2) := by
    rw [one_le_div hden]; nlinarith
  exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)

lemma shiftKernel_even (b u : ℝ) : shiftKernel b (-u) = shiftKernel b u := by
  unfold shiftKernel; simp

lemma shiftKernel_zero {b : ℝ} (hb : 0 ≤ b) : shiftKernel b 0 = Real.log (1 + b) := by
  unfold shiftKernel
  have h1b : 0 < 1 + b := by linarith
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one]
  rw [Real.log_pow, Nat.cast_ofNat]
  ring

/-- Shifted Hadamard log-ratio
`H_n(b) = (1/2) ∑'_ρ m_ρ log (((1 + b)² + u_{ρ, ρ₀}²) / (1 + u_{ρ, ρ₀}²)) - π b`,
summing over all nontrivial zeros (including `ρ = ρ₀`). -/
def H_shift (T b : ℝ) (ρ₀ : ℂ) : ℝ :=
  (∑' ρ : Zeta23.zetaZeroConfig.carrier,
    (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      ((1 / 2 : ℝ) * Real.log ((((1 + b) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) /
        ((alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2)))) - Real.pi * b

lemma H_shift_eq_unfolded {T : ℝ} (hT : 2 * Real.pi < T) (b : ℝ) (ρ₀ : ℂ) :
    H_shift T b ρ₀ =
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * shiftKernel b (unfoldedGap T ρ₀.im (ρ : ℂ).im)) -
        Real.pi * b := by
  unfold H_shift shiftKernel
  congr 1
  refine tsum_congr fun ρ => ?_
  congr 2
  rw [unfoldedGap_eq_div_alpha0 hT]
  have hα : alpha0 T ≠ 0 := (alpha0_pos hT).ne'
  have hα2 : alpha0 T ^ 2 ≠ 0 := pow_ne_zero 2 hα
  field_simp [hα, hα2]

/-! ## 3. Multi-Scale Bulk Sets & Exact Two-Tail Predicates -/

/-- Local nearest-neighbor bulk `B_1(δ₀) = {simple ρ : min_{ρ' ≠ ρ} |u_{ρ', ρ}| ≥ δ₀}`. -/
def B_1 (T δ₀ : ℝ) : Set ℂ :=
  {ρ | IsSimpleZero ρ ∧
    ∀ ρ' : Zeta23.zetaZeroConfig.carrier, (ρ' : ℂ) ≠ ρ →
      δ₀ ≤ |unfoldedGap T (ρ' : ℂ).im ρ.im|}

/-- Local repulsion-product bulk `B_2(C₀) = {simple ρ : C_n(1) ≤ C₀}`. -/
def B_2 (T C₀ : ℝ) : Set ℂ :=
  {ρ | IsSimpleZero ρ ∧ C1 T ρ ≤ C₀}

/-- Multi-scale linear-shift bulk
`B_L(C₀, C₁) = {ρ ∈ B_2(C₀) : ∀ b ∈ [1, b_max(T)], H_n(b) / b ≤ C₁}`. -/
def B_L (T C₀ C₁ : ℝ) : Set ℂ :=
  {ρ | ρ ∈ B_2 T C₀ ∧ ∀ b : ℝ, 1 ≤ b → b ≤ b_max T → H_shift T b ρ / b ≤ C₁}

/-- Local Bounded Local Density `BLD(M₀)` on the window `[ρ.im - H, ρ.im + H]`:
every unit-unfolded subinterval `(a, a + α₀(T)] ⊆ [ρ.im - H, ρ.im + H]` contains at most `M₀`
zeros (counted with multiplicity). -/
def IsLocalBLD (T M₀ H : ℝ) (ρ : ℂ) : Prop :=
  ∀ a : ℝ, ρ.im - H ≤ a → a + alpha0 T ≤ ρ.im + H →
    (Zeta23.Ncount a (a + alpha0 T) : ℝ) ≤ M₀

/-- Shrinking local-`BLD` window bulk `B_W(M₀, C₀, H) = {ρ ∈ B_2(C₀) : BLD(M₀) on [γ - H, γ + H]}`. -/
def B_W (T M₀ C₀ H : ℝ) : Set ℂ :=
  {ρ | ρ ∈ B_2 T C₀ ∧ IsLocalBLD T M₀ H ρ}

/-- Whitney-jump bulk `B_Whit(C₀, C₁^base, B_*) = {ρ ∈ B_2(C₀) : ∀ b ∈ [B_*, b_max(T)], H_n(b)/b ≤ C₁^base}`
(zero cap on scales `b < B_*`, directly supporting `companion-result` Thm. 2 and `W2A`). -/
def B_Whit (T C₀ C₁_base B_star : ℝ) : Set ℂ :=
  {ρ | ρ ∈ B_2 T C₀ ∧ ∀ b : ℝ, B_star ≤ b → b ≤ b_max T → H_shift T b ρ / b ≤ C₁_base}

/-- Tail 1 (local repulsion tail): non-simple zeros or `C_n(1) > C₀`. -/
def tail1_loc (T C₀ : ℝ) : Set ℂ := (B_2 T C₀)ᶜ

/-- Tail 2 (multi-scale shift-excess tail): zeros in `B_2(C₀)` failing the `C₁` shift cap. -/
def tail2_shift (T C₀ C₁ : ℝ) : Set ℂ :=
  {ρ | ρ ∈ B_2 T C₀ ∧ ∃ b : ℝ, 1 ≤ b ∧ b ≤ b_max T ∧ C₁ < H_shift T b ρ / b}

lemma B_L_subset_B_2 (T C₀ C₁ : ℝ) : B_L T C₀ C₁ ⊆ B_2 T C₀ :=
  fun _ h => h.1

lemma B_W_subset_B_2 (T M₀ C₀ H : ℝ) : B_W T M₀ C₀ H ⊆ B_2 T C₀ :=
  fun _ h => h.1

lemma B_Whit_subset_B_2 (T C₀ C₁_base B_star : ℝ) : B_Whit T C₀ C₁_base B_star ⊆ B_2 T C₀ :=
  fun _ h => h.1

lemma B_Whit_one_eq_B_L (T C₀ C₁ : ℝ) : B_Whit T C₀ C₁ 1 = B_L T C₀ C₁ := rfl

lemma B_L_subset_B_Whit {T C₀ C₁ B_star : ℝ} (hB : 1 ≤ B_star) :
    B_L T C₀ C₁ ⊆ B_Whit T C₀ C₁ B_star :=
  fun _ h => ⟨h.1, fun b hb hbm => h.2 b (le_trans hB hb) hbm⟩

lemma B_Whit_mono_B_star {T C₀ C₁ B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    B_Whit T C₀ C₁ B₁ ⊆ B_Whit T C₀ C₁ B₂ :=
  fun _ h => ⟨h.1, fun b hb hbm => h.2 b (le_trans hB hb) hbm⟩

lemma B_L_mono_C₁ {T C₀ C₁ C₁' : ℝ} (hC : C₁ ≤ C₁') :
    B_L T C₀ C₁ ⊆ B_L T C₀ C₁' :=
  fun _ h => ⟨h.1, fun b hb1 hbm => (h.2 b hb1 hbm).trans hC⟩

/-! ## 4. Subset-Parameterized Negative & Horizontal Moments (Reusable API) -/

/-- Finite set of distinct nontrivial zeros of `riemannZeta` with ordinate in `(T, 2T]`. -/
def zerosFinset (T : ℝ) : Finset ℂ :=
  (Zeta23.zerosIn_finite T (2 * T)).toFinset

lemma mem_zerosFinset_iff {T : ℝ} {ρ : ℂ} :
    ρ ∈ zerosFinset T ↔ Zeta23.IsNontrivialZero ρ ∧ T < ρ.im ∧ ρ.im ≤ 2 * T := by
  unfold zerosFinset
  rw [Set.Finite.mem_toFinset]
  rfl

/-- Subset-parameterized discrete negative moment
`J_{-k}(T; S) = ∑_{ρ ∈ (T, 2T] ∩ S} m_ρ * ‖ζ'(ρ)‖^{-2k}`. -/
def J_neg_subset (k T : ℝ) (S : Set ℂ) : ℝ :=
  ∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S),
    (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k))

/-- Total discrete negative moment `J_{-k}(T)` over `(T, 2T]`. -/
def J_neg_total (k T : ℝ) : ℝ := J_neg_subset k T Set.univ

/-- Subset-parameterized discrete horizontal shifted moment
`M_{-k}^{hor}(T; δ, S) = ∑_{ρ ∈ (T, 2T] ∩ S} m_ρ * ‖ζ(1/2 + δ + i ρ.im)‖^{-2k}`. -/
def M_hor_subset (k T δ : ℝ) (S : Set ℂ) : ℝ :=
  ∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S),
    (Zeta23.zeroMult ρ : ℝ) *
      ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))

/-- Total discrete horizontal shifted moment `M_{-k}^{hor}(T; δ)` over `(T, 2T]`. -/
def M_hor_total (k T δ : ℝ) : ℝ := M_hor_subset k T δ Set.univ

/-- Subset-parameterized continuous horizontal negative moment
`I_{-k}(δ, T; S) = (1/T) ∫_{[T, 2T] ∩ S} ‖ζ(1/2 + δ + i t)‖^{-2k} dt`. -/
def I_neg_subset (k δ T : ℝ) (S : Set ℝ) : ℝ :=
  (1 / T) * ∫ t in Set.Icc T (2 * T) ∩ S,
    ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k))

/-- Total continuous horizontal negative moment `I_{-k}(δ, T)` over `[T, 2T]`. -/
def I_neg_total (k δ T : ℝ) : ℝ := I_neg_subset k δ T Set.univ

lemma J_neg_subset_nonneg (k T : ℝ) (S : Set ℂ) : 0 ≤ J_neg_subset k T S :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

lemma M_hor_subset_nonneg (k T δ : ℝ) (S : Set ℂ) : 0 ≤ M_hor_subset k T δ S :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

lemma I_neg_subset_nonneg {k δ T : ℝ} (hT : 0 ≤ T) (S : Set ℝ) : 0 ≤ I_neg_subset k δ T S := by
  unfold I_neg_subset
  exact mul_nonneg (div_nonneg zero_le_one hT)
    (MeasureTheory.setIntegral_nonneg_of_ae (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _))

lemma J_neg_subset_mono (k T : ℝ) {S₁ S₂ : Set ℂ} (hsub : S₁ ⊆ S₂) :
    J_neg_subset k T S₁ ≤ J_neg_subset k T S₂ := by
  unfold J_neg_subset
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_)
    (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hρ).1, hsub (Finset.mem_filter.mp hρ).2⟩

lemma M_hor_subset_mono (k T δ : ℝ) {S₁ S₂ : Set ℂ} (hsub : S₁ ⊆ S₂) :
    M_hor_subset k T δ S₁ ≤ M_hor_subset k T δ S₂ := by
  unfold M_hor_subset
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_)
    (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hρ).1, hsub (Finset.mem_filter.mp hρ).2⟩

lemma J_neg_subset_union_le (k T : ℝ) (S₁ S₂ : Set ℂ) :
    J_neg_subset k T (S₁ ∪ S₂) ≤ J_neg_subset k T S₁ + J_neg_subset k T S₂ := by
  unfold J_neg_subset
  set A := (zerosFinset T).filter (fun ρ => ρ ∈ S₁)
  set B := (zerosFinset T).filter (fun ρ => ρ ∈ S₂)
  have hsub : (zerosFinset T).filter (fun ρ => ρ ∈ S₁ ∪ S₂) ⊆ A ∪ B := by
    intro ρ hρ
    obtain ⟨hZ, hmem⟩ := Finset.mem_filter.mp hρ
    rw [Finset.mem_union]
    rcases hmem with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hZ, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hZ, h2⟩)
  have hnn : ∀ ρ ∈ A ∪ B, 0 ≤ (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) :=
    fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : ∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S₁ ∪ S₂),
        (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
      ∑ ρ ∈ A ∪ B, (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ hρ _ => hnn ρ hρ)
  have h2 : ∑ ρ ∈ A ∪ B, (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
      (∑ ρ ∈ A, (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k))) +
      ∑ ρ ∈ B, (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) := by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
      (f := fun ρ => (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)))
    have hi : 0 ≤ ∑ ρ ∈ A ∩ B, (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  convert h1.trans h2 using 1
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

lemma M_hor_subset_union_le (k T δ : ℝ) (S₁ S₂ : Set ℂ) :
    M_hor_subset k T δ (S₁ ∪ S₂) ≤ M_hor_subset k T δ S₁ + M_hor_subset k T δ S₂ := by
  unfold M_hor_subset
  set A := (zerosFinset T).filter (fun ρ => ρ ∈ S₁)
  set B := (zerosFinset T).filter (fun ρ => ρ ∈ S₂)
  have hsub : (zerosFinset T).filter (fun ρ => ρ ∈ S₁ ∪ S₂) ⊆ A ∪ B := by
    intro ρ hρ
    obtain ⟨hZ, hmem⟩ := Finset.mem_filter.mp hρ
    rw [Finset.mem_union]
    rcases hmem with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hZ, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hZ, h2⟩)
  have hnn : ∀ ρ ∈ A ∪ B, 0 ≤ (Zeta23.zeroMult ρ : ℝ) *
      ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) :=
    fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : ∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S₁ ∪ S₂),
        (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
      ∑ ρ ∈ A ∪ B, (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ hρ _ => hnn ρ hρ)
  have h2 : ∑ ρ ∈ A ∪ B, (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
      (∑ ρ ∈ A, (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) +
      ∑ ρ ∈ B, (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) := by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
      (f := fun ρ => (Zeta23.zeroMult ρ : ℝ) *
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)))
    have hi : 0 ≤ ∑ ρ ∈ A ∩ B, (Zeta23.zeroMult ρ : ℝ) *
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  convert h1.trans h2 using 1
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- Bridge to `F141MicroWindow.SeamC.M_neg_half_hor`: at `k = 1/2`, `M_hor_total (1/2) T δ`
equals `M_neg_half_hor T δ` identically. -/
lemma M_hor_total_half_eq_F141 (T δ : ℝ) :
    M_hor_total (1 / 2) T δ = MicroWindow.SeamC.M_neg_half_hor T δ := by
  unfold M_hor_total M_hor_subset zerosFinset MicroWindow.SeamC.M_neg_half_hor
  simp only [Set.mem_univ, Finset.filter_true]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [show -(2 * (1 / 2 : ℝ)) = (-1 : ℝ) by ring, Real.rpow_neg_one]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `B_L ⊆ B_Whit` monotonicity, `1 ≤ C1`, and `M_hor_total (1/2)`
exact identity with `F141MicroWindow.SeamC.M_neg_half_hor` at `T = 100`. -/
example :
    0 < L_T 100 ∧ 0 < alpha0 100 ∧ 0 < b_max 100 ∧
    B_L 100 10 1 ⊆ B_Whit 100 10 1 4 ∧
    M_hor_total (1 / 2) 100 1 = MicroWindow.SeamC.M_neg_half_hor 100 1 :=
  ⟨L_T_pos (by linarith [Real.pi_lt_four]),
   alpha0_pos (by linarith [Real.pi_lt_four]),
   b_max_pos le_rfl,
   B_L_subset_B_Whit (by norm_num),
   M_hor_total_half_eq_F141 100 1⟩

end MultiscaleBulk.Bulk
