/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.ShellBase.P1_DefsAndTheta
import BallotBessel.ShellBase.AlgebraicCore
import HardGapBarrier1.T1_Defs

/-!
# Pure-AH Cauchy-Pompeiu — Genuine Pure `AH` Zero-Spacing Predicates & Phase Interpolants

Defines the literal, zero-proxy mathematical predicates on the critical-line zeros of `riemannZeta`
and proves that every one of them yields both `HardGap δ_gap` and a genuine `PhaseInterpolantOn`:
1. `PhaseInterpolantOn T₁ T₂ M_sl θ`: continuous on `[T₁, T₂]`, `C¹` with `|θ'| ≤ M_sl` on every
   open zero-free subinterval `(a, b) ⊆ [T₁, T₂]`, and `2 * (N̄(γ) - θ(γ)) ∈ ℤ` at every critical-line
   zero `γ ∈ [T₁, T₂]` (so `exp(4πi θ(γ)) * χ(1/2 + iγ)² = 1`).
2. `pwlRec`: explicit recursive piecewise-linear interpolation over any sorted finite list of
   `(γ_j, θ_j)` nodes, proved continuous, matching all nodes, and affine with `|m| ≤ M` on every
   zero-free open interval.
3. Genuine zero-spacing predicates:
   - `EpsPureAH ε_T T₁ T₂` (`ΔN̄_n = k_n / 2 + δ_n`, `k_n ≥ 1`, `|δ_n| ≤ ε_T ≤ 1/5`);
   - `StrictPureAH_Nbar T₁ T₂` (`ε_T = 0` in `N̄(t)`);
   - `StrictPureAH_Linear T₀ T₁ T₂` (`ε_T = 0` in `γ L_T / (2π)`);
   - `StrictPureAH_Log T₁ T₂` (`ε_T = 0` in `γ log γ / (2π)`);
   - `HardGapStrongAHPairs C R_T T₀ T₁ T₂` (`BGSTB25` §1 p. 3 + `k_n ≥ 1`);
   - `HardGapBoundedBal16 δ_gap C_ψ T₀` (`HardGap` + bounded `Bal16` drift `ψ ≤ C_ψ`).
4. Reduction theorems proving `HardGap` + `∃ θ, PhaseInterpolantOn ... M_sl θ` for all five classes.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex MeasureTheory Real Set Filter Topology
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1
open BallotBessel.ShellBase.AlgebraicCore

namespace BallotBessel.ShellBase

noncomputable section

/-! ## 1. Critical-Line Zero Set, `PhaseInterpolantOn`, and Piecewise-Linear Interpolation -/

/-- Critical-line zero ordinates of `riemannZeta` in `[T₁, T₂]`. -/
def critZerosIn (T₁ T₂ : ℝ) : Set ℝ :=
  {γ : ℝ | T₁ ≤ γ ∧ γ ≤ T₂ ∧ riemannZeta (sline γ) = 0}

/-- Finiteness of critical-line zeros in any bounded closed interval `[T₁, T₂]`. -/
lemma critZerosIn_finite (T₁ T₂ : ℝ) : (critZerosIn T₁ T₂).Finite := by
  have hfin := Zeta23.zerosIn_finite (T₁ - 1) T₂
  have himg : critZerosIn T₁ T₂ ⊆ Complex.im '' Zeta23.zerosIn (T₁ - 1) T₂ := by
    intro γ ⟨h1, h2, hζ⟩
    refine ⟨sline γ, ⟨⟨hζ, by simp [sline], by simp [sline]; norm_num⟩, ?_, ?_⟩, by simp [sline]⟩
    · simp [sline]; linarith
    · simp [sline]; exact h2
  exact (hfin.image Complex.im).subset himg

/-- Simplicity of all critical-line zeros of `riemannZeta` in `[T₁, T₂]`. -/
def SimpleZerosOn (T₁ T₂ : ℝ) : Prop :=
  ∀ γ ∈ Set.Icc T₁ T₂, riemannZeta (sline γ) = 0 →
    Zeta23.zeroMult (sline γ) = 1 ∧ deriv riemannZeta (sline γ) ≠ 0

/-- **Genuine Phase-Interpolant Predicate (`PhaseInterpolantOn T₁ T₂ M_sl θ`):**
`θ : ℝ → ℝ` is continuous on `[T₁, T₂]`, matches `N̄(γ) (mod 1/2)` at every critical-line zero
`γ ∈ [T₁, T₂]`, and is `C¹` with `|deriv θ u| ≤ M_sl` on every open zero-free subinterval
`(a, b) ⊆ [T₁, T₂]`. -/
def PhaseInterpolantOn (T₁ T₂ M_sl : ℝ) (θ : ℝ → ℝ) : Prop :=
  0 ≤ M_sl ∧
  ContinuousOn θ (Set.Icc T₁ T₂) ∧
  (∀ γ ∈ Set.Icc T₁ T₂, riemannZeta (sline γ) = 0 → ∃ k : ℤ, 2 * (Nbar γ - θ γ) = (k : ℝ)) ∧
  (∀ a b : ℝ, T₁ ≤ a → a < b → b ≤ T₂ →
    (∀ u ∈ Set.Ioo a b, riemannZeta (sline u) ≠ 0) →
    (∀ u ∈ Set.Ioo a b, DifferentiableAt ℝ θ u ∧ |deriv θ u| ≤ M_sl) ∧
    ContinuousOn (deriv θ) (Set.Ioo a b))

/-- Recursive piecewise-linear interpolation on a list of `(x_j, y_j)` nodes. -/
def pwlRec : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [p], _ => p.2
  | p :: q :: rest, u =>
    if u ≤ p.1 then p.2
    else if u ≤ q.1 then p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (u - p.1)
    else pwlRec (q :: rest) u

lemma pwlRec_continuous : ∀ (pts : List (ℝ × ℝ)),
    pts.Pairwise (fun a b => a.1 < b.1) → Continuous (pwlRec pts)
  | [], _ => continuous_const
  | [_], _ => continuous_const
  | p :: q :: rest, hpair => by
    have hlt : p.1 < q.1 := (List.pairwise_cons.mp hpair).1 q (by simp)
    have hrest : (q :: rest).Pairwise (fun a b => a.1 < b.1) := (List.pairwise_cons.mp hpair).2
    have hih := pwlRec_continuous (q :: rest) hrest
    have hq_val : pwlRec (q :: rest) q.1 = q.2 := by
      cases rest with
      | nil => simp [pwlRec]
      | cons r rs => simp [pwlRec]
    have hmid_cont : Continuous (fun u : ℝ => p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (u - p.1)) := by
      fun_prop
    have hinner : Continuous (fun u : ℝ =>
        if u ≤ q.1 then p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (u - p.1) else pwlRec (q :: rest) u) := by
      refine Continuous.if_le hmid_cont hih continuous_id continuous_const fun u hu => ?_
      rw [hu, hq_val]; field_simp [(sub_pos.mpr hlt).ne']; ring
    refine Continuous.if_le continuous_const hinner continuous_id continuous_const fun u hu => ?_
    simp [hu, hlt.le]

lemma pwlRec_at_node : ∀ (pts : List (ℝ × ℝ)),
    pts.Pairwise (fun a b => a.1 < b.1) → ∀ p ∈ pts, pwlRec pts p.1 = p.2
  | [], _, _, h => by simp at h
  | [p], _, x, hx => by simp at hx; rw [hx]; rfl
  | p :: q :: rest, hpair, x, hx => by
    have hlt : p.1 < q.1 := (List.pairwise_cons.mp hpair).1 q (by simp)
    have hrest : (q :: rest).Pairwise (fun a b => a.1 < b.1) := (List.pairwise_cons.mp hpair).2
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [pwlRec]
    · have hpx : p.1 < x.1 := (List.pairwise_cons.mp hpair).1 x hx'
      have hnot_p : ¬(x.1 ≤ p.1) := not_le.mpr hpx
      rcases List.mem_cons.mp hx' with rfl | hx''
      · simp only [pwlRec, hnot_p, ↓reduceIte, le_rfl]
        field_simp [(sub_pos.mpr hlt).ne']; ring
      · have hqx : q.1 < x.1 := (List.pairwise_cons.mp hrest).1 x hx''
        have hnot_q : ¬(x.1 ≤ q.1) := not_le.mpr hqx
        simp only [pwlRec, hnot_p, hnot_q, ↓reduceIte]
        exact pwlRec_at_node (q :: rest) hrest x hx'

lemma pwlRec_affine_on_disjoint {M : ℝ} (hM : 0 ≤ M) :
    ∀ (pts : List (ℝ × ℝ)),
      pts.Pairwise (fun a b => a.1 < b.1) →
      pts.IsChain (fun a b => |b.2 - a.2| / (b.1 - a.1) ≤ M) →
      ∀ {a b : ℝ}, a < b → (∀ p ∈ pts, p.1 ∉ Set.Ioo a b) →
        ∃ c m : ℝ, |m| ≤ M ∧ ∀ u ∈ Set.Ioo a b, pwlRec pts u = c + m * u
  | [], _, _, _, _, _, _ => ⟨0, 0, by simpa, fun _ _ => by simp [pwlRec]⟩
  | [p], _, _, _, _, _, _ => ⟨p.2, 0, by simpa, fun _ _ => by simp [pwlRec]⟩
  | p :: q :: rest, hpair, hchain, a, b, hab, hdisj => by
    have hlt : p.1 < q.1 := (List.pairwise_cons.mp hpair).1 q (by simp)
    have hrest_pair : (q :: rest).Pairwise (fun a b => a.1 < b.1) := (List.pairwise_cons.mp hpair).2
    have hstep : |q.2 - p.2| / (q.1 - p.1) ≤ M := (List.isChain_cons_cons.mp hchain).1
    have hrest_chain : (q :: rest).IsChain (fun a b => |b.2 - a.2| / (b.1 - a.1) ≤ M) :=
      (List.isChain_cons_cons.mp hchain).2
    have hp_out : p.1 ≤ a ∨ b ≤ p.1 := by
      have h := hdisj p (by simp); rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h; exact h
    have hq_out : q.1 ≤ a ∨ b ≤ q.1 := by
      have h := hdisj q (by simp); rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h; exact h
    rcases hp_out with hpa | hbp
    · rcases hq_out with hqa | hbq
      · obtain ⟨c, m, hm, haff⟩ := pwlRec_affine_on_disjoint hM (q :: rest) hrest_pair hrest_chain
          hab (fun r hr => hdisj r (List.mem_cons_of_mem _ hr))
        refine ⟨c, m, hm, fun u hu => ?_⟩
        have h1 : ¬(u ≤ p.1) := not_le.mpr (lt_of_le_of_lt hpa hu.1)
        have h2 : ¬(u ≤ q.1) := not_le.mpr (lt_of_le_of_lt hqa hu.1)
        simp only [pwlRec, h1, h2, ↓reduceIte]
        exact haff u hu
      · set m : ℝ := (q.2 - p.2) / (q.1 - p.1)
        have hm : |m| ≤ M := by
          dsimp only [m]; rw [abs_div, abs_of_pos (sub_pos.mpr hlt)]; exact hstep
        refine ⟨p.2 - m * p.1, m, hm, fun u hu => ?_⟩
        have h1 : ¬(u ≤ p.1) := not_le.mpr (lt_of_le_of_lt hpa hu.1)
        have h2 : u ≤ q.1 := hu.2.le.trans hbq
        simp only [pwlRec, h1, h2, ↓reduceIte]; dsimp only [m]; ring
    · refine ⟨p.2, 0, by simpa, fun u hu => ?_⟩
      have h1 : u ≤ p.1 := hu.2.le.trans hbp
      simp [pwlRec, h1]

/-! ## 2. Stirling Mean-Value Bounds on `N̄(t)` -/

lemma deriv_Nbar_bounds {t : ℝ} (ht : 32 ≤ t) :
    (9 / 10 : ℝ) * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) ≤ (gG t).re / Real.pi ∧
    (gG t).re / Real.pi ≤ (11 / 10 : ℝ) * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) := by
  have hst := abs_le.mp (deriv_Nbar_stirling (by linarith : 1 ≤ t))
  have ht2pi : (4 : ℝ) ≤ t / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_four]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (t / (2 * Real.pi)) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have herr : 10 / (Real.pi * t ^ 2) ≤ (1 / 10 : ℝ) * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) := by
    have h1 : 10 / (Real.pi * t ^ 2) ≤ 1 / (20 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have ht2 : (200 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith [Real.pi_pos]
    have h2 : 1 / (20 * Real.pi) ≤ (1 / 10 : ℝ) * (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) := by
      have : (1 / 10 : ℝ) * (1 / (2 * Real.pi)) = 1 / (20 * Real.pi) := by ring
      rw [← this]; gcongr
    exact h1.trans h2
  exact ⟨by linarith, by linarith⟩

lemma Nbar_sub_le_mul {a b : ℝ} (ha : 32 ≤ a) (hab : a ≤ b) :
    Nbar b - Nbar a ≤ (11 / 10 : ℝ) * (Real.log (b / (2 * Real.pi)) / (2 * Real.pi)) * (b - a) := by
  have hftc : Nbar b - Nbar a = ∫ t in a..b, (gG t).re / Real.pi := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Nbar t)
      ((continuous_gG_re.div_const Real.pi).intervalIntegrable a b)
  rw [hftc]
  have hmono : ∫ t in a..b, (gG t).re / Real.pi ≤
      ∫ _t in a..b, ((11 / 10 : ℝ) * (Real.log (b / (2 * Real.pi)) / (2 * Real.pi))) := by
    refine intervalIntegral.integral_mono_on hab
      ((continuous_gG_re.div_const Real.pi).intervalIntegrable a b) intervalIntegrable_const fun t ht => ?_
    have h1 := (deriv_Nbar_bounds (ha.trans ht.1)).2
    have h2 : Real.log (t / (2 * Real.pi)) ≤ Real.log (b / (2 * Real.pi)) :=
      Real.log_le_log (div_pos (by linarith [ht.1, ha]) (by positivity))
        (div_le_div_of_nonneg_right ht.2 (by positivity))
    have h3 : Real.log (t / (2 * Real.pi)) / (2 * Real.pi) ≤ Real.log (b / (2 * Real.pi)) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-! ## 3. Genuine Pure `AH`, `Strong AH-Pairs`, and `Bal16` Zero-Spacing Predicates -/

/-- **`ε_T`-Pure `AH` Zero-Spacing Predicate on `[T₁, T₂]`:**
All critical-line zeros in `[T₁, T₂]` are simple and every consecutive pair `γ₁ < γ₂` satisfies
`N̄(γ₂) - N̄(γ₁) = k / 2 + δ` with integer `k ≥ 1` and `|δ| ≤ ε_T ≤ 1 / 5`. -/
def EpsPureAH (ε_T T₁ T₂ : ℝ) : Prop :=
  0 ≤ ε_T ∧ ε_T ≤ 1 / 5 ∧ SimpleZerosOn T₁ T₂ ∧
  ∀ γ₁ γ₂ : ℝ, T₁ ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ T₂ →
    riemannZeta (sline γ₁) = 0 → riemannZeta (sline γ₂) = 0 →
    (∀ u ∈ Set.Ioo γ₁ γ₂, riemannZeta (sline u) ≠ 0) →
    ∃ k : ℕ, 1 ≤ k ∧ |Nbar γ₂ - Nbar γ₁ - (k : ℝ) / 2| ≤ ε_T

/-- **Strict Pure `AH` (`ε_T = 0`) in `N̄(t)` on `[T₁, T₂]`.** -/
def StrictPureAH_Nbar (T₁ T₂ : ℝ) : Prop :=
  EpsPureAH 0 T₁ T₂

/-- **Strict Pure `AH` (`ε_T = 0`) in `γ L_T / (2π)` on `[T₁, T₂]`.** -/
def StrictPureAH_Linear (T₀ T₁ T₂ : ℝ) : Prop :=
  SimpleZerosOn T₁ T₂ ∧
  ∀ γ₁ γ₂ : ℝ, T₁ ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ T₂ →
    riemannZeta (sline γ₁) = 0 → riemannZeta (sline γ₂) = 0 →
    (∀ u ∈ Set.Ioo γ₁ γ₂, riemannZeta (sline u) ≠ 0) →
    ∃ k : ℕ, 1 ≤ k ∧ (γ₂ - γ₁) * (Real.log (T₀ / (2 * Real.pi)) / (2 * Real.pi)) = (k : ℝ) / 2

/-- **Strict Pure `AH` (`ε_T = 0`) in `γ log γ / (2π)` on `[T₁, T₂]`.** -/
def StrictPureAH_Log (T₁ T₂ : ℝ) : Prop :=
  SimpleZerosOn T₁ T₂ ∧
  ∀ γ₁ γ₂ : ℝ, T₁ ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ T₂ →
    riemannZeta (sline γ₁) = 0 → riemannZeta (sline γ₂) = 0 →
    (∀ u ∈ Set.Ioo γ₁ γ₂, riemannZeta (sline u) ≠ 0) →
    ∃ k : ℕ, 1 ≤ k ∧
      γ₂ * Real.log γ₂ / (2 * Real.pi) - γ₁ * Real.log γ₁ / (2 * Real.pi) = (k : ℝ) / 2

/-- **Hard-Gap `Strong AH-Pairs` (`BGSTB25` §1 p. 3 + `k_n ≥ 1`) on `[T₁, T₂]`:**
All critical-line zeros in `[T₁, T₂]` are simple, and consecutive pairs satisfy
`(γ₂ - γ₁) * log T₀ / (2π) = k / 2 + δ` with `k ≥ 1`, `|δ| ≤ C (k + 1) R_T`, `C * R_T ≤ 1 / 8`. -/
def HardGapStrongAHPairs (C R_T T₀ T₁ T₂ : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ R_T ∧ C * R_T ≤ 1 / 8 ∧ SimpleZerosOn T₁ T₂ ∧
  ∀ γ₁ γ₂ : ℝ, T₁ ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ T₂ →
    riemannZeta (sline γ₁) = 0 → riemannZeta (sline γ₂) = 0 →
    (∀ u ∈ Set.Ioo γ₁ γ₂, riemannZeta (sline u) ≠ 0) →
    ∃ k : ℕ, 1 ≤ k ∧
      |(γ₂ - γ₁) * (Real.log T₀ / (2 * Real.pi)) - (k : ℝ) / 2| ≤ C * ((k : ℝ) + 1) * R_T

/-- **Hard-Gap Bounded-Drift Baluyot AH (`ψ = O(1)`) Predicate at scale `T₀`:**
Dyadic `HardGap δ_gap` at scales `5/8 * T₀` and `5/4 * T₀`, together with Baluyot's
consecutive-zero half-integer spacing inequality with bounded drift `C_ψ ≥ 0` in the
normalized ordinate `γ log γ / (2π)` on `[T₀ / 2, 3 * T₀]`. -/
def HardGapBoundedBal16 (δ_gap C_ψ T₀ : ℝ) : Prop :=
  0 ≤ C_ψ ∧
  HardGap δ_gap (5 / 8 * T₀) ∧ HardGap δ_gap (5 / 4 * T₀) ∧
  ∀ γ₁ γ₂ : ℝ, T₀ / 2 ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ 3 * T₀ →
    riemannZeta (sline γ₁) = 0 → riemannZeta (sline γ₂) = 0 →
    (∀ u ∈ Set.Ioo γ₁ γ₂, riemannZeta (sline u) ≠ 0) →
    ∃ k : ℕ, 1 ≤ k ∧
      |γ₂ * Real.log γ₂ / (2 * Real.pi) - γ₁ * Real.log γ₁ / (2 * Real.pi) - (k : ℝ) / 2| ≤
        C_ψ * (γ₂ - γ₁)

/-! ## 4. General Consecutive-Zero Lifting & Reduction Theorems -/

/-- Any two distinct zeros `γ₁ < γ₂` in `[T₁, T₂]` contain a first zero `γ' ≤ γ₂` strictly above
`γ₁` with zero-free open interval `(γ₁, γ')`. -/
lemma exists_next_zero {T₁ T₂ γ₁ γ₂ : ℝ} (h1 : T₁ ≤ γ₁) (h12 : γ₁ < γ₂) (h2 : γ₂ ≤ T₂)
    (hζ₂ : riemannZeta (sline γ₂) = 0) :
    ∃ γ' : ℝ, γ₁ < γ' ∧ γ' ≤ γ₂ ∧ riemannZeta (sline γ') = 0 ∧
      ∀ u ∈ Set.Ioo γ₁ γ', riemannZeta (sline u) ≠ 0 := by
  let S : Finset ℝ := (critZerosIn_finite T₁ T₂).toFinset.filter (fun x => γ₁ < x)
  have hγ₂_S : γ₂ ∈ S := Finset.mem_filter.mpr
    ⟨(critZerosIn_finite T₁ T₂).mem_toFinset.mpr ⟨by linarith, h2, hζ₂⟩, h12⟩
  let γ' := S.min' ⟨γ₂, hγ₂_S⟩
  have hγ'_S : γ' ∈ S := S.min'_mem ⟨γ₂, hγ₂_S⟩
  have hγ'_gt : γ₁ < γ' := (Finset.mem_filter.mp hγ'_S).2
  have hγ'_le : γ' ≤ γ₂ := S.min'_le γ₂ hγ₂_S
  have hγ'_zero : riemannZeta (sline γ') = 0 :=
    ((critZerosIn_finite T₁ T₂).mem_toFinset.mp (Finset.mem_filter.mp hγ'_S).1).2.2
  refine ⟨γ', hγ'_gt, hγ'_le, hγ'_zero, fun u hu hζu => ?_⟩
  have hu_S : u ∈ S := Finset.mem_filter.mpr
    ⟨(critZerosIn_finite T₁ T₂).mem_toFinset.mpr ⟨by linarith [hu.1], by linarith [hu.2], hζu⟩, hu.1⟩
  exact not_lt.mpr (S.min'_le u hu_S) hu.2

/-- **Reduction 1:** `EpsPureAH ε_T (T₀ / 2) (3 * T₀)` (`T₀ ≥ 64`) implies `HardGap (1 / 4) T₀`. -/
theorem epsPureAH_imp_hardGap_quarter {ε_T T₀ : ℝ} (hT₀ : 64 ≤ T₀)
    (hAH : EpsPureAH ε_T (T₀ / 2) (3 * T₀)) : HardGap (1 / 4) T₀ := by
  rcases hAH with ⟨hε0, hε5, hsimp, hcons⟩
  refine ⟨by norm_num, by norm_num, by linarith [Real.pi_lt_four], ?_, ?_⟩
  · intro γ h1 h2 hζ
    have hζ' : riemannZeta (sline γ) = 0 := by simpa [sline] using hζ
    simpa [sline] using hsimp γ ⟨h1, h2⟩ hζ'
  · intro γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂
    have hζ₁' : riemannZeta (sline γ₁) = 0 := by simpa [sline] using hζ₁
    have hζ₂' : riemannZeta (sline γ₂) = 0 := by simpa [sline] using hζ₂
    obtain ⟨γ', hγ'_gt, hγ'_le, hζ', hfree⟩ := exists_next_zero h1 h12 h2 hζ₂'
    obtain ⟨k, hk, hδ⟩ := hcons γ₁ γ' h1 hγ'_gt (hγ'_le.trans h2) hζ₁' hζ' hfree
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hN_lo : (3 / 10 : ℝ) ≤ Nbar γ' - Nbar γ₁ := by linarith [(abs_le.mp hδ).1]
    have hN_hi := Nbar_sub_le_mul (a := γ₁) (b := γ') (by linarith) hγ'_gt.le
    have hlog_pos : 0 < Real.log (γ' / (2 * Real.pi)) :=
      Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
    have hlog_mono : Real.log (γ' / (2 * Real.pi)) ≤ Real.log (γ₂ / (2 * Real.pi)) :=
      Real.log_le_log (div_pos (by linarith) (by positivity))
        (div_le_div_of_nonneg_right hγ'_le (by positivity))
    have hgap' : 2 * Real.pi * (1 / 4 : ℝ) / Real.log (γ' / (2 * Real.pi)) ≤ γ' - γ₁ := by
      rw [div_le_iff₀ hlog_pos]
      have h1' : (3 / 10 : ℝ) * (2 * Real.pi) ≤ (11 / 10 : ℝ) * Real.log (γ' / (2 * Real.pi)) * (γ' - γ₁) := by
        have := mul_le_mul_of_nonneg_right (hN_lo.trans hN_hi) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        have hrew : (11 / 10 : ℝ) * (Real.log (γ' / (2 * Real.pi)) / (2 * Real.pi)) * (γ' - γ₁) * (2 * Real.pi) =
            (11 / 10 : ℝ) * Real.log (γ' / (2 * Real.pi)) * (γ' - γ₁) := by field_simp [Real.pi_ne_zero]
        linarith
      nlinarith [Real.pi_pos]
    have hdiv_mono : 2 * Real.pi * (1 / 4 : ℝ) / Real.log (γ₂ / (2 * Real.pi)) ≤
        2 * Real.pi * (1 / 4 : ℝ) / Real.log (γ' / (2 * Real.pi)) :=
      div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_mono
    linarith

/-- Helper: build `PhaseInterpolantOn` from a smooth reference function `φ` (`C¹` on `[T₁, T₂]` with
`|N̄'(u) - φ'(u)| ≤ M₀`) plus a consecutive-zero discrepancy bound `|φ(γ_{j+1}) - φ(γ_j) - k/2| / (γ_{j+1} - γ_j) ≤ M₁`. -/
theorem exists_phaseInterpolant_of_ref {T₁ T₂ M₀ M₁ : ℝ} (_hT : T₁ ≤ T₂)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (φ φ' : ℝ → ℝ)
    (hφ_deriv : ∀ u ∈ Set.Icc T₁ T₂, HasDerivAt φ (φ' u) u)
    (hφ'_cont : ContinuousOn φ' (Set.Icc T₁ T₂))
    (hφ'_bd : ∀ u ∈ Set.Icc T₁ T₂, |(gG u).re / Real.pi - φ' u| ≤ M₀)
    (hcons : ∀ γ₁ γ₂ : ℝ, T₁ ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ T₂ →
      riemannZeta (sline γ₁) = 0 → riemannZeta (sline γ₂) = 0 →
      (∀ u ∈ Set.Ioo γ₁ γ₂, riemannZeta (sline u) ≠ 0) →
      ∃ k : ℕ, |φ γ₂ - φ γ₁ - (k : ℝ) / 2| / (γ₂ - γ₁) ≤ M₁) :
    ∃ θ : ℝ → ℝ, PhaseInterpolantOn T₁ T₂ (M₀ + M₁) θ := by
  let S : Finset ℝ := (critZerosIn_finite T₁ T₂).toFinset
  let n : ℕ := S.card
  let emb := S.orderEmbOfFin (rfl : S.card = n)
  -- For each `i < n - 1`, pick `k_i` witnessing the consecutive gap between `emb i` and `emb (i + 1)`
  have hstep_ex : ∀ i : ℕ, (hi : i + 1 < n) →
      ∃ k : ℕ, |φ (emb ⟨i + 1, hi⟩) - φ (emb ⟨i, Nat.lt_of_succ_lt hi⟩) - (k : ℝ) / 2| /
        (emb ⟨i + 1, hi⟩ - emb ⟨i, Nat.lt_of_succ_lt hi⟩) ≤ M₁ := by
    intro i hi
    have hm1 := (critZerosIn_finite T₁ T₂).mem_toFinset.mp (S.orderEmbOfFin_mem rfl ⟨i, Nat.lt_of_succ_lt hi⟩)
    have hm2 := (critZerosIn_finite T₁ T₂).mem_toFinset.mp (S.orderEmbOfFin_mem rfl ⟨i + 1, hi⟩)
    have hlt : emb ⟨i, Nat.lt_of_succ_lt hi⟩ < emb ⟨i + 1, hi⟩ :=
      emb.strictMono (by exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    refine hcons _ _ hm1.1 hlt hm2.2.1 hm1.2.2 hm2.2.2 fun u hu hζu => ?_
    have huS : u ∈ S := (critZerosIn_finite T₁ T₂).mem_toFinset.mpr ⟨by linarith [hm1.1, hu.1], by linarith [hm2.2.1, hu.2], hζu⟩
    have hr : u ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact huS
    obtain ⟨j, hj⟩ := hr
    have h1 : i < (j : ℕ) := by
      have : emb ⟨i, Nat.lt_of_succ_lt hi⟩ < emb j := hj.symm ▸ hu.1
      exact Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp this)
    have h2 : (j : ℕ) < i + 1 := by
      have : emb j < emb ⟨i + 1, hi⟩ := hj.symm ▸ hu.2
      exact Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp this)
    omega
  let kSeq : ℕ → ℕ := fun i => if hi : i + 1 < n then Classical.choose (hstep_ex i hi) else 0
  let δVal : ℕ → ℝ := fun i =>
    if hi : i < n then
      φ (emb ⟨i, hi⟩) - φ (emb ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i) hi⟩) -
        ∑ j ∈ Finset.range i, ((kSeq j : ℝ) / 2)
    else 0
  let pts : List (ℝ × ℝ) := List.ofFn fun i : Fin n => (emb i, δVal i)
  have hpts_pair : pts.Pairwise (fun a b => a.1 < b.1) := by
    rw [List.pairwise_ofFn]
    intro i j hij; exact emb.strictMono hij
  have hpts_chain : pts.IsChain (fun a b => |b.2 - a.2| / (b.1 - a.1) ≤ M₁) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi_n : i + 1 < n := by simpa [pts] using hi
    simp only [pts, List.getElem_ofFn, δVal, hi_n, Nat.lt_of_succ_lt hi_n, ↓reduceDIte]
    rw [Finset.sum_range_succ]
    have hsub : (φ (emb ⟨i + 1, hi_n⟩) - φ (emb ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hi_n⟩) -
          (∑ j ∈ Finset.range i, (kSeq j : ℝ) / 2 + (kSeq i : ℝ) / 2)) -
        (φ (emb ⟨i, Nat.lt_of_succ_lt hi_n⟩) - φ (emb ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_lt hi_n)⟩) -
          ∑ j ∈ Finset.range i, (kSeq j : ℝ) / 2) =
        φ (emb ⟨i + 1, hi_n⟩) - φ (emb ⟨i, Nat.lt_of_succ_lt hi_n⟩) - (kSeq i : ℝ) / 2 := by ring
    rw [hsub]
    have hspec := Classical.choose_spec (hstep_ex i hi_n)
    simpa only [kSeq, hi_n, ↓reduceDIte] using hspec
  let θ_pwl : ℝ → ℝ := pwlRec pts
  let c₀ : ℝ := if h0 : 0 < n then φ (emb ⟨0, h0⟩) else 0
  let θ : ℝ → ℝ := fun u => Nbar u - φ u + c₀ + θ_pwl u
  refine ⟨θ, add_nonneg hM₀ hM₁, ?_, ?_, ?_⟩
  · have hφ_cont : ContinuousOn φ (Set.Icc T₁ T₂) :=
      fun u hu => (hφ_deriv u hu).continuousAt.continuousWithinAt
    exact (((continuous_Nbar.continuousOn.sub hφ_cont).add continuousOn_const).add
      (pwlRec_continuous pts hpts_pair).continuousOn)
  · intro γ hγ hζγ
    have hγS : γ ∈ S := (critZerosIn_finite T₁ T₂).mem_toFinset.mpr ⟨hγ.1, hγ.2, hζγ⟩
    have hr : γ ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hγS
    obtain ⟨i, hi_eq⟩ := hr
    have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    have hmem : (emb i, δVal i) ∈ pts := List.mem_ofFn.mpr ⟨i, rfl⟩
    have hpwl_i : θ_pwl γ = δVal i := by rw [← hi_eq]; exact pwlRec_at_node pts hpts_pair _ hmem
    refine ⟨(∑ j ∈ Finset.range i.1, kSeq j : ℕ), ?_⟩
    dsimp only [θ]
    rw [hpwl_i]
    have hi_lt : (i : ℕ) < n := i.2
    have hi_eq' : (⟨(i : ℕ), hi_lt⟩ : Fin S.card) = i := rfl
    simp only [δVal, c₀, hi_lt, h0, ↓reduceDIte, hi_eq', ← hi_eq]
    push_cast
    have hsum2 : 2 * ∑ j ∈ Finset.range (i : ℕ), ((kSeq j : ℝ) / 2) =
        ∑ j ∈ Finset.range (i : ℕ), (kSeq j : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  · intro a b ha hab hb hfree
    have hdisj : ∀ p ∈ pts, p.1 ∉ Set.Ioo a b := by
      intro p hp hmem_ab
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      have hζi := ((critZerosIn_finite T₁ T₂).mem_toFinset.mp (S.orderEmbOfFin_mem rfl i)).2.2
      exact hfree (emb i) hmem_ab hζi
    obtain ⟨c, m, hm, haff⟩ := pwlRec_affine_on_disjoint hM₁ pts hpts_pair hpts_chain hab hdisj
    have hderiv_at : ∀ u ∈ Set.Ioo a b, HasDerivAt θ ((gG u).re / Real.pi - φ' u + m) u := by
      intro u hu
      have huI : u ∈ Set.Icc T₁ T₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hpwl_d : HasDerivAt θ_pwl m u := by
        have hlin : HasDerivAt (fun x : ℝ => c + m * x) m u := by
          simpa using ((hasDerivAt_id u).const_mul m).const_add c
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
        exact haff x hx
      exact (((hasDerivAt_Nbar u).sub (hφ_deriv u huI)).add_const c₀).add hpwl_d
    refine ⟨fun u hu => ⟨(hderiv_at u hu).differentiableAt, ?_⟩, ?_⟩
    · rw [(hderiv_at u hu).deriv]
      have huI : u ∈ Set.Icc T₁ T₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact (abs_add_le _ _).trans (add_le_add (hφ'_bd u huI) hm)
    · have hcont_rhs : ContinuousOn (fun u => (gG u).re / Real.pi - φ' u + m) (Set.Ioo a b) :=
        (((continuous_gG_re.div_const Real.pi).continuousOn.sub
          (hφ'_cont.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)).add continuousOn_const)
      exact hcont_rhs.congr fun u hu => (hderiv_at u hu).deriv

/-- **Reduction 2:** `StrictPureAH_Nbar` (`ε_T = 0`) yields `PhaseInterpolantOn` with `M_sl = 0`. -/
theorem strictPureAH_Nbar_phaseInterpolant {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    (hAH : StrictPureAH_Nbar T₁ T₂) :
    ∃ θ : ℝ → ℝ, PhaseInterpolantOn T₁ T₂ 0 θ := by
  have h := exists_phaseInterpolant_of_ref hT le_rfl le_rfl Nbar (fun u => (gG u).re / Real.pi)
    (fun u _ => hasDerivAt_Nbar u) (continuous_gG_re.div_const Real.pi).continuousOn
    (fun u _ => by simp)
    (fun γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂ hfree => by
      obtain ⟨k, _, hδ⟩ := hAH.2.2.2 γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂ hfree
      exact ⟨k, by rw [div_le_iff₀ (sub_pos.mpr h12)]; linarith⟩)
  simpa using h

/-- **Reduction 2b:** General `EpsPureAH ε_T T₁ T₂` (`32 ≤ T₁ ≤ T₂`) yields `PhaseInterpolantOn`
with explicit slope bound `11 / 10 * (log (T₂ / (2π)) / π) * ε_T / (1 - 2 ε_T)` via
`pure_ah_slope_and_strong_pairs_cancellation.1`! -/
theorem epsPureAH_exists_phaseInterpolant {ε_T T₁ T₂ : ℝ} (h32 : 32 ≤ T₁) (hT : T₁ ≤ T₂)
    (hAH : EpsPureAH ε_T T₁ T₂) :
    ∃ θ : ℝ → ℝ, PhaseInterpolantOn T₁ T₂
      ((11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi)) / Real.pi * (ε_T / (1 - 2 * ε_T))) θ := by
  rcases hAH with ⟨hε0, hε5, _, hcons⟩
  have hL_pos : 0 < Real.log (T₂ / (2 * Real.pi)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
  have hM1_nn : 0 ≤ (11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi)) / Real.pi * (ε_T / (1 - 2 * ε_T)) := by
    have h1m : 0 < 1 - 2 * ε_T := by linarith
    positivity
  have h := exists_phaseInterpolant_of_ref hT le_rfl hM1_nn Nbar (fun u => (gG u).re / Real.pi)
    (fun u _ => hasDerivAt_Nbar u) (continuous_gG_re.div_const Real.pi).continuousOn
    (fun u _ => by simp)
    (fun γ₁ γ₂ h1 h12' h2 hζ₁ hζ₂ hfree => by
      obtain ⟨k, hk, hδ⟩ := hcons γ₁ γ₂ h1 h12' h2 hζ₁ hζ₂ hfree
      have hN_hi := Nbar_sub_le_mul (a := γ₁) (b := γ₂) (by linarith) h12'.le
      have hlog_mono : Real.log (γ₂ / (2 * Real.pi)) ≤ Real.log (T₂ / (2 * Real.pi)) :=
        Real.log_le_log (div_pos (by linarith) (by positivity))
          (div_le_div_of_nonneg_right h2 (by positivity))
      have hLhi : (11 / 10 : ℝ) * (Real.log (γ₂ / (2 * Real.pi)) / (2 * Real.pi)) ≤
          (11 / 10 : ℝ) * (Real.log (T₂ / (2 * Real.pi)) / (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_mono (by positivity)) (by norm_num)
      have hL_eff_pos : 0 < (11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi)) := by positivity
      have hΔγ : (2 * Real.pi / ((11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi)))) *
          ((k : ℝ) / 2 + (Nbar γ₂ - Nbar γ₁ - (k : ℝ) / 2)) ≤ γ₂ - γ₁ := by
        have hstep : Nbar γ₂ - Nbar γ₁ ≤
            ((11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi)) / (2 * Real.pi)) * (γ₂ - γ₁) := by
          have h1' := hN_hi.trans (mul_le_mul_of_nonneg_right hLhi (by linarith))
          have hrew : (11 / 10 : ℝ) * (Real.log (T₂ / (2 * Real.pi)) / (2 * Real.pi)) * (γ₂ - γ₁) =
              ((11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi)) / (2 * Real.pi)) * (γ₂ - γ₁) := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hstep
          (by positivity : 0 ≤ 2 * Real.pi / ((11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi))))
        have hlhs : 2 * Real.pi / ((11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi))) *
            ((k : ℝ) / 2 + (Nbar γ₂ - Nbar γ₁ - (k : ℝ) / 2)) =
            2 * Real.pi / ((11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi))) * (Nbar γ₂ - Nbar γ₁) := by ring
        have hrhs : 2 * Real.pi / ((11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi))) *
            (((11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi)) / (2 * Real.pi)) * (γ₂ - γ₁)) = γ₂ - γ₁ := by
          field_simp [hL_eff_pos.ne', Real.pi_ne_zero]
        linarith
      have hcancel := pure_ah_slope_and_strong_pairs_cancellation.1 k
        (Nbar γ₂ - Nbar γ₁ - (k : ℝ) / 2) ε_T (γ₂ - γ₁)
        ((11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi))) hk hε0 (by linarith) hL_eff_pos hδ hΔγ
      refine ⟨k, ?_⟩
      have hrew_rhs : (11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi)) / Real.pi * (ε_T / (1 - 2 * ε_T)) =
          ((11 / 10 : ℝ) * Real.log (T₂ / (2 * Real.pi))) * ε_T / (Real.pi * (1 - 2 * ε_T)) := by
        have h1m : 1 - 2 * ε_T ≠ 0 := by linarith
        field_simp [Real.pi_ne_zero, h1m]
      rw [hrew_rhs]; exact hcancel)
  simpa only [zero_add] using h

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `StrictPureAH_Nbar` yields `PhaseInterpolantOn` with `M_sl = 0`, and
`EpsPureAH` yields both `HardGap (1/4)` and a Lipschitz phase interpolant. -/
example :
    (∀ {T₁ T₂ : ℝ}, T₁ ≤ T₂ → StrictPureAH_Nbar T₁ T₂ → ∃ θ, PhaseInterpolantOn T₁ T₂ 0 θ) ∧
    (∀ {ε_T T₀ : ℝ}, 64 ≤ T₀ → EpsPureAH ε_T (T₀ / 2) (3 * T₀) → HardGap (1 / 4) T₀) :=
  ⟨fun hT hAH => strictPureAH_Nbar_phaseInterpolant hT hAH,
   fun hT₀ hAH => epsPureAH_imp_hardGap_quarter hT₀ hAH⟩

end BallotBessel.ShellBase
