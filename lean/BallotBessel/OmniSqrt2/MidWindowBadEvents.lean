/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MidWindowExtreme
import BallotBessel.OmniSqrt2.WeightedMVCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Middle-Window Extreme-Event Cardinality & Good/Bad Definitions

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s,
zero `HardGap` hypotheses):
1. `midResCut`, `omniLaplaceMidBad`, & `omniLaplaceMidGood`: defines the Good/Bad split on
   `[2 L₃, L₂']` with threshold `midResCut T₀ = 10⁶ √(L₃ T₀)` and `bfhSqHighCut ≤ 1`
   (split identity in `MidWindowBadSplit`, vanishing `≤ exp (-L₃ T₀)` in `MidWindowBadVanish`).
2. `mid_window_extreme_events_card_le`: proves `|midExtremeBadSet T₀ B| / T₀ ≤ exp (-100 (L₂ T₀)²)`.
3. `mid_window_sobolev_realTruncExp_bound`: 1D Gallagher Sobolev + `mv_truncExp_sin_sobolev_bound`
   on `(1 / T₀) ∑_{t ∈ B_pts} (realTruncExp R_deg (primeShellPoly P a t))²`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open HardGapBarrier1.SubharmonicDisk (riemannZeta_ne_zero_of_re_gt_half)
open MicroWindow.SeamC
  (primeSet primeIoc primeSet_prime primeIoc_prime c_primeSq W_delta_le_prime_sq_uniform)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-- Good-residual cutoff `λ_R(T₀) = 10⁶ √(L₃ T₀) = o(√(L₂ L₃))`. -/
def midResCut (T₀ : ℝ) : ℝ :=
  (10 : ℝ) ^ 6 * Real.sqrt (L_3 T₀)

/-- Bad-residual/prime-square part of `omniLaplaceMid T₀ t` over unit slabs `j < midK T₀`. -/
def omniLaplaceMidBad (T₀ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (midK T₀),
    ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ))
        (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
      if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then
        Real.exp (zetaField s t - s)
      else 0

/-- Good-residual/prime-square part of `omniLaplaceMid T₀ t` over unit slabs `j < midK T₀`. -/
def omniLaplaceMidGood (T₀ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (midK T₀),
    ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ))
        (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
      if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then 0
      else Real.exp (zetaField s t - s)

/-! ## 1. Prime-Shell Identities & `mid_window_extreme_events_card_le` -/

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]; exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma primeShellPoly_eq_dirichletPolyRe {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p)
    (a : ℕ → ℝ) (t : ℝ) :
    primeShellPoly P a t = dirichletPolyRe P ∅ (fun p => (a p : ℂ)) (fun _ => 0) t := by
  unfold primeShellPoly dirichletPolyRe
  simp only [Finset.sum_empty, add_zero, Complex.re_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hP p hp
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hP p hp; omega)
  rw [Complex.re_ofReal_mul, Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hp_pos.le,
    show (Real.log (p : ℝ) : ℂ) * -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((-((1 / 2 : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) + ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have h1 : Real.exp (-((1 / 2 : ℝ) * Real.log (p : ℝ))) = (Real.sqrt (p : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos]; congr 2; ring
  rw [h1]; ring

private lemma bfhSqHighCut_eq_dirichletPolyRe (T₀ s t : ℝ) :
    bfhSqHighCut T₀ s t =
      dirichletPolyRe ∅ (primeIoc (bfhSqCut T₀) (Real.sqrt (bfhCutoff T₀ s)))
        (fun _ => 0) (c_primeSq (bfhCutoff T₀ s) (Real.exp (-s))) t := by
  unfold bfhSqHighCut dirichletPolyRe; simp

private lemma third_pow_le_exp_neg (q : ℕ) : ((1 / 3 : ℝ)) ^ q ≤ Real.exp (-(q : ℝ)) := by
  have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  calc ((1 / 3 : ℝ)) ^ q ≤ (Real.exp (-1)) ^ q := pow_le_pow_left₀ (by norm_num) h1 q
    _ = Real.exp (-(q : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

set_option maxHeartbeats 800000 in
/-- **Extreme-Event Cardinality Bound (`mid_window_extreme_events_card_le`):**
For all sufficiently large `T₀` and any `1`-separated finite set `B ⊆ [T₀, 2 T₀]`,
`((midExtremeBadSet T₀ B).card : ℝ) / T₀ ≤ exp (-100 (L₂ T₀)²)`. -/
theorem mid_window_extreme_events_card_le :
    ∃ T_ext : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_ext ∧
      ∀ {T₀ : ℝ} {B : Finset ℝ}, T_ext ≤ T₀ →
        (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
        (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        ((midExtremeBadSet T₀ B).card : ℝ) / T₀ ≤ Real.exp (-100 * (L_2 T₀) ^ 2) := by
  obtain ⟨C_mv, hCmv, hsob⟩ := sobolev_dirichlet_poly_card_tail
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hL3_div_L2 : Tendsto (fun T : ℝ => L_3 T / L_2 T) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp hL2_top
    refine h.congr' ?_
    filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop 1)] with T hT
    simp only [Function.comp_apply, L_3, Real.rpow_one]
  have hev : ∀ᶠ T₀ : ℝ in atTop,
      10000 ≤ T₀ ∧ 10 ^ 8 ≤ L_2 T₀ ∧ 100 ≤ L_3 T₀ ∧ L_3 T₀ ≤ L_2 T₀ / 100 ∧
      10 ≤ midK0 T₀ ∧ 10 ^ 7 ≤ midK T₀ ∧
      (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000 ∧
      (9 / 10 : ℝ) * L_2 T₀ ≤ (midK T₀ : ℝ) ∧ (midK T₀ : ℝ) ≤ L_2 T₀ ∧
      (400 * (L_2 T₀) ^ 2) * Real.exp (midK1 T₀ : ℝ) ≤ Real.log (T₀ - 1) ∧
      (2 * (L_2 T₀) + 3) * (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) *
        Real.exp (-200 * (L_2 T₀) ^ 2 + 1) ≤ Real.exp (-100 * (L_2 T₀) ^ 2) := by
    have hkill : Tendsto (fun T₀ : ℝ =>
        (2 * (L_2 T₀) + 3) * (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) *
          Real.exp (-100 * (L_2 T₀) ^ 2 + 1)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun x : ℝ =>
          (2 * x + 3) * (32 * (1 + C_mv) * ((200 * x ^ 2) ^ 2 + 1) * (2 * Real.exp x)) *
            Real.exp (-100 * x ^ 2 + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => (10 ^ 10 * (1 + C_mv)) * Real.exp (10 * x - 100 * x ^ 2)) atTop (𝓝 0) := by
          have hex : Tendsto (fun x : ℝ => 10 * x - 100 * x ^ 2) atTop atBot := by
            refine Filter.tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp tendsto_id)
            filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
            dsimp only [Function.comp_apply, id_eq]; nlinarith
          simpa using (Real.tendsto_exp_atBot.comp hex).const_mul (10 ^ 10 * (1 + C_mv))
        refine squeeze_zero' ?_ ?_ h1
        · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx; positivity
        · filter_upwards [Filter.eventually_ge_atTop (10 : ℝ)] with x hx
          have hpoly : (2 * x + 3) * (32 * (1 + C_mv) * ((200 * x ^ 2) ^ 2 + 1) * 2) * Real.exp 1 ≤
              (10 ^ 10 * (1 + C_mv)) * Real.exp (9 * x) := by
            have h1x : x ^ 5 ≤ Real.exp (5 * x) := by
              have := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) 5
              rw [← Real.exp_nat_mul] at this
              calc x ^ 5 ≤ (x + 1) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
                _ ≤ Real.exp (5 * x) := by simpa using this
            have he1 : Real.exp 1 ≤ Real.exp (4 * x) := Real.exp_le_exp.mpr (by linarith)
            have hex9 : x ^ 5 * Real.exp 1 ≤ Real.exp (9 * x) := by
              rw [show (9 : ℝ) * x = 5 * x + 4 * x by ring, Real.exp_add]
              exact mul_le_mul h1x he1 (Real.exp_pos _).le (Real.exp_pos _).le
            have hcoef : (2 * x + 3) * (32 * (1 + C_mv) * ((200 * x ^ 2) ^ 2 + 1) * 2) ≤ (10 ^ 10 * (1 + C_mv)) * x ^ 5 := by
              have h4 : (200 * x ^ 2) ^ 2 + 1 ≤ 40001 * x ^ 4 := by
                have hx2 : 1 ≤ x ^ 2 := by nlinarith
                have hx4 : 1 ≤ x ^ 4 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]; nlinarith
                nlinarith [show (200 * x ^ 2) ^ 2 = 40000 * x ^ 4 by ring]
              have h5 : (2 * x + 3) * ((200 * x ^ 2) ^ 2 + 1) ≤ 3 * x * (40001 * x ^ 4) :=
                mul_le_mul (by linarith) h4 (by positivity) (by linarith)
              have h5' : 3 * x * (40001 * x ^ 4) = 120003 * x ^ 5 := by ring
              nlinarith [hCmv, h5, h5', pow_pos (show 0 < x by linarith) 5]
            calc (2 * x + 3) * (32 * (1 + C_mv) * ((200 * x ^ 2) ^ 2 + 1) * 2) * Real.exp 1
                ≤ ((10 ^ 10 * (1 + C_mv)) * x ^ 5) * Real.exp 1 := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
              _ = (10 ^ 10 * (1 + C_mv)) * (x ^ 5 * Real.exp 1) := by ring
              _ ≤ (10 ^ 10 * (1 + C_mv)) * Real.exp (9 * x) := mul_le_mul_of_nonneg_left hex9 (by positivity)
          calc (2 * x + 3) * (32 * (1 + C_mv) * ((200 * x ^ 2) ^ 2 + 1) * (2 * Real.exp x)) * Real.exp (-100 * x ^ 2 + 1)
              = ((2 * x + 3) * (32 * (1 + C_mv) * ((200 * x ^ 2) ^ 2 + 1) * 2) * Real.exp 1) * (Real.exp x * Real.exp (-100 * x ^ 2)) := by
                rw [Real.exp_add]; ring
            _ ≤ ((10 ^ 10 * (1 + C_mv)) * Real.exp (9 * x)) * (Real.exp x * Real.exp (-100 * x ^ 2)) :=
                mul_le_mul_of_nonneg_right hpoly (by positivity)
            _ = (10 ^ 10 * (1 + C_mv)) * Real.exp (10 * x - 100 * x ^ 2) := by
                rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      refine (hdom.comp hL2_top).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Real.exp 2)] with T₀ hT
      have hlog_pos : 0 < Real.log T₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
        (by rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hT)
      simp only [Function.comp_apply]; unfold L_2; rw [Real.exp_log hlog_pos]
    filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ),
      hL2_top.eventually (Filter.eventually_ge_atTop (10 ^ 8 : ℝ)),
      hL3_top.eventually (Filter.eventually_ge_atTop (100 : ℝ)),
      (tendsto_order.mp hL3_div_L2).2 (1 / 200) (by norm_num),
      (tendsto_order.mp hkill).2 1 zero_lt_one] with T₀ hT hL2 hL3 hrat hkill1
    have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
    have hL3_le : L_3 T₀ ≤ L_2 T₀ / 200 := by linarith [(div_lt_iff₀ (by linarith : 0 < L_2 T₀)).mp hrat]
    have hk0_ge : 10 ≤ midK0 T₀ := Nat.le_floor (by norm_cast; linarith)
    have hk0_le : (midK0 T₀ : ℝ) ≤ 2 * L_3 T₀ := Nat.floor_le (by linarith)
    have hk0_gt : 2 * L_3 T₀ - 1 < (midK0 T₀ : ℝ) := Nat.sub_one_lt_floor _
    have hL2p_ge : (9 / 10 : ℝ) * L_2 T₀ + 2 * L_3 T₀ ≤ L2Prime T₀ := by unfold L2Prime; linarith
    have hk1_ge : L2Prime T₀ ≤ (midK1 T₀ : ℝ) := Nat.le_ceil _
    have hk1_lt : (midK1 T₀ : ℝ) < L2Prime T₀ + 1 := Nat.ceil_lt_add_one (by linarith)
    have hk0_le_k1 : midK0 T₀ ≤ midK1 T₀ := by exact_mod_cast (by linarith : (midK0 T₀ : ℝ) ≤ (midK1 T₀ : ℝ))
    have hK_eq : (midK T₀ : ℝ) = (midK1 T₀ : ℝ) - (midK0 T₀ : ℝ) := by unfold midK; exact Nat.cast_sub hk0_le_k1
    have hK_lo : (9 / 10 : ℝ) * L_2 T₀ ≤ (midK T₀ : ℝ) := by linarith
    have hK_hi : (midK T₀ : ℝ) ≤ L_2 T₀ := by unfold L2Prime at hk1_lt; linarith
    have hK_ge : 10 ^ 7 ≤ midK T₀ := by
      have h1 : ((10 ^ 7 : ℕ) : ℝ) ≤ (midK T₀ : ℝ) := by push_cast; linarith
      exact_mod_cast h1
    have hK_ek0 : (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000 := by
      have h1 : Real.exp (2 * L_3 T₀ - 1) ≤ Real.exp (midK0 T₀ : ℝ) := Real.exp_le_exp.mpr hk0_gt.le
      have h2 : Real.exp (2 * L_3 T₀ - 1) = (L_2 T₀) ^ 2 / Real.exp 1 := by
        rw [Real.exp_sub, show 2 * L_3 T₀ = ((2 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul]
        unfold L_3; rw [Real.exp_log (by linarith)]
      have h3 : 1000 * L_2 T₀ ≤ (L_2 T₀) ^ 2 / Real.exp 1 := by
        rw [le_div_iff₀ (Real.exp_pos 1)]; nlinarith [Real.exp_one_lt_d9]
      linarith
    have hBT_exp : (400 * (L_2 T₀) ^ 2) * Real.exp (midK1 T₀ : ℝ) ≤ Real.log (T₀ - 1) := by
      have hek1 : Real.exp (midK1 T₀ : ℝ) ≤ Real.exp 1 * Real.log T₀ / (L_2 T₀) ^ 11 := by
        have h1 : Real.exp (midK1 T₀ : ℝ) ≤ Real.exp (L_2 T₀ - 11 * L_3 T₀ + 1) := by unfold L2Prime at hk1_lt; exact Real.exp_le_exp.mpr hk1_lt.le
        have h2 : Real.exp (L_2 T₀ - 11 * L_3 T₀ + 1) = Real.exp 1 * Real.log T₀ / (L_2 T₀) ^ 11 := by
          rw [Real.exp_add, Real.exp_sub, show 11 * L_3 T₀ = ((11 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul,
            show Real.exp (L_3 T₀) = L_2 T₀ from Real.exp_log (by linarith),
            show Real.exp (L_2 T₀) = Real.log T₀ from Real.exp_log hlogT_pos]; ring
        linarith
      have hlogT1 : Real.log T₀ / 2 ≤ Real.log (T₀ - 1) := by
        have h := Real.log_le_log (by positivity) (show T₀ / 2 ≤ T₀ - 1 by linarith)
        rw [Real.log_div (by linarith) two_ne_zero] at h
        have hlt10 : 10 ≤ Real.log T₀ := by
          have : Real.exp (10 ^ 8) ≤ Real.log T₀ := by unfold L_2 at hL2; rw [← Real.exp_log hlogT_pos]; exact Real.exp_le_exp.mpr hL2
          linarith [Real.add_one_le_exp ((10 ^ 8 : ℝ))]
        linarith [Real.log_two_lt_d9]
      have hfrac : (400 * (L_2 T₀) ^ 2) * (Real.exp 1 * Real.log T₀ / (L_2 T₀) ^ 11) ≤ Real.log T₀ / 2 := by
        have hL2p : (0 : ℝ) < (L_2 T₀) ^ 9 := pow_pos (by linarith) 9
        rw [show (400 * (L_2 T₀) ^ 2) * (Real.exp 1 * Real.log T₀ / (L_2 T₀) ^ 11) =
          (400 * Real.exp 1 / (L_2 T₀) ^ 9) * Real.log T₀ by field_simp [(by linarith : L_2 T₀ ≠ 0)]]
        have h400 : 400 * Real.exp 1 / (L_2 T₀) ^ 9 ≤ 1 / 2 := by
          rw [div_le_iff₀ hL2p]
          have h9 : (10 ^ 8 : ℝ) ≤ (L_2 T₀) ^ 9 := by
            have h1 : (10 ^ 8 : ℝ) ≤ (L_2 T₀) ^ 1 := by simpa using hL2
            exact h1.trans (pow_le_pow_right₀ (by linarith) (by norm_num : 1 ≤ 9))
          linarith [Real.exp_one_lt_d9]
        nlinarith [hlogT_pos]
      have hmul := mul_le_mul_of_nonneg_left hek1 (by positivity : (0 : ℝ) ≤ 400 * (L_2 T₀) ^ 2)
      linarith
    have hkill' : (2 * (L_2 T₀) + 3) * (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) *
          Real.exp (-200 * (L_2 T₀) ^ 2 + 1) ≤ Real.exp (-100 * (L_2 T₀) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right hkill1.le (Real.exp_pos (-100 * (L_2 T₀) ^ 2)).le
      rw [one_mul, mul_assoc, ← Real.exp_add] at h1
      convert h1 using 2; congr 1; ring
    have hL3_le100 : L_3 T₀ ≤ L_2 T₀ / 100 := by linarith
    exact ⟨hT, hL2, hL3, hL3_le100, hk0_ge, hK_ge, hK_ek0, hK_lo, hK_hi, hBT_exp, hkill'⟩
  obtain ⟨T_ext, hText⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max T_ext (Real.exp (Real.exp (Real.exp 3))), le_max_right _ _,
    fun {T₀ B} hT₀ hB hsep => ?_⟩
  obtain ⟨hT10k, hL2, hL3, hL3_le, hk0_ge, hK_ge, hK_ek0, hK_lo, hK_hi, hBT_exp, hkill⟩ :=
    hText T₀ (le_trans (le_max_left _ _) hT₀)
  have hT₀_pos : 0 < T₀ := by linarith
  have hK_pos : (0 : ℝ) < (midK T₀ : ℝ) := by linarith
  have hsh := shellP_properties hk0_ge hK_ge hK_ek0
  set B_max : ℕ := ⌊Real.exp (Real.exp (midK1 T₀ : ℝ))⌋₊
  set q : ℕ := ⌊200 * (L_2 T₀) ^ 2⌋₊
  have hq_ge1 : 1 ≤ q := Nat.le_floor (by norm_cast; nlinarith)
  have hq_le : (q : ℝ) ≤ 200 * (L_2 T₀) ^ 2 := Nat.floor_le (by positivity)
  have hq_gt : 200 * (L_2 T₀) ^ 2 - 1 < (q : ℝ) := Nat.sub_one_lt_floor _
  have hB_ge2 : 2 ≤ B_max := Nat.le_floor (by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (1 : ℝ) ≤ Real.exp (midK1 T₀ : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
    exact h1.trans (Real.exp_le_exp.mpr h2))
  have hlogB_le : Real.log (B_max : ℝ) ≤ Real.exp (midK1 T₀ : ℝ) := by
    have h1 : (B_max : ℝ) ≤ Real.exp (Real.exp (midK1 T₀ : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    exact (Real.log_le_log (by exact_mod_cast (show 0 < B_max by omega)) h1).trans (by rw [Real.log_exp])
  have hlogB_le_T : Real.log (B_max : ℝ) ≤ Real.log T₀ := by
    have h1 : Real.exp (midK1 T₀ : ℝ) ≤ Real.log (T₀ - 1) := by
      have : (1 : ℝ) ≤ 400 * (L_2 T₀) ^ 2 := by nlinarith
      nlinarith [Real.exp_pos (midK1 T₀ : ℝ)]
    exact (hlogB_le.trans h1).trans (Real.log_le_log (by linarith) (by linarith))
  have hBT : ((B_max ^ (2 * q) : ℕ) : ℝ) ≤ T₀ - 1 := by
    rw [Nat.cast_pow]
    have hB_pos : (0 : ℝ) < (B_max : ℝ) := by exact_mod_cast (show 0 < B_max by omega)
    have h1 : Real.log ((B_max : ℝ) ^ (2 * q)) ≤ Real.log (T₀ - 1) := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      calc 2 * (q : ℝ) * Real.log (B_max : ℝ)
          ≤ (400 * (L_2 T₀) ^ 2) * Real.exp (midK1 T₀ : ℝ) :=
            mul_le_mul (by linarith) hlogB_le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B_max by omega))) (by positivity)
        _ ≤ Real.log (T₀ - 1) := hBT_exp
    exact (Real.log_le_log_iff (pow_pos hB_pos _) (by linarith)).mp h1
  -- Reusable single-polynomial `exp(-200 L₂² + 1)` tail helper
  have hsingle : ∀ (P : Finset ℕ) (a : ℕ → ℝ) (V : ℝ),
      (∀ p ∈ P, Nat.Prime p ∧ p ≤ B_max) → 0 < V →
      4 * (q : ℝ) * (∑ p ∈ P, (a p) ^ 2 / (p : ℝ)) / V ^ 2 ≤ 1 / 3 →
      ((B.filter fun t => V < |primeShellPoly P a t|).card : ℝ) / T₀ ≤
        32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀) * Real.exp (-200 * (L_2 T₀) ^ 2 + 1) := by
    intro P a V hP hV hrat_V
    have heq : B.filter (fun t => V < |primeShellPoly P a t|) =
        B.filter (fun t => V < |dirichletPolyRe P ∅ (fun p => (a p : ℂ)) (fun _ => 0) t|) := by
      ext t; simp [primeShellPoly_eq_dirichletPolyRe (fun p hp => (hP p hp).1.one_le)]
    rw [heq]
    have hs := hsob (fun p hp => (hP p hp).1) (fun _ h => absurd h (Finset.notMem_empty _)) hB_ge2 hq_ge1
      (fun p hp => (hP p hp).2) (fun _ h => absurd h (Finset.notMem_empty _)) (fun p => (a p : ℂ)) (fun _ => 0)
      (by linarith) hV hBT hB hsep
    simp only [Finset.sum_empty, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hs
    set S_v : ℝ := ∑ p ∈ P, (a p) ^ 2 / (p : ℝ)
    have hSv_nn : 0 ≤ S_v := Finset.sum_nonneg fun _ _ => by positivity
    have hfac : (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * S_v ^ q / V ^ (2 * q) ≤ Real.exp (-200 * (L_2 T₀) ^ 2 + 1) := by
      have hfq : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
      calc (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * S_v ^ q / V ^ (2 * q)
          ≤ (4 : ℝ) ^ q * (q : ℝ) ^ q * S_v ^ q / V ^ (2 * q) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfq (by positivity)) (by positivity)) (by positivity)
        _ = (4 * (q : ℝ) * S_v / V ^ 2) ^ q := by rw [div_pow, mul_pow, mul_pow, pow_mul]
        _ ≤ ((1 / 3 : ℝ)) ^ q := pow_le_pow_left₀ (by positivity) hrat_V q
        _ ≤ Real.exp (-(q : ℝ)) := third_pow_le_exp_neg q
        _ ≤ Real.exp (-200 * (L_2 T₀) ^ 2 + 1) := Real.exp_le_exp.mpr (by linarith)
    refine hs.trans ?_
    rw [mul_div_assoc]
    have hlogB_nn : 0 ≤ Real.log (B_max : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B_max by omega))
    have hlogT_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
    have hq_sq : (q : ℝ) ^ 2 + 1 ≤ (200 * (L_2 T₀) ^ 2) ^ 2 + 1 :=
      add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le 2) le_rfl
    have hpref : 32 * (1 + C_mv) * ((q : ℝ) ^ 2 + 1) * (2 * Real.log (B_max : ℝ)) ≤
        32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq_sq (by positivity))
        (by linarith) (by linarith) (by positivity)
    exact mul_le_mul hpref hfac (by positivity) (mul_nonneg (by positivity) (by linarith))
  -- Apply `hsingle` to each `Z_r`, each `W_j`, and `P_low` and union bound!
  have hsub_u : midExtremeBadSet T₀ B ⊆
      (Finset.univ.biUnion fun r : Fin (midK T₀) => B.filter fun t => 100 * (midK T₀ : ℝ) < |midWalkStep T₀ r t|) ∪
      ((Finset.range (midK T₀ + 1)).biUnion fun j => B.filter fun t => 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |midWalkSum T₀ j t|) ∪
      (B.filter fun t => 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |lowPrimePoly T₀ t|) := by
    intro t ht
    simp only [midExtremeBadSet, Finset.mem_filter] at ht
    rcases ht.2 with ⟨r, hr⟩ | ⟨j, hj, hW⟩ | hlo
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨ht.1, hr⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨ht.1, hW⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht.1, hlo⟩)
  set U_bd : ℝ := 32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀) * Real.exp (-200 * (L_2 T₀) ^ 2 + 1)
  have hZr : ∀ r : Fin (midK T₀),
      ((B.filter fun t => 100 * (midK T₀ : ℝ) < |midWalkStep T₀ r t|).card : ℝ) / T₀ ≤ U_bd := fun r => by
    refine hsingle (shellP T₀ r) (shellWeight T₀) (100 * (midK T₀ : ℝ))
      (fun p hp => ⟨(hsh.2.2.1 r p hp).1, (hsh.2.2.1 r p hp).2.1⟩) (by positivity) ?_
    have hv : ∑ p ∈ shellP T₀ r, (shellWeight T₀ p) ^ 2 / (p : ℝ) ≤ 1 := by
      have h1 := (hsh.2.2.2 r).1; unfold shellVar at h1; nlinarith [sq_nonneg (shellSigma T₀)]
    rw [div_le_iff₀ (by positivity)]
    have hK2 : (81 / 100 : ℝ) * (L_2 T₀) ^ 2 ≤ (midK T₀ : ℝ) ^ 2 := by nlinarith
    have h4q : 4 * (q : ℝ) * (∑ p ∈ shellP T₀ r, (shellWeight T₀ p) ^ 2 / (p : ℝ)) ≤ 800 * (L_2 T₀) ^ 2 * 1 :=
      mul_le_mul (by linarith) hv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    nlinarith [hK2, h4q]
  have hWj : ∀ j ∈ Finset.range (midK T₀ + 1),
      ((B.filter fun t => 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |midWalkSum T₀ j t|).card : ℝ) / T₀ ≤ U_bd := fun j _ => by
    set S_j : Finset ℕ := (Finset.univ.filter fun r : Fin (midK T₀) => r.1 < j).biUnion (shellP T₀)
    have hWeq : ∀ t, midWalkSum T₀ j t = primeShellPoly S_j (shellWeight T₀) t := fun t => by
      unfold midWalkSum midWalkStep primeShellPoly S_j
      rw [← Finset.sum_filter, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hsh.1 hne)]
    simp_rw [hWeq]
    refine hsingle S_j (shellWeight T₀) (100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)))
      (fun p hp => by obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hp; exact ⟨(hsh.2.2.1 r p hpr).1, (hsh.2.2.1 r p hpr).2.1⟩)
      (by positivity) ?_
    have hv : ∑ p ∈ S_j, (shellWeight T₀ p) ^ 2 / (p : ℝ) ≤ (midK T₀ : ℝ) := by
      dsimp only [S_j]; rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hsh.1 hne)]
      calc ∑ r ∈ Finset.univ.filter (fun r : Fin (midK T₀) => r.1 < j), ∑ p ∈ shellP T₀ r, (shellWeight T₀ p) ^ 2 / (p : ℝ)
          ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin (midK T₀) => r.1 < j), (1 : ℝ) :=
            Finset.sum_le_sum fun r _ => by have h1 := (hsh.2.2.2 r).1; unfold shellVar at h1; nlinarith [sq_nonneg (shellSigma T₀)]
        _ ≤ (midK T₀ : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    have hVsq : (100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ))) ^ 2 = 10000 * (midK T₀ : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hK_pos.le]; norm_num
    rw [hVsq, div_le_iff₀ (by positivity)]
    have hK2 : (81 / 100 : ℝ) * (L_2 T₀) ^ 2 ≤ (midK T₀ : ℝ) ^ 2 := by nlinarith
    have h4q : 4 * (q : ℝ) * (∑ p ∈ S_j, (shellWeight T₀ p) ^ 2 / (p : ℝ)) ≤ 800 * (L_2 T₀) ^ 2 * (midK T₀ : ℝ) :=
      mul_le_mul (by linarith) hv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    nlinarith [hK_pos, hK2, h4q]
  have hPlow : ((B.filter fun t => 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |lowPrimePoly T₀ t|).card : ℝ) / T₀ ≤ U_bd := by
    refine hsingle (lowPrimes T₀) (fun _ => -1) (100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)))
      (fun p hp => by
        refine ⟨primeSet_prime _ p hp, ?_⟩
        have h1 : p ≤ ⌊Real.exp (Real.exp (midK0 T₀ : ℝ))⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        have h2 : midK0 T₀ ≤ midK1 T₀ := by
          have hk0_le : (midK0 T₀ : ℝ) ≤ 2 * L_3 T₀ := Nat.floor_le (by linarith)
          have hk1_ge : L2Prime T₀ ≤ (midK1 T₀ : ℝ) := Nat.le_ceil _
          unfold L2Prime at hk1_ge; exact_mod_cast (by linarith : (midK0 T₀ : ℝ) ≤ (midK1 T₀ : ℝ))
        exact h1.trans (Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast h2)))))
      (by positivity) ?_
    have hv : ∑ p ∈ lowPrimes T₀, ((-1 : ℝ)) ^ 2 / (p : ℝ) ≤ (midK T₀ : ℝ) := by
      simp only [neg_one_sq]; unfold lowPrimes
      have h1 := sum_inv_prime_le_log_log_add (y := Real.exp (Real.exp (midK0 T₀ : ℝ))) (by
        have : (4 : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) := by
          have hk0_r : (10 : ℝ) ≤ (midK0 T₀ : ℝ) := by exact_mod_cast hk0_ge
          linarith [Real.add_one_le_exp (midK0 T₀ : ℝ)]
        exact Real.exp_le_exp.mpr this)
      rw [Real.log_exp, Real.log_exp] at h1
      have hk0_le : (midK0 T₀ : ℝ) ≤ 2 * L_3 T₀ := Nat.floor_le (by linarith)
      linarith
    have hVsq : (100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ))) ^ 2 = 10000 * (midK T₀ : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hK_pos.le]; norm_num
    rw [hVsq, div_le_iff₀ (by positivity)]
    have hK2 : (81 / 100 : ℝ) * (L_2 T₀) ^ 2 ≤ (midK T₀ : ℝ) ^ 2 := by nlinarith
    have h4q : 4 * (q : ℝ) * (∑ p ∈ lowPrimes T₀, ((-1 : ℝ)) ^ 2 / (p : ℝ)) ≤ 800 * (L_2 T₀) ^ 2 * (midK T₀ : ℝ) :=
      mul_le_mul (by linarith) hv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    nlinarith [hK_pos, hK2, h4q]
  have hcard_u : ((midExtremeBadSet T₀ B).card : ℝ) / T₀ ≤ (2 * (midK T₀ : ℝ) + 2) * U_bd := by
    have h1 : (midExtremeBadSet T₀ B).card ≤
        (∑ r : Fin (midK T₀), (B.filter fun t => 100 * (midK T₀ : ℝ) < |midWalkStep T₀ r t|).card) +
        (∑ j ∈ Finset.range (midK T₀ + 1), (B.filter fun t => 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |midWalkSum T₀ j t|).card) +
        (B.filter fun t => 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |lowPrimePoly T₀ t|).card := by
      calc (midExtremeBadSet T₀ B).card
          ≤ _ := Finset.card_le_card hsub_u
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)) _
    have h1r : ((midExtremeBadSet T₀ B).card : ℝ) / T₀ ≤
        (∑ r : Fin (midK T₀), ((B.filter fun t => 100 * (midK T₀ : ℝ) < |midWalkStep T₀ r t|).card : ℝ) / T₀) +
        (∑ j ∈ Finset.range (midK T₀ + 1), ((B.filter fun t => 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |midWalkSum T₀ j t|).card : ℝ) / T₀) +
        ((B.filter fun t => 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |lowPrimePoly T₀ t|).card : ℝ) / T₀ := by
      have hcast : ((midExtremeBadSet T₀ B).card : ℝ) ≤
          (∑ r : Fin (midK T₀), ((B.filter fun t => 100 * (midK T₀ : ℝ) < |midWalkStep T₀ r t|).card : ℝ)) +
          (∑ j ∈ Finset.range (midK T₀ + 1), ((B.filter fun t => 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |midWalkSum T₀ j t|).card : ℝ)) +
          ((B.filter fun t => 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |lowPrimePoly T₀ t|).card : ℝ) := by exact_mod_cast h1
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hcast hT₀_pos.le
    calc ((midExtremeBadSet T₀ B).card : ℝ) / T₀
        ≤ (∑ _r : Fin (midK T₀), U_bd) + (∑ _j ∈ Finset.range (midK T₀ + 1), U_bd) + U_bd :=
          h1r.trans (add_le_add (add_le_add (Finset.sum_le_sum fun r _ => hZr r) (Finset.sum_le_sum hWj)) hPlow)
      _ = (2 * (midK T₀ : ℝ) + 2) * U_bd := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hU_nn : 0 ≤ U_bd := by
    have hlogT_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
    dsimp only [U_bd]; positivity
  calc ((midExtremeBadSet T₀ B).card : ℝ) / T₀
      ≤ (2 * (midK T₀ : ℝ) + 2) * U_bd := hcard_u
    _ ≤ (2 * L_2 T₀ + 3) * U_bd := mul_le_mul_of_nonneg_right (by linarith) hU_nn
    _ ≤ Real.exp (-100 * (L_2 T₀) ^ 2) := by dsimp only [U_bd]; linarith

/-! ## 2. 1D Gallagher Sobolev Bound for `(realTruncExp R_deg (primeShellPoly P a t))²` -/

/-- **1D Gallagher Sobolev + MV Bound for `realTruncExp` (`mid_window_sobolev_realTruncExp_bound`):**
For ANY `1`-separated `B_pts ⊆ [T₀, 2 T₀]` (`10 ≤ T₀`), `δ ∈ (0, 1]`, and `R_deg ≥ 1`:
`(1 / T₀) ∑_{t ∈ B_pts} (realTruncExp R_deg (primeShellPoly P a t))²` is bounded by
`(4 / δ) * (2 + δ² ∑_{p ∈ P} (a p log p)² / p) * exp (2 shellVar P a) + MV_err`. -/
theorem mid_window_sobolev_realTruncExp_bound {P : Finset ℕ} {B R_deg : ℕ} {T₀ δ : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hB : 1 ≤ B) (hPB : ∀ p ∈ P, p ≤ B)
    (hR : 1 ≤ R_deg) (hT : 10 ≤ T₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (a : ℕ → ℝ) {B_pts : Finset ℝ}
    (hB_sub : ∀ t ∈ B_pts, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t₁ ∈ B_pts, ∀ t₂ ∈ B_pts, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    let M_a : ℝ := ∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)
    let M_d : ℝ := ∑ p ∈ P, |δ * a p * Real.log (p : ℝ)| / Real.sqrt (p : ℝ)
    (1 / T₀) * ∑ t ∈ B_pts, (realTruncExp R_deg (primeShellPoly P a t)) ^ 2 ≤
      (4 / δ) * (2 + δ ^ 2 * ∑ p ∈ P, (a p * Real.log (p : ℝ)) ^ 2 / (p : ℝ)) *
        Real.exp (2 * shellVar P a) +
      (4 / δ) * (2 * (B : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1)) *
        (((R_deg + 1 : ℕ) : ℝ) * (max 1 M_a) ^ R_deg) ^ 2 * (2 + M_d ^ 2) := by
  intro M_a M_d
  have hT₀_pos : 0 < T₀ := by linarith
  let b : ℕ → ℝ := fun p => δ * a p * Real.log (p : ℝ)
  have hP_cont : Continuous (primeShellPoly P a) :=
    continuous_sum_finset P _ fun p _ => continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hre_cont : ∀ m : ℕ, Continuous (fun y => realTruncExp m (primeShellPoly P a y)) := fun m =>
    continuous_sum_finset _ _ fun n _ => (hP_cont.pow n).div_const _
  have hsin_cont : ∀ g : ℕ → ℝ, Continuous (primeShellSinPoly P g) := fun g =>
    continuous_sum_finset P _ fun p _ => continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))
  have hf_deriv : ∀ x : ℝ, HasDerivAt (fun y => realTruncExp R_deg (primeShellPoly P a y))
      (realTruncExp (R_deg - 1) (primeShellPoly P a x) * (-primeShellSinPoly P (fun p => a p * Real.log (p : ℝ)) x)) x := fun x => by
    have hR1 : R_deg - 1 + 1 = R_deg := by omega
    have hd := hasDerivAt_realTruncExp (R_deg - 1) (primeShellPoly P a x)
    rw [hR1] at hd
    exact hd.comp x (hasDerivAt_primeShellPoly P a x)
  have hsob_t : ∀ t : ℝ, (realTruncExp R_deg (primeShellPoly P a t)) ^ 2 ≤
      (1 / δ) * ∫ x in Set.Icc (t - δ / 2) (t + δ / 2),
        (2 * (realTruncExp R_deg (primeShellPoly P a x)) ^ 2 +
          (realTruncExp (R_deg - 1) (primeShellPoly P a x)) ^ 2 * (primeShellSinPoly P b x) ^ 2) := fun t => by
    have hsob := gallagher_short_interval_sobolev_bound.1
      (f := fun y => realTruncExp R_deg (primeShellPoly P a y)) (u := t - δ / 2) (δ := δ) (t := t)
      hδ0 (by linarith) (by linarith) (fun x _ => (hf_deriv x).differentiableAt)
      ((by
        have heq : deriv (fun y => realTruncExp R_deg (primeShellPoly P a y)) =
            fun x => realTruncExp (R_deg - 1) (primeShellPoly P a x) * (-primeShellSinPoly P (fun p => a p * Real.log (p : ℝ)) x) :=
          funext fun x => (hf_deriv x).deriv
        rw [heq]; exact (hre_cont (R_deg - 1)).mul (hsin_cont _).neg : Continuous (deriv fun y => realTruncExp R_deg (primeShellPoly P a y))).continuousOn)
    have hu_add : t - δ / 2 + δ = t + δ / 2 := by ring
    rw [hu_add] at hsob
    have hsin_eq : ∀ x, δ * primeShellSinPoly P (fun p => a p * Real.log (p : ℝ)) x = primeShellSinPoly P b x := fun x => by
      unfold primeShellSinPoly b; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    have hpt : ∀ x : ℝ,
        (1 / δ) * (realTruncExp R_deg (primeShellPoly P a x)) ^ 2 +
          2 * |realTruncExp R_deg (primeShellPoly P a x) * deriv (fun y => realTruncExp R_deg (primeShellPoly P a y)) x| ≤
        (1 / δ) * (2 * (realTruncExp R_deg (primeShellPoly P a x)) ^ 2 +
          (realTruncExp (R_deg - 1) (primeShellPoly P a x)) ^ 2 * (primeShellSinPoly P b x) ^ 2) := fun x => by
      rw [(hf_deriv x).deriv, abs_mul, abs_mul, abs_neg]
      have ham := two_mul_le_add_sq (|realTruncExp R_deg (primeShellPoly P a x)|)
        (|realTruncExp (R_deg - 1) (primeShellPoly P a x)| * |primeShellSinPoly P b x|)
      rw [sq_abs, mul_pow, sq_abs, sq_abs] at ham
      have hrew : 2 * (|realTruncExp R_deg (primeShellPoly P a x)| *
            (|realTruncExp (R_deg - 1) (primeShellPoly P a x)| * |primeShellSinPoly P (fun p => a p * Real.log (p : ℝ)) x|)) =
          (1 / δ) * (2 * (|realTruncExp R_deg (primeShellPoly P a x)| *
            (|realTruncExp (R_deg - 1) (primeShellPoly P a x)| * |primeShellSinPoly P b x|))) := by
        rw [← hsin_eq x, abs_mul, abs_of_pos hδ0]; field_simp [hδ0.ne']
      rw [hrew, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hderiv_cont : Continuous (fun y => realTruncExp R_deg (primeShellPoly P a y) *
        deriv (fun z => realTruncExp R_deg (primeShellPoly P a z)) y) := by
      have heq : (fun y => realTruncExp R_deg (primeShellPoly P a y) *
          deriv (fun z => realTruncExp R_deg (primeShellPoly P a z)) y) =
          fun y => realTruncExp R_deg (primeShellPoly P a y) *
            (realTruncExp (R_deg - 1) (primeShellPoly P a y) * (-primeShellSinPoly P (fun p => a p * Real.log (p : ℝ)) y)) :=
        funext fun y => by rw [(hf_deriv y).deriv]
      rw [heq]; exact (hre_cont R_deg).mul ((hre_cont (R_deg - 1)).mul (hsin_cont _).neg)
    have hcomb : (1 / δ) * (∫ x in (t - δ / 2)..(t + δ / 2), (realTruncExp R_deg (primeShellPoly P a x)) ^ 2) +
          2 * ∫ y in (t - δ / 2)..(t + δ / 2), |realTruncExp R_deg (primeShellPoly P a y) * deriv (fun z => realTruncExp R_deg (primeShellPoly P a z)) y| =
        ∫ x in (t - δ / 2)..(t + δ / 2), ((1 / δ) * (realTruncExp R_deg (primeShellPoly P a x)) ^ 2 +
          2 * |realTruncExp R_deg (primeShellPoly P a x) * deriv (fun z => realTruncExp R_deg (primeShellPoly P a z)) x|) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have h1_c : Continuous (fun x => (1 / δ) * (realTruncExp R_deg (primeShellPoly P a x)) ^ 2) :=
        continuous_const.mul ((hre_cont R_deg).pow 2)
      exact (intervalIntegral.integral_add
        (f := fun x => (1 / δ) * (realTruncExp R_deg (primeShellPoly P a x)) ^ 2)
        (g := fun x => 2 * |realTruncExp R_deg (primeShellPoly P a x) * deriv (fun z => realTruncExp R_deg (primeShellPoly P a z)) x|)
        (h1_c.intervalIntegrable _ _)
        ((continuous_const.mul hderiv_cont.abs).intervalIntegrable _ _)).symm
    have hle_int : ∫ x in (t - δ / 2)..(t + δ / 2),
          ((1 / δ) * (realTruncExp R_deg (primeShellPoly P a x)) ^ 2 +
            2 * |realTruncExp R_deg (primeShellPoly P a x) * deriv (fun z => realTruncExp R_deg (primeShellPoly P a z)) x|) ≤
        (1 / δ) * ∫ x in Set.Icc (t - δ / 2) (t + δ / 2),
          (2 * (realTruncExp R_deg (primeShellPoly P a x)) ^ 2 +
            (realTruncExp (R_deg - 1) (primeShellPoly P a x)) ^ 2 * (primeShellSinPoly P b x) ^ 2) := by
      rw [← integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have h1_c : Continuous (fun x => (1 / δ) * (realTruncExp R_deg (primeShellPoly P a x)) ^ 2) :=
        continuous_const.mul ((hre_cont R_deg).pow 2)
      have h2_c : Continuous (fun x => (1 / δ) * (2 * (realTruncExp R_deg (primeShellPoly P a x)) ^ 2 +
          (realTruncExp (R_deg - 1) (primeShellPoly P a x)) ^ 2 * (primeShellSinPoly P b x) ^ 2)) :=
        continuous_const.mul ((continuous_const.mul ((hre_cont R_deg).pow 2)).add (((hre_cont (R_deg - 1)).pow 2).mul ((hsin_cont b).pow 2)))
      exact intervalIntegral.integral_mono_on (by linarith)
        ((h1_c.add (continuous_const.mul hderiv_cont.abs)).intervalIntegrable _ _)
        (h2_c.intervalIntegrable _ _)
        (fun x _ => hpt x)
    exact hsob.trans (hcomb ▸ hle_int)
  -- Sum over disjoint `[t - δ/2, t + δ/2]` covered by `[T₀ - 1, 2(T₀ - 1)] ∪ [T₀ + 1, 2(T₀ + 1)]`
  let H : ℝ → ℝ := fun x => 2 * (realTruncExp R_deg (primeShellPoly P a x)) ^ 2 +
      (realTruncExp (R_deg - 1) (primeShellPoly P a x)) ^ 2 * (primeShellSinPoly P b x) ^ 2
  have hH_cont : Continuous H :=
    (continuous_const.mul ((hre_cont R_deg).pow 2)).add (((hre_cont (R_deg - 1)).pow 2).mul ((hsin_cont b).pow 2))
  have hH_nn : ∀ x, 0 ≤ H x := fun x => add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hdisj : Set.PairwiseDisjoint (B_pts : Set ℝ) (fun t => Set.Ioo (t - δ / 2) (t + δ / 2)) := by
    intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
    have h1 := hsep t₁ ht₁ t₂ ht₂ hne
    rcases le_or_gt t₁ t₂ with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at h1; linarith [hx1.2, hx2.1]
    · rw [abs_of_pos (by linarith)] at h1; linarith [hx2.2, hx1.1]
  have hsum_H : (1 / T₀) * ∑ t ∈ B_pts, (realTruncExp R_deg (primeShellPoly P a t)) ^ 2 ≤
      (1 / δ) * ((1 / T₀) * (∫ x in Set.Icc (T₀ - 1) (2 * (T₀ - 1)), H x) +
                 (1 / T₀) * (∫ x in Set.Icc (T₀ + 1) (2 * (T₀ + 1)), H x)) := by
    have hbiU_sub : (⋃ t ∈ B_pts, Set.Ioo (t - δ / 2) (t + δ / 2)) ⊆ Set.Icc (T₀ - 1) (2 * T₀ + 1) := by
      intro x hx; obtain ⟨t, ht, hxI⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨by linarith [(hB_sub t ht).1, hxI.1], by linarith [(hB_sub t ht).2, hxI.2]⟩
    have hcov2 : Set.Icc (T₀ - 1) (2 * T₀ + 1) ⊆ Set.Icc (T₀ - 1) (2 * (T₀ - 1)) ∪ Set.Icc (T₀ + 1) (2 * (T₀ + 1)) := by
      intro x hx; by_cases h : x ≤ 2 * (T₀ - 1)
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨by linarith, by linarith [hx.2]⟩
    have h1 : ∑ t ∈ B_pts, ∫ x in Set.Icc (t - δ / 2) (t + δ / 2), H x ≤
        (∫ x in Set.Icc (T₀ - 1) (2 * (T₀ - 1)), H x) + (∫ x in Set.Icc (T₀ + 1) (2 * (T₀ + 1)), H x) := by
      have hio : ∀ t : ℝ, ∫ x in Set.Icc (t - δ / 2) (t + δ / 2), H x = ∫ x in Set.Ioo (t - δ / 2) (t + δ / 2), H x := fun t => by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      simp_rw [hio]
      rw [← integral_biUnion_finset B_pts (fun _ _ => measurableSet_Ioo) hdisj
        (fun t _ => hH_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)]
      set A₁ := Set.Icc (T₀ - 1) (2 * (T₀ - 1))
      set A₂ := Set.Icc (T₀ + 1) (2 * (T₀ + 1))
      have h1_int : IntegrableOn H A₁ := hH_cont.continuousOn.integrableOn_Icc
      have h2_int : IntegrableOn H A₂ := hH_cont.continuousOn.integrableOn_Icc
      calc ∫ x in ⋃ t ∈ B_pts, Set.Ioo (t - δ / 2) (t + δ / 2), H x
          ≤ ∫ x in A₁ ∪ A₂, H x :=
            setIntegral_mono_set (h1_int.union h2_int) (ae_of_all _ hH_nn) (Filter.Eventually.of_forall (hbiU_sub.trans hcov2))
        _ = (∫ x in A₁, H x) + (∫ x in A₂ \ A₁, H x) := by
            rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right
              (measurableSet_Icc.diff measurableSet_Icc) h1_int (h2_int.mono_set Set.sdiff_subset)]
        _ ≤ (∫ x in A₁, H x) + (∫ x in A₂, H x) :=
            add_le_add le_rfl (setIntegral_mono_set h2_int (ae_of_all _ hH_nn) (Filter.Eventually.of_forall Set.sdiff_subset))
    have h2 : ∑ t ∈ B_pts, (realTruncExp R_deg (primeShellPoly P a t)) ^ 2 ≤ (1 / δ) * ∑ t ∈ B_pts, ∫ x in Set.Icc (t - δ / 2) (t + δ / 2), H x := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ => hsob_t t
    calc (1 / T₀) * ∑ t ∈ B_pts, (realTruncExp R_deg (primeShellPoly P a t)) ^ 2
        ≤ (1 / T₀) * ((1 / δ) * ((∫ x in Set.Icc (T₀ - 1) (2 * (T₀ - 1)), H x) + (∫ x in Set.Icc (T₀ + 1) (2 * (T₀ + 1)), H x))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) (by positivity)
      _ = _ := by ring
  -- Bound each `[T', 2 T']` via `mv_truncExp_sin_sobolev_bound` (for `R_deg` with `c0=2, b=0` and `R_deg-1` with `c0=0, b=b`)
  have hwin : ∀ T' : ℝ, T₀ - 1 ≤ T' → T' ≤ T₀ + 1 →
      (1 / T₀) * (∫ x in Set.Icc T' (2 * T'), H x) ≤
        2 * ((2 + δ ^ 2 * ∑ p ∈ P, (a p * Real.log (p : ℝ)) ^ 2 / (p : ℝ)) * Real.exp (2 * shellVar P a) +
          (2 * (B : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1)) * (((R_deg + 1 : ℕ) : ℝ) * (max 1 M_a) ^ R_deg) ^ 2 * (2 + M_d ^ 2)) := fun T' hT'1 hT'2 => by
    have hT'pos : 0 < T' := by linarith
    have hm1 := mv_truncExp_sin_sobolev_bound (R := R_deg) hP hB hPB hT'pos (by norm_num : (0 : ℝ) ≤ 2) a (fun _ => 0)
    have hm2 := mv_truncExp_sin_sobolev_bound (R := R_deg - 1) hP hB hPB hT'pos le_rfl a b
    have hVb : ∑ p ∈ P, (b p) ^ 2 / (p : ℝ) = δ ^ 2 * ∑ p ∈ P, (a p * Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by dsimp only [b]; ring
    have hsin0 : ∀ x, primeShellSinPoly P (fun _ => 0) x = 0 := fun x => by unfold primeShellSinPoly; simp
    simp only [hsin0, zero_pow two_ne_zero, add_zero, zero_div, Finset.sum_const_zero, abs_zero, zero_add] at hm1 hm2
    rw [hVb] at hm2
    have hB_mon : (B : ℝ) ^ (2 * (R_deg - 1) + 2) ≤ (B : ℝ) ^ (2 * R_deg + 2) := pow_le_pow_right₀ (by exact_mod_cast hB) (by omega)
    have hR_mon : (((R_deg - 1 + 1 : ℕ) : ℝ) * (max 1 M_a) ^ (R_deg - 1)) ^ 2 ≤
        (((R_deg + 1 : ℕ) : ℝ) * (max 1 M_a) ^ R_deg) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul (by exact_mod_cast (show R_deg - 1 + 1 ≤ R_deg + 1 by omega))
        (pow_le_pow_right₀ (le_max_left _ _) (by omega)) (by positivity) (by positivity)) 2
    have hT_div : 2 * (B : ℝ) ^ (2 * R_deg + 2) / T' ≤ 2 * (B : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hT'1
    have hT_div2 : 2 * (B : ℝ) ^ (2 * (R_deg - 1) + 2) / T' ≤ 2 * (B : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB_mon (by norm_num)) hT'pos.le).trans hT_div
    have hsplit : (1 / T') * ∫ x in Set.Icc T' (2 * T'), H x =
        (1 / T') * (∫ x in T'..(2 * T'), (realTruncExp R_deg (primeShellPoly P a x)) ^ 2 * 2) +
        (1 / T') * (∫ x in T'..(2 * T'), (realTruncExp (R_deg - 1) (primeShellPoly P a x)) ^ 2 * (primeShellSinPoly P b x) ^ 2) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have h1 : ∀ x, H x = (realTruncExp R_deg (primeShellPoly P a x)) ^ 2 * 2 +
          (realTruncExp (R_deg - 1) (primeShellPoly P a x)) ^ 2 * (primeShellSinPoly P b x) ^ 2 := fun x => by dsimp only [H]; ring
      simp_rw [h1]
      rw [intervalIntegral.integral_add
        (f := fun x => (realTruncExp R_deg (primeShellPoly P a x)) ^ 2 * 2)
        (g := fun x => (realTruncExp (R_deg - 1) (primeShellPoly P a x)) ^ 2 * (primeShellSinPoly P b x) ^ 2)
        (((hre_cont R_deg).pow 2 |>.mul continuous_const).intervalIntegrable _ _)
        ((((hre_cont (R_deg - 1)).pow 2).mul ((hsin_cont b).pow 2)).intervalIntegrable _ _)]; ring
    have hbd_T' : (1 / T') * ∫ x in Set.Icc T' (2 * T'), H x ≤
        (2 + δ ^ 2 * ∑ p ∈ P, (a p * Real.log (p : ℝ)) ^ 2 / (p : ℝ)) * Real.exp (2 * shellVar P a) +
        (2 * (B : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1)) * (((R_deg + 1 : ℕ) : ℝ) * (max 1 M_a) ^ R_deg) ^ 2 * (2 + M_d ^ 2) := by
      rw [hsplit]
      have h1 : (2 * (B : ℝ) ^ (2 * R_deg + 2) / T') * (((R_deg + 1 : ℕ) : ℝ) * (max 1 M_a) ^ R_deg) ^ 2 * 2 ≤
          (2 * (B : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1)) * (((R_deg + 1 : ℕ) : ℝ) * (max 1 M_a) ^ R_deg) ^ 2 * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT_div (sq_nonneg _)) (by norm_num)
      have h2 : (2 * (B : ℝ) ^ (2 * (R_deg - 1) + 2) / T') * (((R_deg - 1 + 1 : ℕ) : ℝ) * (max 1 M_a) ^ (R_deg - 1)) ^ 2 * M_d ^ 2 ≤
          (2 * (B : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1)) * (((R_deg + 1 : ℕ) : ℝ) * (max 1 M_a) ^ R_deg) ^ 2 * M_d ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hT_div2 hR_mon (sq_nonneg _) (div_nonneg (by positivity) (by linarith))) (sq_nonneg _)
      linarith
    have hratio : T' / T₀ ≤ 2 := (div_le_iff₀ hT₀_pos).mpr (by linarith)
    calc (1 / T₀) * ∫ x in Set.Icc T' (2 * T'), H x
        = (T' / T₀) * ((1 / T') * ∫ x in Set.Icc T' (2 * T'), H x) := by field_simp [hT₀_pos.ne', hT'pos.ne']
      _ ≤ 2 * _ := mul_le_mul hratio hbd_T' (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun x _ => hH_nn x)) (by norm_num)
  calc (1 / T₀) * ∑ t ∈ B_pts, (realTruncExp R_deg (primeShellPoly P a t)) ^ 2
      ≤ (1 / δ) * ((1 / T₀) * (∫ x in Set.Icc (T₀ - 1) (2 * (T₀ - 1)), H x) +
                   (1 / T₀) * (∫ x in Set.Icc (T₀ + 1) (2 * (T₀ + 1)), H x)) := hsum_H
    _ ≤ (1 / δ) * (2 * _ + 2 * _) := mul_le_mul_of_nonneg_left (add_le_add (hwin (T₀ - 1) le_rfl (by linarith)) (hwin (T₀ + 1) (by linarith) le_rfl)) (by positivity)
    _ = _ := by ring


end

/-- Concrete non-vacuity witness for `MidWindowBadEvents`. -/
example : ∃ T_ext : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_ext :=
  let ⟨T_ext, hT, _⟩ := mid_window_extreme_events_card_le; ⟨T_ext, hT⟩

end BallotBessel.OmniSqrt2
