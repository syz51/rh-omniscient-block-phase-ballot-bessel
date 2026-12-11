/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MidWindowBadSplit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Slab-Local Bad-Residual Cardinality & Exponential Tilt

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero `HardGap`):
Proves the per-slab bad-event cardinality bound (`bad_event_s_extreme_card_le`) and exponential-tilt
bound (`bad_event_s_res_tilt_le`), feeding `MidWindowBadVanish.mid_window_bad_R_and_Q_vanish`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open MicroWindow.SeamC
  (primeSet primeIoc primeSet_prime primeIoc_prime c_primeSq b_delta)

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma primeShellPoly_eq_dirichletPolyRe_bv {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p)
    (a : ℕ → ℝ) (t : ℝ) :
    primeShellPoly P a t = dirichletPolyRe P ∅ (fun p => (a p : ℂ)) (fun _ => 0) t := by
  unfold primeShellPoly dirichletPolyRe
  simp only [Finset.sum_empty, add_zero, Complex.re_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p hp)
  have hcpow : ((p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re =
      Real.cos (t * Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hP p hp))
    rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le,
      show ((Real.log (p : ℝ) : ℂ) * -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ((-((1 / 2 : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) + ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have h1 : Real.exp (-((1 / 2 : ℝ) * Real.log (p : ℝ))) = (Real.sqrt (p : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos]; congr 1; ring
    rw [h1]; ring
  rw [Complex.re_ofReal_mul, hcpow]; ring

private lemma bfhSqHighCut_eq_dirichletPolyRe_bv (T₀ s t : ℝ) :
    bfhSqHighCut T₀ s t =
      dirichletPolyRe ∅ (primeIoc (bfhSqCut T₀) (Real.sqrt (bfhCutoff T₀ s)))
        (fun _ => 0) (c_primeSq (bfhCutoff T₀ s) (Real.exp (-s))) t := by
  unfold bfhSqHighCut dirichletPolyRe; simp

private lemma third_pow_le_exp_neg_bv (q : ℕ) : ((1 / 3 : ℝ)) ^ q ≤ Real.exp (-(q : ℝ)) := by
  rw [show (-(q : ℝ)) = (q : ℝ) * (-1 : ℝ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])) q

set_option maxHeartbeats 800000 in
/-- At fixed `(j, s)` (`s ∈ I_j`), the local extreme set `{|R_{s,j}| > 100 K^{3/2} ∨ |Q_high| > 1}`
has cardinality ratio `≤ exp (-100 (L₂ T₀)²)` via two calls to `sobolev_dirichlet_poly_card_tail`. -/
theorem bad_event_s_extreme_card_le {C_mv : ℝ} (hCmv : 0 < C_mv)
    (hsob : ∀ {P₁ P₂ : Finset ℕ}, (∀ p ∈ P₁, Nat.Prime p) → (∀ p ∈ P₂, Nat.Prime p) →
      ∀ {B q : ℕ}, 2 ≤ B → 1 ≤ q → (∀ p ∈ P₁, p ≤ B) → (∀ p ∈ P₂, p ≤ B) →
      ∀ (c₁ c₂ : ℕ → ℂ) {T V : ℝ}, 10 ≤ T → 0 < V → ((B ^ (2 * q) : ℕ) : ℝ) ≤ T - 1 →
      ∀ {B_pts : Finset ℝ}, (∀ t ∈ B_pts, T ≤ t ∧ t ≤ 2 * T) →
      (∀ t₁ ∈ B_pts, ∀ t₂ ∈ B_pts, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (((B_pts.filter fun t => V < |dirichletPolyRe P₁ P₂ c₁ c₂ t|).card : ℝ) / T) ≤
        32 * (1 + C_mv) * ((q : ℝ) ^ 2 + 1) * (2 * Real.log (B : ℝ)) *
          ((4 : ℝ) ^ q * (Nat.factorial q : ℝ) *
            ((∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + ∑ p ∈ P₂, ‖c₂ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) / V ^ (2 * q))
    {T₀ s : ℝ} {j : ℕ} {B' : Finset ℝ}
    (hT10 : 10 ≤ T₀) (hL2 : 10 ^ 8 ≤ L_2 T₀) (hk0 : 10 ≤ midK0 T₀) (hK : 10 ^ 7 ≤ midK T₀)
    (hK_ek0 : (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000)
    (hK_lo : (9 / 10 : ℝ) * L_2 T₀ ≤ (midK T₀ : ℝ))
    (hj : j < midK T₀)
    (hs_lo : ((midK0 T₀ + j : ℕ) : ℝ) ≤ s) (hs_hi : s ≤ ((midK0 T₀ + j + 1 : ℕ) : ℝ))
    (hs_gap : 2 ≤ L_2 T₀ - s + 1)
    (hcut_e4 : Real.exp 4 ≤ bfhSqCut T₀) (hcut_sq : bfhSqCut T₀ ≤ Real.sqrt (bfhCutoff T₀ s))
    (hlam1 : 1 ≤ Real.exp (-s) * Real.log (bfhCutoff T₀ s))
    (hBT_cut : ((⌊bfhCutoff T₀ s⌋₊ ^ (2 * ⌊200 * (L_2 T₀) ^ 2⌋₊) : ℕ) : ℝ) ≤ T₀ - 1)
    (hlog_cut : Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ) ≤ Real.log T₀)
    (hQ_small : 4 * (200 * (L_2 T₀) ^ 2) * (100 / bfhSqCut T₀) ≤ 1 / 3)
    (hpref_kill : 2 * (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) *
      Real.exp (-200 * (L_2 T₀) ^ 2 + 1) ≤ Real.exp (-100 * (L_2 T₀) ^ 2))
    (hB'_sub : ∀ t ∈ B', T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hB'_sep : ∀ t₁ ∈ B', ∀ t₂ ∈ B', t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    let B_ext_s := B'.filter fun t =>
      100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |bfhPrimeRes T₀ s j t| ∨ 1 < |bfhSqHighCut T₀ s t|
    (B_ext_s.card : ℝ) / T₀ ≤ Real.exp (-100 * (L_2 T₀) ^ 2) := by
  intro B_ext_s
  set q : ℕ := ⌊200 * (L_2 T₀) ^ 2⌋₊
  set B_cut : ℕ := ⌊bfhCutoff T₀ s⌋₊
  have hT₀_pos : 0 < T₀ := by linarith
  have hL2_pos : 0 < L_2 T₀ := by linarith
  have hq_ge : 1 ≤ q := Nat.le_floor (by push_cast; nlinarith)
  have hq_le : (q : ℝ) ≤ 200 * (L_2 T₀) ^ 2 := Nat.floor_le (by positivity)
  have hq_gt : 200 * (L_2 T₀) ^ 2 - 1 ≤ (q : ℝ) := by linarith [Nat.lt_floor_add_one (200 * (L_2 T₀) ^ 2)]
  have hx_ge4 : 4 ≤ bfhCutoff T₀ s := by
    have hC4 : (4 : ℝ) ≤ bfhSqCut T₀ := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hcut_e4
    have h2 : (4 : ℝ) ^ 2 ≤ (Real.sqrt (bfhCutoff T₀ s)) ^ 2 := pow_le_pow_left₀ (by norm_num) (hC4.trans hcut_sq) 2
    rw [Real.sq_sqrt (by unfold bfhCutoff; positivity)] at h2; linarith
  have hBcut_ge2 : 2 ≤ B_cut := Nat.le_floor (by push_cast; linarith)
  have hK_pos : (0 : ℝ) < (midK T₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_ge7 : (10 ^ 7 : ℝ) ≤ (midK T₀ : ℝ) := by exact_mod_cast hK
  have hfac_q : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
  have hlogB_nn : 0 ≤ Real.log (B_cut : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B_cut))
  have hlogT_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
  have hcut_pos : 0 < bfhSqCut T₀ := lt_of_lt_of_le (Real.exp_pos 4) hcut_e4
  -- 1. Bound `B_R_ext = {|bfhPrimeRes| > 100 K^{3/2}}`
  have hR_var := (bfh_res_variance_and_cov_bounds hk0 hK hK_ek0 hj hs_lo hs_hi hs_gap).1
  set V_R : ℝ := 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ))
  have hVR_pos : 0 < V_R := by dsimp only [V_R]; positivity
  have hVR_sq : V_R ^ 2 = 10000 * (midK T₀ : ℝ) ^ 3 := by
    dsimp only [V_R]; rw [mul_pow, ← Real.rpow_natCast ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul hK_pos.le]; norm_num
  have hR_card : ((B'.filter fun t => V_R < |bfhPrimeRes T₀ s j t|).card : ℝ) / T₀ ≤
      (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) *
        Real.exp (-200 * (L_2 T₀) ^ 2 + 1) := by
    have hfilt_eq : (B'.filter fun t => V_R < |bfhPrimeRes T₀ s j t|) =
        B'.filter fun t => V_R < |dirichletPolyRe (primeSet (bfhCutoff T₀ s)) ∅
          (fun p => (bfhResCoeff T₀ s j p : ℂ)) (fun _ => 0) t| := by
      refine Finset.filter_congr fun t _ => ?_
      unfold bfhPrimeRes
      rw [primeShellPoly_eq_dirichletPolyRe_bv (fun p hp => (primeSet_prime _ p hp).one_le)]
    rw [hfilt_eq]
    have htail := hsob (primeSet_prime (bfhCutoff T₀ s)) (fun _ h => absurd h (Finset.notMem_empty _))
      hBcut_ge2 hq_ge (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (fun _ h => absurd h (Finset.notMem_empty _))
      (fun p => (bfhResCoeff T₀ s j p : ℂ)) (fun _ => 0) hT10 hVR_pos hBT_cut hB'_sub hB'_sep
    have hvar_eq : (∑ p ∈ primeSet (bfhCutoff T₀ s), ‖(bfhResCoeff T₀ s j p : ℂ)‖ ^ 2 / (p : ℝ)) +
        ∑ p ∈ (∅ : Finset ℕ), ‖(0 : ℂ)‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 20000 := by
      simp only [Finset.sum_empty, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact hR_var
    have hratio : 4 * (q : ℝ) * 20000 / V_R ^ 2 ≤ 1 / 3 := by
      rw [hVR_sq, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hK3 : (7 / 10 : ℝ) * (L_2 T₀) ^ 3 ≤ (midK T₀ : ℝ) ^ 3 := by
        have h1 : ((9 / 10 : ℝ) * L_2 T₀) ^ 3 ≤ (midK T₀ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hK_lo 3
        nlinarith [pow_pos hL2_pos 3]
      nlinarith [pow_pos hL2_pos 2]
    have hpow_le : (4 : ℝ) ^ q * (Nat.factorial q : ℝ) *
          ((∑ p ∈ primeSet (bfhCutoff T₀ s), ‖(bfhResCoeff T₀ s j p : ℂ)‖ ^ 2 / (p : ℝ)) +
            ∑ p ∈ (∅ : Finset ℕ), ‖(0 : ℂ)‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q / V_R ^ (2 * q) ≤
        Real.exp (-200 * (L_2 T₀) ^ 2 + 1) := by
      calc (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * _ ^ q / V_R ^ (2 * q)
          ≤ (4 : ℝ) ^ q * (q : ℝ) ^ q * (20000 : ℝ) ^ q / (V_R ^ 2) ^ q := by
              rw [pow_mul]
              exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hfac_q (by positivity))
                (pow_le_pow_left₀ (by positivity) hvar_eq q) (by positivity) (by positivity)) (by positivity)
        _ = (4 * (q : ℝ) * 20000 / V_R ^ 2) ^ q := by rw [← mul_pow, ← mul_pow, ← div_pow]
        _ ≤ ((1 / 3 : ℝ)) ^ q := pow_le_pow_left₀ (by positivity) hratio q
        _ ≤ Real.exp (-(q : ℝ)) := third_pow_le_exp_neg_bv q
        _ ≤ Real.exp (-200 * (L_2 T₀) ^ 2 + 1) := Real.exp_le_exp.mpr (by linarith)
    refine htail.trans ?_
    rw [mul_div_assoc]
    have hpref : 32 * (1 + C_mv) * ((q : ℝ) ^ 2 + 1) * (2 * Real.log (B_cut : ℝ)) ≤
        32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le 2) le_rfl)
        (by positivity)) (by linarith) (by positivity) (by positivity)
    exact mul_le_mul hpref hpow_le (by positivity) (by positivity)
  -- 2. Bound `B_Q_ext = {|bfhSqHighCut| > 1}`
  have hL3_pos : 0 < L_3 T₀ := Real.log_pos (by linarith)
  have hQ_var := (bfh_Q_sq_cut_split_and_bounds hL3_pos hcut_e4 hcut_sq hlam1 0).2.2
  have hQ_card : ((B'.filter fun t => 1 < |bfhSqHighCut T₀ s t|).card : ℝ) / T₀ ≤
      (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) *
        Real.exp (-200 * (L_2 T₀) ^ 2 + 1) := by
    have hfilt_eq : (B'.filter fun t => 1 < |bfhSqHighCut T₀ s t|) =
        B'.filter fun t => 1 < |dirichletPolyRe ∅ (primeIoc (bfhSqCut T₀) (Real.sqrt (bfhCutoff T₀ s)))
          (fun _ => 0) (c_primeSq (bfhCutoff T₀ s) (Real.exp (-s))) t| := by
      refine Finset.filter_congr fun t _ => by rw [bfhSqHighCut_eq_dirichletPolyRe_bv]
    rw [hfilt_eq]
    have hPB2 : ∀ p ∈ primeIoc (bfhSqCut T₀) (Real.sqrt (bfhCutoff T₀ s)), p ≤ B_cut := fun p hp => by
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      exact h1.trans (Nat.floor_mono (by rw [Real.sqrt_le_left (by linarith)]; nlinarith))
    have htail := hsob (fun _ h => absurd h (Finset.notMem_empty _)) (primeIoc_prime _ _)
      hBcut_ge2 hq_ge (fun _ h => absurd h (Finset.notMem_empty _)) hPB2
      (fun _ => 0) (c_primeSq (bfhCutoff T₀ s) (Real.exp (-s))) hT10 zero_lt_one hBT_cut hB'_sub hB'_sep
    have hvar_eq : (∑ p ∈ (∅ : Finset ℕ), ‖(0 : ℂ)‖ ^ 2 / (p : ℝ)) +
        ∑ p ∈ primeIoc (bfhSqCut T₀) (Real.sqrt (bfhCutoff T₀ s)),
          ‖c_primeSq (bfhCutoff T₀ s) (Real.exp (-s)) p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 100 / bfhSqCut T₀ := by
      simp only [Finset.sum_empty, zero_add]; exact hQ_var
    have hpow_le : (4 : ℝ) ^ q * (Nat.factorial q : ℝ) *
          ((∑ p ∈ (∅ : Finset ℕ), ‖(0 : ℂ)‖ ^ 2 / (p : ℝ)) +
            ∑ p ∈ primeIoc (bfhSqCut T₀) (Real.sqrt (bfhCutoff T₀ s)),
              ‖c_primeSq (bfhCutoff T₀ s) (Real.exp (-s)) p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q / (1 : ℝ) ^ (2 * q) ≤
        Real.exp (-200 * (L_2 T₀) ^ 2 + 1) := by
      rw [one_pow, div_one]
      calc (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * _ ^ q
          ≤ (4 : ℝ) ^ q * (q : ℝ) ^ q * (100 / bfhSqCut T₀) ^ q :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfac_q (by positivity))
                (pow_le_pow_left₀ (by positivity) hvar_eq q) (by positivity) (by positivity)
        _ = (4 * (q : ℝ) * (100 / bfhSqCut T₀)) ^ q := by rw [mul_pow, mul_pow]
        _ ≤ ((1 / 3 : ℝ)) ^ q := pow_le_pow_left₀ (by positivity)
              ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by norm_num))
                (by have := lt_of_lt_of_le (Real.exp_pos 4) hcut_e4; positivity)).trans hQ_small) q
        _ ≤ Real.exp (-(q : ℝ)) := third_pow_le_exp_neg_bv q
        _ ≤ Real.exp (-200 * (L_2 T₀) ^ 2 + 1) := Real.exp_le_exp.mpr (by linarith)
    refine htail.trans ?_
    rw [mul_div_assoc]
    have hpref : 32 * (1 + C_mv) * ((q : ℝ) ^ 2 + 1) * (2 * Real.log (B_cut : ℝ)) ≤
        32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le 2) le_rfl)
        (by positivity)) (by linarith) (by positivity) (by positivity)
    exact mul_le_mul hpref hpow_le (by positivity) (by positivity)
  have hsub : B_ext_s ⊆ (B'.filter fun t => V_R < |bfhPrimeRes T₀ s j t|) ∪ (B'.filter fun t => 1 < |bfhSqHighCut T₀ s t|) := by
    intro t ht; simp only [B_ext_s, Finset.mem_union, Finset.mem_filter] at ht ⊢
    rcases ht.2 with h1 | h2
    · exact Or.inl ⟨ht.1, h1⟩
    · exact Or.inr ⟨ht.1, h2⟩
  have hcard_le : (B_ext_s.card : ℝ) ≤
      ((B'.filter fun t => V_R < |bfhPrimeRes T₀ s j t|).card : ℝ) +
      ((B'.filter fun t => 1 < |bfhSqHighCut T₀ s t|).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc (B_ext_s.card : ℝ) / T₀
      ≤ ((B'.filter fun t => V_R < |bfhPrimeRes T₀ s j t|).card : ℝ) / T₀ +
        ((B'.filter fun t => 1 < |bfhSqHighCut T₀ s t|).card : ℝ) / T₀ := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hcard_le hT₀_pos.le
    _ ≤ 2 * (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) *
          Real.exp (-200 * (L_2 T₀) ^ 2 + 1) := by linarith
    _ ≤ Real.exp (-100 * (L_2 T₀) ^ 2) := hpref_kill

private lemma bfh_walk_log_term_le {T₀ s : ℝ} {j : ℕ}
    (hs_lo : ((midK0 T₀ + j : ℕ) : ℝ) ≤ s) {p : ℕ} (hp : p ∈ primeSet (bfhCutoff T₀ s)) :
    (Real.exp (-s)) ^ 2 * ((bfhWalkCoeff T₀ j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ)) ≤
      (bfhWalkCoeff T₀ j p) ^ 2 / (p : ℝ) := by
  by_cases hw : bfhWalkCoeff T₀ j p = 0
  · rw [hw]; simp
  · have hpr := primeSet_prime _ p hp
    have hp_le_exp : (p : ℝ) ≤ Real.exp (Real.exp (((midK0 T₀ + j : ℕ) : ℝ))) := by
      unfold bfhWalkCoeff at hw
      by_cases hlo : p ∈ lowPrimes T₀
      · have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hlo).1).2
        exact ((Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.exp_pos _).le)).trans
          (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_add_right (midK0 T₀) j)))
      · simp only [hlo, ↓reduceIte] at hw
        have hex : ∃ r : Fin (midK T₀), r.1 < j ∧ p ∈ shellP T₀ r := by
          by_contra hnot; simp [hnot] at hw
        obtain ⟨r, hrj, hpr_sh⟩ := hex
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpr_sh).1).2
        exact ((Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.exp_pos _).le)).trans
          (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : midK0 T₀ + r.1 + 1 ≤ midK0 T₀ + j))))
    have hlogp_le : Real.log (p : ℝ) ≤ Real.exp s := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le_exp
      rw [Real.log_exp] at h1; exact h1.trans (Real.exp_le_exp.mpr hs_lo)
    have hprod_le1 : Real.exp (-s) * Real.log (p : ℝ) ≤ 1 := by
      calc Real.exp (-s) * Real.log (p : ℝ) ≤ Real.exp (-s) * Real.exp s :=
            mul_le_mul_of_nonneg_left hlogp_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsq_le1 : (Real.exp (-s)) ^ 2 * (Real.log (p : ℝ)) ^ 2 ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (by exact_mod_cast hpr.one_le))) hprod_le1
    calc (Real.exp (-s)) ^ 2 * ((bfhWalkCoeff T₀ j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ))
        = ((Real.exp (-s)) ^ 2 * (Real.log (p : ℝ)) ^ 2) * ((bfhWalkCoeff T₀ j p) ^ 2 / (p : ℝ)) := by ring
      _ ≤ 1 * ((bfhWalkCoeff T₀ j p) ^ 2 / (p : ℝ)) := mul_le_mul_of_nonneg_right hsq_le1 (by positivity)
      _ = _ := one_mul _

set_option maxHeartbeats 1600000 in
/-- At fixed `(j, s)`, the tilted residual-tail event `B_R_s` (`midResCut < R_{s,j} ≤ 100 K^{3/2}`,
`|Q_high| ≤ 1`, `t ∉ midExtremeBadSet`) is crushed to `≤ exp (-5000 L₃ T₀)` with exact `e^s` cancellation. -/
theorem bad_event_s_res_tilt_le {C_U T₀ s : ℝ} {j : ℕ} {B_R_s : Finset ℝ}
    (_hCU : 0 < C_U) (hT10 : 10 ≤ T₀) (hL2 : 10 ^ 8 ≤ L_2 T₀) (hL3 : 100 ≤ L_3 T₀)
    (hk0 : 10 ≤ midK0 T₀) (hK : 10 ^ 7 ≤ midK T₀)
    (hK_ek0 : (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000)
    (_hK_le_L2 : (midK T₀ : ℝ) ≤ L_2 T₀)
    (hj : j < midK T₀)
    (hs_lo : ((midK0 T₀ + j : ℕ) : ℝ) ≤ s) (hs_hi : s ≤ ((midK0 T₀ + j + 1 : ℕ) : ℝ))
    (hs_gap : 2 ≤ L_2 T₀ - s + 1) (hs_nn : 0 ≤ s)
    (hx_ge : Real.exp (Real.exp (((midK0 T₀ + j : ℕ) : ℝ))) ≤ bfhCutoff T₀ s)
    (hcut_e4 : Real.exp 4 ≤ bfhSqCut T₀) (hcut_sq : bfhSqCut T₀ ≤ Real.sqrt (bfhCutoff T₀ s))
    (hlam1 : 1 ≤ Real.exp (-s) * Real.log (bfhCutoff T₀ s))
    (hRdeg_ge : 10 * (300 + 100 * (Real.sqrt (L_3 T₀) / 200)) * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) ≤
      (⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊ : ℝ))
    (hmain_kill : 16 * (2 + 10 * L_2 T₀ + 40000 * (1 + Real.sqrt (L_3 T₀) / 200) ^ 2) *
      Real.exp (-10000 * L_3 T₀ + 2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U) +
        24 + 4000 * (1 + Real.sqrt (L_3 T₀) / 200) + 40000 + L_3 T₀) ≤
      (1 / 2 : ℝ) * Real.exp (-5000 * L_3 T₀))
    (hmv_kill : 16 * Real.exp (2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U)) *
      (2 * ((⌊bfhCutoff T₀ s⌋₊ : ℝ) ^ (2 * ⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊ + 2)) / (T₀ - 1)) *
      (((⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊ + 1 : ℕ) : ℝ) *
        (max 1 ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ))) ^ ⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊) ^ 2 *
      (2 + ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ) * Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ)) ^ 2) ≤
      (1 / 2 : ℝ) * Real.exp (-5000 * L_3 T₀))
    (hB_sub : ∀ t ∈ B_R_s, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hB_sep : ∀ t₁ ∈ B_R_s, ∀ t₂ ∈ B_R_s, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    (hB_pt : ∀ t ∈ B_R_s,
      zetaField s t ≤ lowPrimePoly T₀ t + midWalkSum T₀ j t + bfhPrimeRes T₀ s j t +
        (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U) ∧
      |lowPrimePoly T₀ t| ≤ 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) ∧
      |midWalkSum T₀ j t| ≤ 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) ∧
      |bfhPrimeRes T₀ s j t| ≤ 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) ∧
      midResCut T₀ < bfhPrimeRes T₀ s j t) :
    (1 / T₀) * ∑ t ∈ B_R_s, Real.exp (2 * zetaField s t - 2 * s) ≤ Real.exp (-5000 * L_3 T₀) := by
  set P_s : Finset ℕ := primeSet (bfhCutoff T₀ s)
  set B_cut : ℕ := ⌊bfhCutoff T₀ s⌋₊
  set R_deg : ℕ := ⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊
  set θ_R : ℝ := Real.sqrt (L_3 T₀) / 200
  set C_rem : ℝ := 7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U
  let a_tilt : ℕ → ℝ := fun p => bfhWalkCoeff T₀ j p + (1 + θ_R) * bfhResCoeff T₀ s j p
  have hT₀_pos : 0 < T₀ := by linarith
  have hL2_pos : 0 < L_2 T₀ := by linarith
  have hθ_nn : 0 ≤ θ_R := by dsimp only [θ_R]; positivity
  have hK_ge7 : (10 ^ 7 : ℝ) ≤ (midK T₀ : ℝ) := by exact_mod_cast hK
  have hRdeg_ge2 : 2 ≤ R_deg := Nat.le_floor (by push_cast; nlinarith)
  have hRdeg_ge1 : 1 ≤ R_deg := by omega
  have hx_ge4 : 4 ≤ bfhCutoff T₀ s := by
    have hC4 : (4 : ℝ) ≤ bfhSqCut T₀ := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hcut_e4
    have h2 : (4 : ℝ) ^ 2 ≤ (Real.sqrt (bfhCutoff T₀ s)) ^ 2 := pow_le_pow_left₀ (by norm_num) (hC4.trans hcut_sq) 2
    rw [Real.sq_sqrt (by unfold bfhCutoff; positivity)] at h2; linarith
  have hBcut_ge1 : 1 ≤ B_cut := Nat.le_floor (by push_cast; linarith)
  have hBcut_ge4 : (4 : ℝ) ≤ (B_cut : ℝ) := by
    have : 4 ≤ B_cut := Nat.le_floor (by push_cast; linarith); exact_mod_cast this
  -- 1. Pointwise domination `exp (2 zetaField s t - 2 s) ≤ 4 exp (-2 θ_R midResCut + 2 C_rem - 2 s) * (realTruncExp R_deg (primeShellPoly P_s a_tilt t))²`
  have hpoly_eq : ∀ t : ℝ, primeShellPoly P_s a_tilt t =
      lowPrimePoly T₀ t + midWalkSum T₀ j t + (1 + θ_R) * bfhPrimeRes T₀ s j t := fun t => by
    have hpx := bfh_P_x_re_eq_walk_add_res hk0 hK hK_ek0 hj.le hx_ge t
    have hwalk : lowPrimePoly T₀ t + midWalkSum T₀ j t = primeShellPoly P_s (bfhWalkCoeff T₀ j) t := by
      have h1 : (MicroWindow.SeamC.P_x (bfhCutoff T₀ s) (Real.exp (-s))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = primeShellPoly P_s (bfhPrimeCoeff T₀ s) t := by
        unfold MicroWindow.SeamC.P_x MicroWindow.SeamC.c_prime primeShellPoly bfhPrimeCoeff
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (primeSet_prime _ p hp).pos
        have hcpow : ((p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re =
            Real.cos (t * Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
          have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (primeSet_prime _ p hp).pos.ne'
          rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le,
            show ((Real.log (p : ℝ) : ℂ) * -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
              ((-((1 / 2 : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) + ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
          have h1 : Real.exp (-((1 / 2 : ℝ) * Real.log (p : ℝ))) = (Real.sqrt (p : ℝ))⁻¹ := by
            rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos]; congr 1; ring
          rw [h1]; ring
        rw [Complex.re_ofReal_mul, hcpow]; ring
      have h2 : primeShellPoly P_s (bfhPrimeCoeff T₀ s) t =
          primeShellPoly P_s (bfhWalkCoeff T₀ j) t + bfhPrimeRes T₀ s j t := by
        unfold bfhPrimeRes primeShellPoly bfhResCoeff; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      linarith
    rw [hwalk]; unfold bfhPrimeRes primeShellPoly a_tilt
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hpt_dom : ∀ t ∈ B_R_s, Real.exp (2 * zetaField s t - 2 * s) ≤
      (4 * Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s)) *
        (realTruncExp R_deg (primeShellPoly P_s a_tilt t)) ^ 2 := fun t ht => by
    obtain ⟨hζ, hlo, hwk, hres, hgt⟩ := hB_pt t ht
    have hlin : zetaField s t ≤ primeShellPoly P_s a_tilt t - θ_R * midResCut T₀ + C_rem := by
      rw [hpoly_eq t]; nlinarith
    have habs : |primeShellPoly P_s a_tilt t| ≤ (R_deg : ℝ) / 10 := by
      rw [hpoly_eq t]
      have h1θ : 0 ≤ 1 + θ_R := by linarith
      have h1 : |lowPrimePoly T₀ t + midWalkSum T₀ j t + (1 + θ_R) * bfhPrimeRes T₀ s j t| ≤
          |lowPrimePoly T₀ t| + |midWalkSum T₀ j t| + (1 + θ_R) * |bfhPrimeRes T₀ s j t| := by
        calc _ ≤ |lowPrimePoly T₀ t + midWalkSum T₀ j t| + |(1 + θ_R) * bfhPrimeRes T₀ s j t| := abs_add_le _ _
          _ ≤ (|lowPrimePoly T₀ t| + |midWalkSum T₀ j t|) + (1 + θ_R) * |bfhPrimeRes T₀ s j t| := by
              rw [abs_mul, abs_of_nonneg h1θ]; exact add_le_add (abs_add_le _ _) le_rfl
      have h2 : |lowPrimePoly T₀ t| + |midWalkSum T₀ j t| + (1 + θ_R) * |bfhPrimeRes T₀ s j t| ≤
          (300 + 100 * θ_R) * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) := by nlinarith
      linarith [h1, h2, hRdeg_ge]
    have hsq : Real.exp (2 * primeShellPoly P_s a_tilt t) ≤ 4 * (realTruncExp R_deg (primeShellPoly P_s a_tilt t)) ^ 2 :=
      exp_two_le_four_realTruncExp_sq hRdeg_ge2 habs
    calc Real.exp (2 * zetaField s t - 2 * s)
        ≤ Real.exp (2 * primeShellPoly P_s a_tilt t + (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s)) :=
            Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s) * Real.exp (2 * primeShellPoly P_s a_tilt t) := by
            rw [Real.exp_add, mul_comm]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s)).le]
  -- 2. Apply `mid_window_sobolev_realTruncExp_bound` at `δ = exp (-s)`
  have hsob_mv := mid_window_sobolev_realTruncExp_bound (P := P_s) (B := B_cut) (R_deg := R_deg) (T₀ := T₀) (δ := Real.exp (-s))
    (primeSet_prime _) hBcut_ge1 (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
    hRdeg_ge1 hT10 (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith)) a_tilt hB_sub hB_sep
  -- 3. Bound `2 * shellVar P_s a_tilt - s` and `exp (-2 s) * ∑ (a_tilt p * log p)² / p`
  obtain ⟨hdisj, hdisj_low, hsh_mem, hsh_var⟩ := shellP_properties hk0 hK hK_ek0
  obtain ⟨hR_var, hR_dvar, hR_cov⟩ := bfh_res_variance_and_cov_bounds hk0 hK hK_ek0 hj hs_lo hs_hi hs_gap
  have hwalk_var : ∑ p ∈ P_s, (bfhWalkCoeff T₀ j p) ^ 2 / (p : ℝ) ≤ s + 24 := by
    set Rj : Finset (Fin (midK T₀)) := Finset.univ.filter (fun r : Fin (midK T₀) => r.1 < j)
    set Uj : Finset ℕ := lowPrimes T₀ ∪ Rj.biUnion (shellP T₀)
    have hUj_sub : Uj ⊆ P_s := by
      intro p hp; rcases Finset.mem_union.mp hp with hlo | hsh
      · obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hlo
        have hfl : ⌊Real.exp (Real.exp (midK0 T₀ : ℝ))⌋₊ ≤ B_cut :=
          Nat.floor_mono ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_add_right (midK0 T₀) j))).trans hx_ge)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, (Finset.mem_Icc.mp hIcc).2.trans hfl⟩, hpr⟩
      · obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hsh
        have hrj : r.1 < j := (Finset.mem_filter.mp hr).2
        have hpr_prime := primeIoc_prime _ _ p hpr
        have hfl : ⌊Real.exp (Real.exp (((midK0 T₀ + r.1 + 1 : ℕ) : ℝ)))⌋₊ ≤ B_cut :=
          Nat.floor_mono ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : midK0 T₀ + r.1 + 1 ≤ midK0 T₀ + j)))).trans hx_ge)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr_prime.two_le, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpr).1).2.trans hfl⟩, hpr_prime⟩
    have hzero : ∀ p ∈ P_s, p ∉ Uj → bfhWalkCoeff T₀ j p = 0 := fun p _ hp => by
      unfold bfhWalkCoeff
      have h1 : p ∉ lowPrimes T₀ := fun h => hp (Finset.mem_union_left _ h)
      have h2 : ¬∃ r : Fin (midK T₀), r.1 < j ∧ p ∈ shellP T₀ r := fun ⟨r, hrj, hpr⟩ =>
        hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrj⟩, hpr⟩))
      simp only [h1, h2, ↓reduceIte]
    have hsum_Uj : ∑ p ∈ P_s, (bfhWalkCoeff T₀ j p) ^ 2 / (p : ℝ) =
        ∑ p ∈ Uj, (bfhWalkCoeff T₀ j p) ^ 2 / (p : ℝ) :=
      (Finset.sum_subset hUj_sub fun p hp hnot => by rw [hzero p hp hnot]; norm_num).symm
    have hdisj_U : Disjoint (lowPrimes T₀) (Rj.biUnion (shellP T₀)) :=
      Finset.disjoint_right.mpr fun p hp => by
        obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hp
        exact Finset.disjoint_right.mp (hdisj_low r) hpr
    rw [hsum_Uj, Finset.sum_union hdisj_U]
    have hlo_eq : ∑ p ∈ lowPrimes T₀, (bfhWalkCoeff T₀ j p) ^ 2 / (p : ℝ) = ∑ p ∈ lowPrimes T₀, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_congr rfl fun p hp => by unfold bfhWalkCoeff; simp only [hp, ↓reduceIte]; norm_num
    have hlo_le : ∑ p ∈ lowPrimes T₀, (1 : ℝ) / (p : ℝ) ≤ (midK0 T₀ : ℝ) + 24 := by
      have hm := sum_inv_prime_le_log_log_add (y := Real.exp (Real.exp (midK0 T₀ : ℝ)))
        (Real.exp_le_exp.mpr (by have : (10 : ℝ) ≤ (midK0 T₀ : ℝ) := by exact_mod_cast hk0
                                 linarith [Real.add_one_le_exp (midK0 T₀ : ℝ)]))
      rw [Real.log_exp, Real.log_exp] at hm; exact hm
    have hsh_eq : ∑ p ∈ Rj.biUnion (shellP T₀), (bfhWalkCoeff T₀ j p) ^ 2 / (p : ℝ) =
        ∑ r ∈ Rj, (2 * shellVar (shellP T₀ r) (shellWeight T₀)) := by
      rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj hne)]
      refine Finset.sum_congr rfl fun r hr => ?_
      unfold shellVar; rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
      refine Finset.sum_congr rfl fun p hpr => ?_
      have hnot_lo : p ∉ lowPrimes T₀ := Finset.disjoint_right.mp (hdisj_low r) hpr
      have hex : ∃ r' : Fin (midK T₀), r'.1 < j ∧ p ∈ shellP T₀ r' := ⟨r, (Finset.mem_filter.mp hr).2, hpr⟩
      unfold bfhWalkCoeff; simp only [hnot_lo, hex, ↓reduceIte]
    have hsh_le : ∑ r ∈ Rj, (2 * shellVar (shellP T₀ r) (shellWeight T₀)) ≤ (j : ℝ) := by
      have hcard_Rj : Rj.card = j := by
        have hbij : Rj = Finset.image (fun i : Fin j => (⟨i.val, lt_trans i.isLt hj⟩ : Fin (midK T₀))) Finset.univ := by
          ext r; simp only [Rj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨r.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt⟩
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))]; simp
      calc ∑ r ∈ Rj, (2 * shellVar (shellP T₀ r) (shellWeight T₀))
          ≤ ∑ _r ∈ Rj, (1 : ℝ) := Finset.sum_le_sum fun r _ => by
              rw [(hsh_var r).1]; nlinarith [sq_nonneg (shellSigma T₀)]
        _ = (j : ℝ) := by rw [Finset.sum_const, hcard_Rj, nsmul_eq_mul, mul_one]
    have hkj : (midK0 T₀ : ℝ) + (j : ℝ) ≤ s := by push_cast at hs_lo; exact hs_lo
    linarith [hlo_eq, hlo_le, hsh_eq, hsh_le]
  have hvar_tilt : 2 * shellVar P_s a_tilt - s ≤ 24 + 4000 * (1 + θ_R) + 40000 + L_3 T₀ := by
    have hexp : 2 * shellVar P_s a_tilt =
        (∑ p ∈ P_s, (bfhWalkCoeff T₀ j p) ^ 2 / (p : ℝ)) +
        2 * (1 + θ_R) * (∑ p ∈ P_s, bfhWalkCoeff T₀ j p * bfhResCoeff T₀ s j p / (p : ℝ)) +
        (1 + θ_R) ^ 2 * (∑ p ∈ P_s, (bfhResCoeff T₀ s j p) ^ 2 / (p : ℝ)) := by
      unfold shellVar a_tilt; rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have hcov_bd : 2 * (1 + θ_R) * (∑ p ∈ P_s, bfhWalkCoeff T₀ j p * bfhResCoeff T₀ s j p / (p : ℝ)) ≤ 4000 * (1 + θ_R) := by
      have h1 := (abs_le.mp hR_cov).2
      nlinarith
    have hsq_bd : (1 + θ_R) ^ 2 * (∑ p ∈ P_s, (bfhResCoeff T₀ s j p) ^ 2 / (p : ℝ)) ≤ 40000 + L_3 T₀ := by
      have h1 : (1 + θ_R) ^ 2 ≤ 2 + 2 * θ_R ^ 2 := by nlinarith [sq_nonneg (1 - θ_R)]
      have h2 : 2 * θ_R ^ 2 * 20000 = L_3 T₀ := by
        dsimp only [θ_R]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [Finset.sum_nonneg (s := P_s) fun p _ => div_nonneg (sq_nonneg (bfhResCoeff T₀ s j p)) (Nat.cast_nonneg p)]
    linarith
  have hdvar_tilt : (Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (a_tilt p * Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤
      10 * L_2 T₀ + 40000 * (1 + θ_R) ^ 2 := by
    have hpt : ∀ p ∈ P_s, (a_tilt p * Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤
        2 * ((bfhWalkCoeff T₀ j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ)) +
        2 * (1 + θ_R) ^ 2 * ((bfhResCoeff T₀ s j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := fun p _ => by
      have h1 : (a_tilt p) ^ 2 ≤ 2 * (bfhWalkCoeff T₀ j p) ^ 2 + 2 * (1 + θ_R) ^ 2 * (bfhResCoeff T₀ s j p) ^ 2 := by
        dsimp only [a_tilt]; nlinarith [sq_nonneg (bfhWalkCoeff T₀ j p - (1 + θ_R) * bfhResCoeff T₀ s j p)]
      have h3 : (a_tilt p * Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤
          (2 * (bfhWalkCoeff T₀ j p) ^ 2 + 2 * (1 + θ_R) ^ 2 * (bfhResCoeff T₀ s j p) ^ 2) *
            (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
        rw [mul_pow]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (Nat.cast_nonneg p)
      exact h3.trans_eq (by ring)
    have hwalk_log : (Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (bfhWalkCoeff T₀ j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤
        5 * L_2 T₀ := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun p hp => bfh_walk_log_term_le hs_lo hp).trans (by linarith only [hwalk_var, hs_gap, hL2])
    have hres_log : (Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (bfhResCoeff T₀ s j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 20000 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-s) = -2 * s by ring]; exact hR_dvar
    calc (Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (a_tilt p * Real.log (p : ℝ)) ^ 2 / (p : ℝ)
        ≤ (Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (2 * ((bfhWalkCoeff T₀ j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ)) +
            2 * (1 + θ_R) ^ 2 * ((bfhResCoeff T₀ s j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (sq_nonneg _)
      _ = 2 * ((Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (bfhWalkCoeff T₀ j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ)) +
          2 * (1 + θ_R) ^ 2 * ((Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (bfhResCoeff T₀ s j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 10 * L_2 T₀ + 40000 * (1 + θ_R) ^ 2 := by nlinarith
  -- 4. Bound `M_a` and `M_d` crudely by `(10 + √L₃) * B_cut (* log B_cut)`
  have ha_pt : ∀ p ∈ P_s, |a_tilt p| ≤ 10 + Real.sqrt (L_3 T₀) := fun p hp => by
    have hpr := primeSet_prime _ p hp
    have hp_le_x : (p : ℝ) ≤ bfhCutoff T₀ s := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le (by positivity))
    have hwk_le : |bfhWalkCoeff T₀ j p| ≤ 2 := by
      unfold bfhWalkCoeff; split_ifs with h1 h2
      · norm_num
      · obtain ⟨r, _, hpr_sh⟩ := h2
        have herr := (hsh_mem r p hpr_sh).2.2
        have h400 : 400 / (midK T₀ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have h3 := abs_le.mp (herr.trans h400); rw [abs_le]; constructor <;> linarith
      · norm_num
    have hpr_le : |bfhPrimeCoeff T₀ s p| ≤ 13 := by
      unfold bfhPrimeCoeff
      have hlam_pos : 0 < Real.exp (-s) * Real.log (bfhCutoff T₀ s) := by linarith
      have hlogx_pos : 0 < Real.log (bfhCutoff T₀ s) := Real.log_pos (by linarith)
      have h1 := MicroWindow.SeamC.abs_b_delta_prime_add_one_le hpr hp_le_x (Real.exp_pos (-s))
      have h2 : |b_delta p (bfhCutoff T₀ s) (Real.exp (-s))| ≤ 13 := by
        have hZ1 := MicroWindow.SeamC.Z_lam_le_one_of_ge_one hlam1
        have hZ0 := MicroWindow.SeamC.Z_lam_nonneg hlam_pos
        have hu0 : 0 ≤ Real.log (p : ℝ) / Real.log (bfhCutoff T₀ s) := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hlogx_pos.le
        have hu1 : Real.log (p : ℝ) / Real.log (bfhCutoff T₀ s) ≤ 1 := (div_le_one hlogx_pos).mpr (Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le_x)
        have h3 : (Real.log (p : ℝ) / Real.log (bfhCutoff T₀ s)) * (1 - Real.log (p : ℝ) / Real.log (bfhCutoff T₀ s)) ≤ 1 := by nlinarith
        have h4 : (Real.log (p : ℝ) / Real.log (bfhCutoff T₀ s)) * (1 - Real.log (p : ℝ) / Real.log (bfhCutoff T₀ s)) *
            MicroWindow.SeamC.Z_lam (Real.exp (-s) * Real.log (bfhCutoff T₀ s)) ≤ 1 := by nlinarith
        linarith [h1.2]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpr.pos) _)]
      calc |b_delta p (bfhCutoff T₀ s) (Real.exp (-s))| * (p : ℝ) ^ (-Real.exp (-s))
          ≤ 13 * 1 := mul_le_mul h2 (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith [Real.exp_pos (-s)]))
            (Real.rpow_nonneg (Nat.cast_nonneg p) _) (by norm_num)
        _ = 13 := mul_one _
    have hres_le : |bfhResCoeff T₀ s j p| ≤ 15 := by
      unfold bfhResCoeff; exact (abs_sub _ _).trans (by linarith)
    have hrt10 : (10 : ℝ) ≤ Real.sqrt (L_3 T₀) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h1θ : 0 ≤ 1 + θ_R := by linarith
    dsimp only [a_tilt]
    calc |bfhWalkCoeff T₀ j p + (1 + θ_R) * bfhResCoeff T₀ s j p|
        ≤ |bfhWalkCoeff T₀ j p| + |(1 + θ_R) * bfhResCoeff T₀ s j p| := abs_add_le _ _
      _ = |bfhWalkCoeff T₀ j p| + (1 + θ_R) * |bfhResCoeff T₀ s j p| := by rw [abs_mul, abs_of_nonneg h1θ]
      _ ≤ 2 + (1 + Real.sqrt (L_3 T₀) / 200) * 15 := by dsimp only [θ_R]; nlinarith
      _ ≤ 10 + Real.sqrt (L_3 T₀) := by linarith
  have hPs_card : (P_s.card : ℝ) ≤ (B_cut : ℝ) := by
    have hsub : P_s ⊆ Finset.Icc 1 B_cut := fun p hp => by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
    have hle : P_s.card ≤ B_cut := (Finset.card_le_card hsub).trans_eq (by simp)
    exact_mod_cast hle
  have hMa_le : ∑ p ∈ P_s, |a_tilt p| / Real.sqrt (p : ℝ) ≤ (10 + Real.sqrt (L_3 T₀)) * (B_cut : ℝ) := by
    calc ∑ p ∈ P_s, |a_tilt p| / Real.sqrt (p : ℝ)
        ≤ ∑ _p ∈ P_s, (10 + Real.sqrt (L_3 T₀)) := Finset.sum_le_sum fun p hp => by
            have hp1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast (primeSet_prime _ p hp).one_le
            exact (div_le_self (abs_nonneg _) hp1).trans (ha_pt p hp)
      _ = (P_s.card : ℝ) * (10 + Real.sqrt (L_3 T₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (10 + Real.sqrt (L_3 T₀)) * (B_cut : ℝ) := by nlinarith [Real.sqrt_nonneg (L_3 T₀)]
  have hMd_le : ∑ p ∈ P_s, |Real.exp (-s) * a_tilt p * Real.log (p : ℝ)| / Real.sqrt (p : ℝ) ≤
      (10 + Real.sqrt (L_3 T₀)) * (B_cut : ℝ) * Real.log (B_cut : ℝ) := by
    have hlogB_nn : 0 ≤ Real.log (B_cut : ℝ) := Real.log_nonneg (by linarith)
    calc ∑ p ∈ P_s, |Real.exp (-s) * a_tilt p * Real.log (p : ℝ)| / Real.sqrt (p : ℝ)
        ≤ ∑ _p ∈ P_s, (10 + Real.sqrt (L_3 T₀)) * Real.log (B_cut : ℝ) := Finset.sum_le_sum fun p hp => by
            have hpr := primeSet_prime _ p hp
            have hp1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hpr.one_le
            have hlog_le : Real.log (p : ℝ) ≤ Real.log (B_cut : ℝ) :=
              Real.log_le_log (Nat.cast_pos.mpr hpr.pos) (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-s)), abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le))]
            calc Real.exp (-s) * |a_tilt p| * Real.log (p : ℝ) / Real.sqrt (p : ℝ)
                ≤ Real.exp (-s) * |a_tilt p| * Real.log (p : ℝ) := div_le_self (by positivity) hp1
              _ ≤ 1 * (10 + Real.sqrt (L_3 T₀)) * Real.log (B_cut : ℝ) :=
                  mul_le_mul (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) (ha_pt p hp) (abs_nonneg _) zero_le_one)
                    hlog_le (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (by positivity)
              _ = _ := by ring
      _ = (P_s.card : ℝ) * ((10 + Real.sqrt (L_3 T₀)) * Real.log (B_cut : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B_cut : ℝ) * ((10 + Real.sqrt (L_3 T₀)) * Real.log (B_cut : ℝ)) :=
          mul_le_mul_of_nonneg_right hPs_card (mul_nonneg (by linarith [Real.sqrt_nonneg (L_3 T₀)]) hlogB_nn)
      _ = (10 + Real.sqrt (L_3 T₀)) * (B_cut : ℝ) * Real.log (B_cut : ℝ) := by ring
  -- 5. Combine `hpt_dom` + `hsob_mv` + `hmain_kill` + `hmv_kill`
  have hpref_pos : 0 < 4 * Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s) := by positivity
  have hsum_step : (1 / T₀) * ∑ t ∈ B_R_s, Real.exp (2 * zetaField s t - 2 * s) ≤
      (4 * Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s)) *
        ((1 / T₀) * ∑ t ∈ B_R_s, (realTruncExp R_deg (primeShellPoly P_s a_tilt t)) ^ 2) := by
    conv_rhs => rw [← mul_assoc, mul_comm (4 * Real.exp _) (1 / T₀), mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_dom) (by positivity)
  refine hsum_step.trans ((mul_le_mul_of_nonneg_left hsob_mv hpref_pos.le).trans ?_)
  have hterm1 : (4 * Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s)) *
      ((4 / Real.exp (-s)) * (2 + (Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (a_tilt p * Real.log (p : ℝ)) ^ 2 / (p : ℝ)) *
        Real.exp (2 * shellVar P_s a_tilt)) ≤ (1 / 2 : ℝ) * Real.exp (-5000 * L_3 T₀) := by
    have hrew : (4 * Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s)) *
        ((4 / Real.exp (-s)) * (2 + (Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (a_tilt p * Real.log (p : ℝ)) ^ 2 / (p : ℝ)) *
          Real.exp (2 * shellVar P_s a_tilt)) =
        16 * (2 + (Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (a_tilt p * Real.log (p : ℝ)) ^ 2 / (p : ℝ)) *
          Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem + (2 * shellVar P_s a_tilt - s)) := by
      have h4inv : (4 : ℝ) / Real.exp (-s) = 4 * Real.exp s := by rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
      rw [h4inv]
      have he : Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s) * Real.exp s * Real.exp (2 * shellVar P_s a_tilt) =
          Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem + (2 * shellVar P_s a_tilt - s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc (4 * Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s)) *
            (4 * Real.exp s * (2 + (Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (a_tilt p * Real.log (p : ℝ)) ^ 2 / (p : ℝ)) *
              Real.exp (2 * shellVar P_s a_tilt))
          = 16 * (2 + (Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (a_tilt p * Real.log (p : ℝ)) ^ 2 / (p : ℝ)) *
              (Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s) * Real.exp s * Real.exp (2 * shellVar P_s a_tilt)) := by ring
        _ = _ := by rw [he]
    rw [hrew]
    have hth_eq : -2 * θ_R * midResCut T₀ = -10000 * L_3 T₀ := by
      dsimp only [θ_R]; unfold midResCut
      have hsq : Real.sqrt (L_3 T₀) * Real.sqrt (L_3 T₀) = L_3 T₀ := Real.mul_self_sqrt (by linarith)
      nlinarith only [hsq]
    rw [hth_eq]
    have h1 : 2 + (Real.exp (-s)) ^ 2 * ∑ p ∈ P_s, (a_tilt p * Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤
        2 + 10 * L_2 T₀ + 40000 * (1 + θ_R) ^ 2 := by linarith only [hdvar_tilt]
    have h2 : -10000 * L_3 T₀ + 2 * C_rem + (2 * shellVar P_s a_tilt - s) ≤
        -10000 * L_3 T₀ + 2 * C_rem + 24 + 4000 * (1 + θ_R) + 40000 + L_3 T₀ := by linarith only [hvar_tilt]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)).trans hmain_kill
  have hterm2 : (4 * Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s)) *
      ((4 / Real.exp (-s)) * (2 * (B_cut : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1)) *
        (((R_deg + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ P_s, |a_tilt p| / Real.sqrt (p : ℝ))) ^ R_deg) ^ 2 *
        (2 + (∑ p ∈ P_s, |Real.exp (-s) * a_tilt p * Real.log (p : ℝ)| / Real.sqrt (p : ℝ)) ^ 2)) ≤
      (1 / 2 : ℝ) * Real.exp (-5000 * L_3 T₀) := by
    have hexp_le : Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s) / Real.exp (-s) ≤ Real.exp (2 * C_rem) := by
      rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by
        have h1 : 0 ≤ 2 * θ_R * midResCut T₀ := by unfold midResCut; positivity
        linarith only [h1, hs_nn])
    have hMa_pow : (((R_deg + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ P_s, |a_tilt p| / Real.sqrt (p : ℝ))) ^ R_deg) ^ 2 ≤
        (((R_deg + 1 : ℕ) : ℝ) * (max 1 ((10 + Real.sqrt (L_3 T₀)) * (B_cut : ℝ))) ^ R_deg) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hMa_le) R_deg) (Nat.cast_nonneg _)) 2
    have hMd_sq : 2 + (∑ p ∈ P_s, |Real.exp (-s) * a_tilt p * Real.log (p : ℝ)| / Real.sqrt (p : ℝ)) ^ 2 ≤
        2 + ((10 + Real.sqrt (L_3 T₀)) * (B_cut : ℝ) * Real.log (B_cut : ℝ)) ^ 2 :=
      add_le_add le_rfl (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMd_le 2)
    have hrew : (4 * Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s)) *
        ((4 / Real.exp (-s)) * (2 * (B_cut : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1)) *
          (((R_deg + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ P_s, |a_tilt p| / Real.sqrt (p : ℝ))) ^ R_deg) ^ 2 *
          (2 + (∑ p ∈ P_s, |Real.exp (-s) * a_tilt p * Real.log (p : ℝ)| / Real.sqrt (p : ℝ)) ^ 2)) =
        16 * (Real.exp (-2 * θ_R * midResCut T₀ + 2 * C_rem - 2 * s) / Real.exp (-s)) *
          (2 * (B_cut : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1)) *
          (((R_deg + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ P_s, |a_tilt p| / Real.sqrt (p : ℝ))) ^ R_deg) ^ 2 *
          (2 + (∑ p ∈ P_s, |Real.exp (-s) * a_tilt p * Real.log (p : ℝ)| / Real.sqrt (p : ℝ)) ^ 2) := by ring
    have hT1_pos : 0 < T₀ - 1 := by linarith only [hT10]
    rw [hrew]
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity))
      hMa_pow (by positivity) (by positivity)) hMd_sq (by positivity) (by positivity)).trans hmv_kill
  rw [mul_add]; linarith only [hterm1, hterm2]

end

/-- Concrete non-vacuity witness for `MidWindowBadLocal`: exercises `bad_event_s_extreme_card_le`
directly on the empty cut family `∅`. -/
example {C_mv T₀ s : ℝ} {j : ℕ} (hCmv : 0 < C_mv)
    (hsob : ∀ {P₁ P₂ : Finset ℕ}, (∀ p ∈ P₁, Nat.Prime p) → (∀ p ∈ P₂, Nat.Prime p) →
      ∀ {B q : ℕ}, 2 ≤ B → 1 ≤ q → (∀ p ∈ P₁, p ≤ B) → (∀ p ∈ P₂, p ≤ B) →
      ∀ (c₁ c₂ : ℕ → ℂ) {T V : ℝ}, 10 ≤ T → 0 < V → ((B ^ (2 * q) : ℕ) : ℝ) ≤ T - 1 →
      ∀ {B_pts : Finset ℝ}, (∀ t ∈ B_pts, T ≤ t ∧ t ≤ 2 * T) →
      (∀ t₁ ∈ B_pts, ∀ t₂ ∈ B_pts, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (((B_pts.filter fun t => V < |dirichletPolyRe P₁ P₂ c₁ c₂ t|).card : ℝ) / T) ≤
        32 * (1 + C_mv) * ((q : ℝ) ^ 2 + 1) * (2 * Real.log (B : ℝ)) *
          ((4 : ℝ) ^ q * (Nat.factorial q : ℝ) *
            ((∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + ∑ p ∈ P₂, ‖c₂ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) / V ^ (2 * q))
    (h1 : 10 ≤ T₀) (h2 : 10 ^ 8 ≤ L_2 T₀) (h3 : 10 ≤ midK0 T₀) (h4 : 10 ^ 7 ≤ midK T₀)
    (h5 : (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000) (h6 : (9 / 10 : ℝ) * L_2 T₀ ≤ (midK T₀ : ℝ))
    (h7 : j < midK T₀) (h8 : ((midK0 T₀ + j : ℕ) : ℝ) ≤ s) (h9 : s ≤ ((midK0 T₀ + j + 1 : ℕ) : ℝ))
    (h10 : 2 ≤ L_2 T₀ - s + 1) (h11 : Real.exp 4 ≤ bfhSqCut T₀) (h12 : bfhSqCut T₀ ≤ Real.sqrt (bfhCutoff T₀ s))
    (h13 : 1 ≤ Real.exp (-s) * Real.log (bfhCutoff T₀ s))
    (h14 : ((⌊bfhCutoff T₀ s⌋₊ ^ (2 * ⌊200 * (L_2 T₀) ^ 2⌋₊) : ℕ) : ℝ) ≤ T₀ - 1)
    (h15 : Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ) ≤ Real.log T₀)
    (h16 : 4 * (200 * (L_2 T₀) ^ 2) * (100 / bfhSqCut T₀) ≤ 1 / 3)
    (h17 : 2 * (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) *
      Real.exp (-200 * (L_2 T₀) ^ 2 + 1) ≤ Real.exp (-100 * (L_2 T₀) ^ 2)) :
    ((((∅ : Finset ℝ).filter fun t =>
      100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |bfhPrimeRes T₀ s j t| ∨ 1 < |bfhSqHighCut T₀ s t|).card : ℝ) / T₀) ≤
      Real.exp (-100 * (L_2 T₀) ^ 2) :=
  bad_event_s_extreme_card_le hCmv hsob h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))

end BallotBessel.OmniSqrt2
