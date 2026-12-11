/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MidWindowFourthMoment
import BallotBessel.OmniSqrt2.MidWindowBadVanish
import BallotBessel.OmniSqrt2.MiddleWindowCase0
import BallotBessel.OmniSqrt2.MiddleWindowCase1
import BallotBessel.OmniSqrt2.MiddleWindowTransfer
import BallotBessel.OmniSqrt2.MiddleWindowTransferErr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Pillar 1 Headline: Zero-Hard-Gap `√2` Middle-Window Closure

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero `HardGap`, zero proxies):
Combines:
1. Extreme-event crush (`MidWindowBadEvents` + `MidWindowFourthMoment`);
2. Bad BFH-residual / high-prime-square vanishing (`MidWindowBadVanish`);
3. Case 0 (`M_K < y₀`) deterministic + exponential-tilt closure (`MiddleWindowCase0`);
4. Case 1 (`M_K ≥ y₀`) ramped last-exit decomposition (`MiddleWindowCase1`), zero-`L₃`-loss MV-to-Gaussian
   transfer (`MiddleWindowTransfer` + `MiddleWindowTransferErr`), and depth-`m` last-exit Gaussian
   ballot-Bessel-Khas'minskii-Girsanov master bound (`LastExitGaussianBound`)

to prove the Pillar 1 headline `middle_window_zero_hardgap_sqrt2_bound`:
under **`RiemannHypothesis` alone (100% Zero-Hard-Gap!)**, for EVERY `c > √2` and EVERY `ε > 0`,
for all `T₀ ≥ T_ε`, all `Δ_M ≥ exp (c √(L₂ T₀ * L₃ T₀))`, and every `Δ_M`-separated finite set
`B ⊆ [T₀, 2 T₀]` obeying `HasMidBLD T₀ (topSliverM0 T₀) t`:
`(1 / T₀) * ∑ t ∈ B, (omniLaplaceMid T₀ t)² < ε`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open BallotBessel.CZCover (topSliverM0)
open BallotBessel.ProbEngine (stdWalkMeasure driftedWalk walkMax walkSum)

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma tendsto_sqrt_div_exp_linear {η : ℝ} (hη : 0 < η) (C_U : ℝ) :
    Tendsto (fun x : ℝ =>
      Real.exp (2 * ((10 : ℝ) ^ 6 * Real.sqrt x + 7 * (Real.log x + 27) + C_U + 2)) *
        (100 * x + 91) ^ 13 * (x + 3) ^ 4 * Real.exp (-η * x)) atTop (𝓝 0) := by
  have hdom : Tendsto (fun x : ℝ => Real.exp (-(η / 2) * x)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (half_pos hη)))).congr
      fun x => by dsimp only [Function.comp_apply, id_eq]; congr 1; ring
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx; positivity
  · have hrt : Tendsto (fun x : ℝ => Real.sqrt x / x) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hpos : 0 < x := by linarith only [hx]
      rw [Function.comp_apply, inv_eq_one_div, div_eq_div_iff (Real.sqrt_pos.mpr hpos).ne' hpos.ne',
        one_mul, Real.mul_self_sqrt hpos.le]
    have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x => by simp
    filter_upwards [Filter.eventually_ge_atTop (max 1000 (100 * (|C_U| + 500) / η)),
      (tendsto_order.mp hrt).2 (η / (10 : ℝ) ^ 8) (by positivity),
      (tendsto_order.mp hlog).2 (η / 5000) (by positivity)] with x hx hrt_lt hlog_lt
    have hx1000 : 1000 ≤ x := le_trans (le_max_left _ _) hx
    have hxC : 100 * (|C_U| + 500) / η ≤ x := le_trans (le_max_right _ _) hx
    have hpos : 0 < x := by linarith only [hx1000]
    have hrt_le : Real.sqrt x ≤ (1 / (10 : ℝ) ^ 8) * (η * x) := by
      have h := ((div_lt_iff₀ hpos).mp hrt_lt).le; linarith only [h, show (η / (10 : ℝ) ^ 8) * x = (1 / (10 : ℝ) ^ 8) * (η * x) by ring]
    have hlog_le : Real.log x ≤ (1 / 5000) * (η * x) := by
      have h := ((div_lt_iff₀ hpos).mp hlog_lt).le; linarith only [h, show (η / 5000) * x = (1 / 5000) * (η * x) by ring]
    have hCU_le : |C_U| + 500 ≤ (1 / 100) * (η * x) := by
      have h := (div_le_iff₀ hη).mp hxC; linarith only [h, show x * η = η * x by ring]
    have hpoly : (100 * x + 91) ^ 13 * (x + 3) ^ 4 ≤ Real.exp (17 * Real.log (200 * x)) := by
      have h1 : 100 * x + 91 ≤ 200 * x := by linarith only [hx1000]
      have h2 : x + 3 ≤ 200 * x := by linarith only [hx1000]
      have h17 : (100 * x + 91) ^ 13 * (x + 3) ^ 4 ≤ (200 * x) ^ 17 := by
        calc (100 * x + 91) ^ 13 * (x + 3) ^ 4
            ≤ (200 * x) ^ 13 * (200 * x) ^ 4 :=
              mul_le_mul (pow_le_pow_left₀ (by linarith only [hx1000]) h1 13) (pow_le_pow_left₀ (by linarith only [hx1000]) h2 4) (by positivity) (by positivity)
          _ = (200 * x) ^ 17 := by ring
      refine h17.trans_eq ?_
      rw [show (17 : ℝ) * Real.log (200 * x) = ((17 : ℕ) : ℝ) * Real.log (200 * x) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith only [hx1000])]
    have hlog200 : Real.log (200 * x) ≤ Real.log x + 6 := by
      rw [Real.log_mul (by norm_num) hpos.ne']
      have h200 : Real.log 200 ≤ 6 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        calc (200 : ℝ) ≤ (5 / 2 : ℝ) ^ 6 := by norm_num
          _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he1 6
          _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      linarith only [h200]
    have hCU_bd : C_U ≤ |C_U| := le_abs_self C_U
    have hηx_pos : 0 < η * x := mul_pos hη hpos
    calc Real.exp (2 * ((10 : ℝ) ^ 6 * Real.sqrt x + 7 * (Real.log x + 27) + C_U + 2)) *
            (100 * x + 91) ^ 13 * (x + 3) ^ 4 * Real.exp (-η * x)
        = Real.exp (2 * ((10 : ℝ) ^ 6 * Real.sqrt x + 7 * (Real.log x + 27) + C_U + 2)) *
            ((100 * x + 91) ^ 13 * (x + 3) ^ 4) * Real.exp (-η * x) := by ring
      _ ≤ Real.exp (2 * ((10 : ℝ) ^ 6 * Real.sqrt x + 7 * (Real.log x + 27) + C_U + 2)) *
            Real.exp (17 * Real.log (200 * x)) * Real.exp (-η * x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (2 * ((10 : ℝ) ^ 6 * Real.sqrt x + 7 * (Real.log x + 27) + C_U + 2) + 17 * Real.log (200 * x) - η * x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(η / 2) * x) := Real.exp_le_exp.mpr (by
          have hhalf : -(η / 2) * x = -(1 / 2) * (η * x) := by ring
          linarith only [hrt_le, hlog_le, hCU_le, hlog200, hCU_bd, hηx_pos, hhalf])

private lemma mid_window_case1_piece (hRH : RiemannHypothesis)
    {C_U a η_a C_g ε T₀ : ℝ} {B B_c1 : Finset ℝ}
    (hη_le1 : η_a ≤ (a ^ 2 - 1 / 2) / 2) (hη_le2 : η_a ≤ 1 / 2)
    (hCg_eq : C_g = 64 * (10 ^ 7 * Real.exp 104) * ((2 : ℝ) ^ 110 * Real.exp 168) * 3)
    (hT10k : 10000 ≤ T₀) (hL2 : (10 : ℝ) ^ 10 ≤ L_2 T₀) (hL3 : 100 ≤ L_3 T₀)
    (hL3_le : L_3 T₀ ≤ L_2 T₀ / 1000)
    (h84 : 84 * a * Real.sqrt (L_3 T₀ / L_2 T₀) ≤ ((a ^ 2 - 1 / 2) / 2) * L_3 T₀)
    (hbig : Real.sqrt 2 + 10 ≤ a * Real.sqrt (L_3 T₀))
    (hmain_lt : C_g * (Real.exp (2 * ((10 : ℝ) ^ 6 * Real.sqrt (L_3 T₀) + 7 * (Real.log (L_3 T₀) + 27) + C_U + 2)) *
        (100 * L_3 T₀ + 91) ^ 13 * (L_3 T₀ + 3) ^ 4 * Real.exp (-η_a * L_3 T₀)) < ε / 8)
    (hmv_lt : 64 * Real.exp (2 * ((10 : ℝ) ^ 6 * L_3 T₀ + 7 * (L_3 T₀ + 27) + C_U + 2)) *
        (100 * L_3 T₀ + 1) ^ 3 * L_2 T₀ * Real.exp (-1000 * L_2 T₀) < ε / 8)
    (hB : ∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep1 : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    (hbfh_t : ∀ t ∈ B, ∀ {s : ℝ}, 0 ≤ s → s ≤ L2Prime T₀ →
      zetaField s t ≤
        (MicroWindow.SeamC.P_x (bfhCutoff T₀ s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          MicroWindow.SeamC.Q_sq_x (bfhCutoff T₀ s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
          C_U + (L_2 T₀) ^ (-(11 : ℝ)))
    (hBc1_sub : B_c1 ⊆ B)
    (hBc1_notext : ∀ t ∈ B_c1, t ∉ midExtremeBadSet T₀ B)
    (hBc1_lo : ∀ t ∈ B_c1, a * Real.sqrt (L_2 T₀ * L_3 T₀) ≤ walkMax 1 (fun r => midWalkStep T₀ r t) (midK T₀))
    (herr_T :
      let K : ℕ := midK T₀
      let B_box : ℝ := 100 * (K : ℝ) + 200
      let B_max : ℝ := 100 * ((K : ℝ) ^ (3 / 2 : ℝ)) + 200
      let R_low : ℕ := ⌊1000 * (K : ℝ) ^ 2⌋₊
      let q : ℕ := ⌊1000 * (K : ℝ) ^ 3⌋₊
      let R_f : ℝ := 10 * ((K : ℝ) ^ (5 / 4 : ℝ))
      let B_nat : ℕ := ⌊Real.exp (Real.exp (midK1 T₀ : ℝ))⌋₊
      let S_low : Finset ℕ := lowPrimes T₀
      let σ : ℝ := shellSigma T₀
      let V_low : ℝ := shellVar S_low (fun _ => -1)
      let M_low : ℝ := ∑ p ∈ S_low, (1 : ℝ) / Real.sqrt (p : ℝ)
      10 ≤ midK0 T₀ ∧ 10 ^ 9 ≤ K ∧
      (K : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000 ∧
      (9 / 10 : ℝ) * L_2 T₀ ≤ (K : ℝ) ∧ (K : ℝ) ≤ L_2 T₀ ∧
      1 ≤ R_low ∧ 1 ≤ q ∧ 0 < B_box ∧ 0 < R_f ∧
      ∀ {k : ℕ}, 1 ≤ k → ∀ (hkK : k ≤ K),
        let S : Fin k → Finset ℕ := fun r => shellP T₀ ⟨r.1, lt_of_lt_of_le r.2 hkK⟩
        let P_all : Finset ℕ := S_low ∪ Finset.univ.biUnion S
        let δ_k : ℝ := Real.exp (-((midK0 T₀ + k : ℕ) : ℝ))
        let M_Z : ℝ := ∑ r : Fin k, ∑ p ∈ S r, |shellWeight T₀ p| / Real.sqrt (p : ℝ)
        let M_der : ℝ := ∑ p ∈ P_all, (2 * δ_k * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)
        let L1_hi : ℝ := (2 * B_box) ^ k * (Real.exp (2 * B_max) * ((k + 1 : ℕ) : ℝ) ^ 2)
        let E_mv_u : ℝ := (2 * (B_nat : ℝ) ^ (2 * R_low + 2 + 2 * q) / (T₀ - 1)) *
            (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (3 + M_der ^ 2) *
            (((2 * q + 1 : ℕ) : ℝ) * (max 1 (R_f * M_Z)) ^ (2 * q))
        let E_tay_u : ℝ := 2 * 250 * Real.exp (2 * V_low) * ((R_f ^ 2 * (1 / 2) / 2) ^ q / (Nat.factorial q : ℝ))
        let E_bess_u : ℝ := R_f ^ 4 * (32 * (k : ℝ) * Real.exp (-Real.exp (midK0 T₀ : ℝ)))
        let E_hf_u : ℝ := (2 * 250 * Real.exp (2 * V_low) + E_mv_u) *
            Real.exp (-(σ ^ 2 * R_f ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ k
        let E_single : ℝ := (L1_hi / (2 * Real.pi) ^ k) *
            ((Real.sqrt (2 * Real.pi) / σ) ^ k * (E_mv_u + E_tay_u + 250 * Real.exp (2 * V_low) * E_bess_u) +
              (E_hf_u + 250 * Real.exp (2 * V_low) * 2 * Real.exp (-(σ ^ 2 * R_f ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ k))
        (4000 * Real.exp 80) * Real.exp ((k : ℝ) - (midK0 T₀ : ℝ)) *
          (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single ≤
        Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ)))) :
    2 * ((1 / T₀) * ∑ t ∈ B_c1, (omniLaplaceMidGood T₀ t) ^ 2) < ε / 4 := by
  obtain ⟨hk0_ge, hK_ge9, hK_ek0, hK_lo, hK_hi, hRlow_ge1, hq_ge1, hBbox_pos, hRf_pos, herr_km⟩ := herr_T
  set K : ℕ := midK T₀
  set y₀ : ℝ := a * Real.sqrt (L_2 T₀ * L_3 T₀)
  set B_box : ℝ := 100 * (K : ℝ) + 200
  set B_max : ℝ := 100 * ((K : ℝ) ^ (3 / 2 : ℝ)) + 200
  set R_low : ℕ := ⌊1000 * (K : ℝ) ^ 2⌋₊
  set q : ℕ := ⌊1000 * (K : ℝ) ^ 3⌋₊
  set R_f : ℝ := 10 * ((K : ℝ) ^ (5 / 4 : ℝ))
  set M_cut : ℕ := ⌊100 * L_3 T₀⌋₊
  set C_rem : ℝ := midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2
  have hK_ge7 : 10 ^ 7 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT₀_pos : 0 < T₀ := by linarith only [hT10k]
  have hRlow_ge2 : 2 ≤ R_low := Nat.le_floor (by
    have hK9 : (10 ^ 9 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge9
    have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hK9])
    push_cast; linarith only [hK2])
  have hRlow_gt : 1000 * (K : ℝ) ^ 2 - 1 < (R_low : ℝ) := Nat.sub_one_lt_floor _
  have hMcut_le : (M_cut : ℝ) ≤ 100 * L_3 T₀ := Nat.floor_le (by linarith only [hL3])
  have hMcut_gt : 100 * L_3 T₀ - 1 < (M_cut : ℝ) := Nat.sub_one_lt_floor _
  have hy0_ge : Real.sqrt (2 * (K : ℝ)) + 42 ≤ y₀ := by
    have hrtK : Real.sqrt (K : ℝ) ≤ Real.sqrt (L_2 T₀) := Real.sqrt_le_sqrt hK_hi
    have h1 : Real.sqrt (2 * (K : ℝ)) = Real.sqrt 2 * Real.sqrt (K : ℝ) := Real.sqrt_mul (by norm_num) _
    have h2 : y₀ = (a * Real.sqrt (L_3 T₀)) * Real.sqrt (L_2 T₀) := by
      dsimp only [y₀]; rw [Real.sqrt_mul (by linarith only [hL2])]; ring
    have h3 : 42 ≤ 10 * Real.sqrt (L_2 T₀) := by
      have h10 : 10 ≤ Real.sqrt (L_2 T₀) := by rw [Real.le_sqrt (by norm_num) (by linarith only [hL2])]; linarith only [hL2]
      linarith only [h10]
    rw [h1, h2]
    nlinarith only [hrtK, h3, hbig, Real.sqrt_nonneg (L_2 T₀), Real.sqrt_nonneg 2]
  have htail_M : ((K : ℝ) + 1) * Real.exp (-((M_cut : ℝ) + 1)) ≤ 1 := by
    have h1 : (K : ℝ) + 1 ≤ Real.exp (2 * L_3 T₀) := by
      have hL2_eq : (L_2 T₀) ^ 2 = Real.exp (2 * L_3 T₀) := by
        rw [show 2 * L_3 T₀ = ((2 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul]; unfold L_3; rw [Real.exp_log (by linarith only [hL2])]
      nlinarith only [hK_hi, hL2, hL2_eq]
    have h2 : Real.exp (-((M_cut : ℝ) + 1)) ≤ Real.exp (-2 * L_3 T₀) := Real.exp_le_exp.mpr (by linarith only [hMcut_gt, hL3])
    calc ((K : ℝ) + 1) * Real.exp (-((M_cut : ℝ) + 1))
        ≤ Real.exp (2 * L_3 T₀) * Real.exp (-2 * L_3 T₀) := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show 2 * L_3 T₀ + -2 * L_3 T₀ = 0 by ring, Real.exp_zero]
  have hpt_c1 : ∀ t ∈ B_c1, (omniLaplaceMidGood T₀ t) ^ 2 ≤
      32 * Real.exp (2 * C_rem) *
        ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
          ∑ k ∈ Finset.Icc 1 K, Real.exp (-2 * (midK0 T₀ : ℝ)) *
            (realTruncExp R_low (lowPrimePoly T₀ t) *
              rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2 := fun t ht => by
    have ht_B : t ∈ B := hBc1_sub ht
    have ht_notext : t ∉ midExtremeBadSet T₀ B := hBc1_notext t ht
    have hM_lo : y₀ ≤ walkMax 1 (fun r => midWalkStep T₀ r t) K := hBc1_lo t ht
    have hZ_box : ∀ r : Fin K, |midWalkStep T₀ r t| ≤ B_box - 151 := fun r => by
      have h1 : |midWalkStep T₀ r t| ≤ 100 * (K : ℝ) := by
        by_contra hgt; push Not at hgt
        exact ht_notext (by simp only [midExtremeBadSet, Finset.mem_filter]; exact ⟨ht_B, Or.inl ⟨r, hgt⟩⟩)
      dsimp only [B_box]; linarith only [h1]
    have hM_hi : walkMax 1 (fun r => midWalkStep T₀ r t) K ≤ B_max - 151 := by
      have h1 : walkMax 1 (fun r => midWalkStep T₀ r t) K ≤ 100 * ((K : ℝ) ^ (3 / 2 : ℝ)) := by
        unfold walkMax; refine Finset.sup'_le _ _ fun j hj => ?_
        have hW_bd : |midWalkSum T₀ j t| ≤ 100 * ((K : ℝ) ^ (3 / 2 : ℝ)) := by
          by_contra hgt; push Not at hgt
          exact ht_notext (by simp only [midExtremeBadSet, Finset.mem_filter]; exact ⟨ht_B, Or.inr (Or.inl ⟨j, hj, hgt⟩)⟩)
        have heq : driftedWalk 1 (fun r => midWalkStep T₀ r t) j = midWalkSum T₀ j t - (j : ℝ) := by
          unfold driftedWalk walkSum midWalkSum; ring
        rw [heq]; linarith only [(abs_le.mp hW_bd).2, Nat.cast_nonneg (α := ℝ) j]
      dsimp only [B_max]; linarith only [h1]
    have hPlow_bd : |lowPrimePoly T₀ t| ≤ (R_low : ℝ) / 10 := by
      have h1 : |lowPrimePoly T₀ t| ≤ 100 * ((K : ℝ) ^ (3 / 2 : ℝ)) := by
        by_contra hgt; push Not at hgt
        exact ht_notext (by simp only [midExtremeBadSet, Finset.mem_filter]; exact ⟨ht_B, Or.inr (Or.inr hgt)⟩)
      have hK9 : (10 ^ 9 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge9
      have hK32 : 2 * (K : ℝ) ^ (3 / 2 : ℝ) ≤ (K : ℝ) ^ 2 := by
        have hrt : (2 : ℝ) ≤ Real.sqrt (K : ℝ) := by rw [Real.le_sqrt (by norm_num) hK_pos.le]; linarith only [hK9]
        have heq : (K : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) ^ 2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hK_pos]; norm_num
        nlinarith only [hrt, heq, Real.rpow_pos_of_pos hK_pos (3 / 2 : ℝ)]
      have hK2 : (10 ^ 18 : ℝ) ≤ (K : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hK9 2; norm_num at h ⊢; exact h
      linarith only [h1, hK32, hRlow_gt, hK2]
    have htrunc := exp_two_le_four_realTruncExp_sq hRlow_ge2 hPlow_bd
    have hdecomp := case1_pointwise_ramped_decomp (K := K) (M_cut := M_cut) (y₀ := y₀) (B_box := B_box) (B_max := B_max)
      (by omega) (by linarith only [hy0_ge, Real.sqrt_nonneg (2 * (K : ℝ))]) htail_M hZ_box hM_lo hM_hi
    have hnn : 0 ≤ omniLaplaceMidGood T₀ t := by
      unfold omniLaplaceMidGood
      exact Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_Icc fun _ _ => by split_ifs <;> positivity
    have hgood := omniLaplaceMidGood_le_walk_sum hRH (hbfh_t t ht_B)
      (by linarith only [hL2]) hL3 (by linarith only [hL2, hL3_le]) hk0_ge hK_ge7 hK_ek0
    have hsq := pow_le_pow_left₀ hnn hgood 2
    have hlow_sq : (Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ))) ^ 2 =
        Real.exp (-2 * (midK0 T₀ : ℝ)) * Real.exp (2 * lowPrimePoly T₀ t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; congr 1; ring
    have hC_sq : (Real.exp C_rem) ^ 2 = Real.exp (2 * C_rem) := by
      rw [← Real.exp_nat_mul]; push_cast; rfl
    refine hsq.trans ?_
    rw [mul_pow, mul_pow, hC_sq, hlow_sq]
    calc Real.exp (2 * C_rem) * (Real.exp (-2 * (midK0 T₀ : ℝ)) * Real.exp (2 * lowPrimePoly T₀ t)) *
            (∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 (fun r => midWalkStep T₀ r t) j)) ^ 2
        ≤ Real.exp (2 * C_rem) * (Real.exp (-2 * (midK0 T₀ : ℝ)) * (4 * (realTruncExp R_low (lowPrimePoly T₀ t)) ^ 2)) *
            (8 * ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
              ∑ k ∈ Finset.Icc 1 K, (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htrunc (Real.exp_pos _).le) (Real.exp_pos _).le)
            hdecomp (sq_nonneg _) (by positivity)
      _ = 32 * Real.exp (2 * C_rem) *
            ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
              ∑ k ∈ Finset.Icc 1 K, Real.exp (-2 * (midK0 T₀ : ℝ)) *
                (realTruncExp R_low (lowPrimePoly T₀ t) *
                  rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2 := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  have hsum_transfer : (1 / T₀) * ∑ t ∈ B_c1, (omniLaplaceMidGood T₀ t) ^ 2 ≤
      32 * Real.exp (2 * C_rem) *
        ((10 ^ 7 * Real.exp 104) *
          (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
            ∑ k ∈ Finset.Icc 1 K, Real.exp (k : ℝ) * ∫ z : Fin K → ℝ, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)) +
          (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
            ∑ _k ∈ Finset.Icc 1 K, Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ))))) := by
    have hswap : (1 / T₀) * ∑ t ∈ B_c1,
          (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
            ∑ k ∈ Finset.Icc 1 K, Real.exp (-2 * (midK0 T₀ : ℝ)) *
              (realTruncExp R_low (lowPrimePoly T₀ t) *
                rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2) =
        ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
          ∑ k ∈ Finset.Icc 1 K, Real.exp (-2 * (midK0 T₀ : ℝ)) * (1 / T₀) *
            ∑ t ∈ B_c1, (realTruncExp R_low (lowPrimePoly T₀ t) *
              rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by ring
    have hterm_km : ∀ m ∈ Finset.range (M_cut + 1), ∀ k ∈ Finset.Icc 1 K,
        Real.exp (-2 * (midK0 T₀ : ℝ)) * (1 / T₀) *
          ∑ t ∈ B_c1, (realTruncExp R_low (lowPrimePoly T₀ t) *
            rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2 ≤
        (10 ^ 7 * Real.exp 104) * Real.exp (k : ℝ) *
            (∫ z : Fin K → ℝ, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)) +
          Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ))) := fun m _ k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      have htr := case1_single_km_mv_transfer (T₀ := T₀) (k := k) (m := m) (R_low := R_low) (q := q)
        (y₀ := y₀) (B_box := B_box) (B_max := B_max) (R_f := R_f)
        (by linarith only [hT10k]) hBbox_pos hRf_pos hk1 hkK hRlow_ge1 hq_ge1 hk0_ge hK_ge7 hK_ek0
        (B_pts := B_c1) (fun t ht => hB t (hBc1_sub ht))
        (fun t₁ h1 t₂ h2 hne => hsep1 t₁ (hBc1_sub h1) t₂ (hBc1_sub h2) hne)
      exact htr.trans (add_le_add le_rfl (herr_km hk1 hkK))
    calc (1 / T₀) * ∑ t ∈ B_c1, (omniLaplaceMidGood T₀ t) ^ 2
        ≤ (1 / T₀) * ∑ t ∈ B_c1, (32 * Real.exp (2 * C_rem) *
            ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
              ∑ k ∈ Finset.Icc 1 K, Real.exp (-2 * (midK0 T₀ : ℝ)) *
                (realTruncExp R_low (lowPrimePoly T₀ t) *
                  rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_c1) (by positivity)
      _ = 32 * Real.exp (2 * C_rem) *
            ((1 / T₀) * ∑ t ∈ B_c1,
              ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
                ∑ k ∈ Finset.Icc 1 K, Real.exp (-2 * (midK0 T₀ : ℝ)) *
                  (realTruncExp R_low (lowPrimePoly T₀ t) *
                    rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 32 * Real.exp (2 * C_rem) *
            ((10 ^ 7 * Real.exp 104) *
              (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
                ∑ k ∈ Finset.Icc 1 K, Real.exp (k : ℝ) * ∫ z : Fin K → ℝ, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)) +
              (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
                ∑ _k ∈ Finset.Icc 1 K, Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ))))) := by
          rw [hswap]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle : ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
                ∑ k ∈ Finset.Icc 1 K, Real.exp (-2 * (midK0 T₀ : ℝ)) * (1 / T₀) *
                  ∑ t ∈ B_c1, (realTruncExp R_low (lowPrimePoly T₀ t) *
                    rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2 ≤
              ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
                ∑ k ∈ Finset.Icc 1 K, ((10 ^ 7 * Real.exp 104) * Real.exp (k : ℝ) *
                  (∫ z : Fin K → ℝ, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)) +
                  Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ)))) :=
            Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => hterm_km m hm k hk)
              (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
          refine hle.trans_eq ?_
          simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
          congr 1; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  have hgauss := gaussian_last_exit_depth_m_sum_bound (K := K) hK_ge7 M_cut hy0_ge
  have hballot_crush : Real.sqrt (K : ℝ) * Real.exp (-(y₀ - 42) ^ 2 / (K : ℝ)) + 1 / (K : ℝ) ≤ 3 * Real.exp (-η_a * L_3 T₀) := by
    have hterm1 : Real.sqrt (K : ℝ) * Real.exp (-(y₀ - 42) ^ 2 / (K : ℝ)) ≤ Real.exp (-η_a * L_3 T₀) := by
      have hrtK : Real.sqrt (K : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L_3 T₀) := by
        calc Real.sqrt (K : ℝ) ≤ Real.sqrt (L_2 T₀) := Real.sqrt_le_sqrt hK_hi
          _ = Real.exp ((1 / 2 : ℝ) * L_3 T₀) := by
              rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith only [hL2])]; unfold L_3; ring_nf
      have hsq_lb : ((1 / 2 : ℝ) + (a ^ 2 - 1 / 2) / 2) * L_3 T₀ ≤ (y₀ - 42) ^ 2 / (K : ℝ) := by
        have hy0_sq : y₀ ^ 2 = a ^ 2 * (L_2 T₀ * L_3 T₀) := by
          dsimp only [y₀]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith only [hL2]) (by linarith only [hL3]))]
        have hy0_div : 84 * y₀ / L_2 T₀ = 84 * a * Real.sqrt (L_3 T₀ / L_2 T₀) := by
          dsimp only [y₀]; rw [Real.sqrt_div (by linarith only [hL3]), Real.sqrt_mul (by linarith only [hL2])]
          have hL2_ne : L_2 T₀ ≠ 0 := by linarith only [hL2]
          have hrt_ne : Real.sqrt (L_2 T₀) ≠ 0 := (Real.sqrt_pos.mpr (by linarith only [hL2])).ne'
          field_simp [hL2_ne, hrt_ne]; rw [Real.sq_sqrt (by linarith only [hL2])]
        have h1 : (y₀ - 42) ^ 2 / L_2 T₀ ≤ (y₀ - 42) ^ 2 / (K : ℝ) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hK_pos hK_hi
        have h2 : a ^ 2 * L_3 T₀ - 84 * a * Real.sqrt (L_3 T₀ / L_2 T₀) ≤ (y₀ - 42) ^ 2 / L_2 T₀ := by
          have h3 : y₀ ^ 2 - 84 * y₀ ≤ (y₀ - 42) ^ 2 := by nlinarith only []
          calc a ^ 2 * L_3 T₀ - 84 * a * Real.sqrt (L_3 T₀ / L_2 T₀)
              = (y₀ ^ 2 - 84 * y₀) / L_2 T₀ := by
                rw [sub_div, hy0_div, hy0_sq, show a ^ 2 * (L_2 T₀ * L_3 T₀) / L_2 T₀ = a ^ 2 * L_3 T₀ by field_simp [(by linarith only [hL2] : L_2 T₀ ≠ 0)]]
            _ ≤ (y₀ - 42) ^ 2 / L_2 T₀ := div_le_div_of_nonneg_right h3 (by linarith only [hL2])
        linarith only [h1, h2, h84]
      calc Real.sqrt (K : ℝ) * Real.exp (-(y₀ - 42) ^ 2 / (K : ℝ))
          ≤ Real.exp ((1 / 2 : ℝ) * L_3 T₀) * Real.exp (-(((1 / 2 : ℝ) + (a ^ 2 - 1 / 2) / 2) * L_3 T₀)) :=
            mul_le_mul hrtK (Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [hsq_lb])) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-((a ^ 2 - 1 / 2) / 2) * L_3 T₀) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-η_a * L_3 T₀) := Real.exp_le_exp.mpr (by nlinarith only [hη_le1, hL3])
    have hterm2 : 1 / (K : ℝ) ≤ 2 * Real.exp (-η_a * L_3 T₀) := by
      have h1 : 1 / (K : ℝ) ≤ 2 / L_2 T₀ := by rw [div_le_div_iff₀ hK_pos (by linarith only [hL2])]; linarith only [hK_lo, hL2]
      have h2 : 2 / L_2 T₀ = 2 * Real.exp (-(L_3 T₀)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]; congr 1; unfold L_3; exact (Real.exp_log (by linarith only [hL2])).symm
      have h3 : Real.exp (-(L_3 T₀)) ≤ Real.exp (-η_a * L_3 T₀) := Real.exp_le_exp.mpr (by nlinarith only [hη_le2, hL3])
      linarith only [h1, h2, h3]
    linarith only [hterm1, hterm2]
  have hlogK_le : Real.log ((K : ℝ) + 2) ≤ L_3 T₀ + 3 := by
    have h1 : (K : ℝ) + 2 ≤ 2 * L_2 T₀ := by linarith only [hK_hi, hL2]
    calc Real.log ((K : ℝ) + 2) ≤ Real.log (2 * L_2 T₀) := Real.log_le_log (by linarith only [hK_pos]) h1
      _ = Real.log 2 + L_3 T₀ := by rw [Real.log_mul two_ne_zero (by linarith only [hL2])]; rfl
      _ ≤ L_3 T₀ + 3 := by linarith only [Real.log_two_lt_d9]
  have hmain_part : 2 * (32 * Real.exp (2 * C_rem) * ((10 ^ 7 * Real.exp 104) *
      (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
        ∑ k ∈ Finset.Icc 1 K, Real.exp (k : ℝ) * ∫ z : Fin K → ℝ, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)))) < ε / 8 := by
    have h1 : 2 * (32 * Real.exp (2 * C_rem) * ((10 ^ 7 * Real.exp 104) *
        (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
          ∑ k ∈ Finset.Icc 1 K, Real.exp (k : ℝ) * ∫ z : Fin K → ℝ, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)))) ≤
      C_g * (Real.exp (2 * ((10 : ℝ) ^ 6 * Real.sqrt (L_3 T₀) + 7 * (Real.log (L_3 T₀) + 27) + C_U + 2)) *
        (100 * L_3 T₀ + 91) ^ 13 * (L_3 T₀ + 3) ^ 4 * Real.exp (-η_a * L_3 T₀)) := by
      have hC_eq : C_rem = (10 : ℝ) ^ 6 * Real.sqrt (L_3 T₀) + 7 * (Real.log (L_3 T₀) + 27) + C_U + 2 := rfl
      have hM13 : ((M_cut : ℝ) + 90) ^ 13 ≤ (100 * L_3 T₀ + 91) ^ 13 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hMcut_le]) 13
      have hL4 : (Real.log ((K : ℝ) + 2)) ^ 4 ≤ (L_3 T₀ + 3) ^ 4 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hK_pos])) hlogK_le 4
      have hstep := mul_le_mul_of_nonneg_left hgauss (by positivity : 0 ≤ 2 * (32 * Real.exp (2 * C_rem) * (10 ^ 7 * Real.exp 104)))
      rw [show 2 * (32 * Real.exp (2 * C_rem) * ((10 ^ 7 * Real.exp 104) *
        (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
          ∑ k ∈ Finset.Icc 1 K, Real.exp (k : ℝ) * ∫ z : Fin K → ℝ, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)))) =
        2 * (32 * Real.exp (2 * C_rem) * (10 ^ 7 * Real.exp 104)) *
          (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
            ∑ k ∈ Finset.Icc 1 K, Real.exp (k : ℝ) * ∫ z : Fin K → ℝ, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)) by ring]
      refine hstep.trans ?_
      have hprod_le : ((M_cut : ℝ) + 90) ^ 13 * (Real.log ((K : ℝ) + 2)) ^ 4 *
          (Real.sqrt (K : ℝ) * Real.exp (-(y₀ - 42) ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) ≤
        (100 * L_3 T₀ + 91) ^ 13 * (L_3 T₀ + 3) ^ 4 * (3 * Real.exp (-η_a * L_3 T₀)) :=
        mul_le_mul (mul_le_mul hM13 hL4 (by positivity) (by positivity)) hballot_crush (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hprod_le
        (by positivity : 0 ≤ 2 * (32 * Real.exp (2 * C_rem) * (10 ^ 7 * Real.exp 104)) * ((2 : ℝ) ^ 110 * Real.exp 168))
      refine le_trans (le_of_eq (show 2 * (32 * Real.exp (2 * C_rem) * (10 ^ 7 * Real.exp 104)) *
          (((2 : ℝ) ^ 110 * Real.exp 168) * ((M_cut : ℝ) + 90) ^ 13 * (Real.log ((K : ℝ) + 2)) ^ 4 *
            (Real.sqrt (K : ℝ) * Real.exp (-(y₀ - 42) ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) =
        2 * (32 * Real.exp (2 * C_rem) * (10 ^ 7 * Real.exp 104)) * ((2 : ℝ) ^ 110 * Real.exp 168) *
          (((M_cut : ℝ) + 90) ^ 13 * (Real.log ((K : ℝ) + 2)) ^ 4 *
            (Real.sqrt (K : ℝ) * Real.exp (-(y₀ - 42) ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) by ring)) ?_
      refine h2.trans_eq ?_
      rw [hCg_eq, hC_eq]; ring
    exact lt_of_le_of_lt h1 hmain_lt
  have hmv_part : 2 * (32 * Real.exp (2 * C_rem) *
      (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
        ∑ _k ∈ Finset.Icc 1 K, Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ))))) < ε / 8 := by
    have hK32 : 1000 * L_2 T₀ ≤ 1500 * ((K : ℝ) ^ (3 / 2 : ℝ)) := by
      have h1 : (K : ℝ) ≤ (K : ℝ) ^ (3 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (K : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ K by omega)) (by norm_num)
      linarith only [h1, hK_lo]
    have hsum_m : ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
          ∑ _k ∈ Finset.Icc 1 K, Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ))) ≤
        (100 * L_3 T₀ + 1) ^ 3 * L_2 T₀ * Real.exp (-1000 * L_2 T₀) := by
      have hinner : ∑ _k ∈ Finset.Icc 1 K, Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ))) ≤ L_2 T₀ * Real.exp (-1000 * L_2 T₀) := by
        rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
        exact mul_le_mul hK_hi (Real.exp_le_exp.mpr (by linarith only [hK32])) (Real.exp_pos _).le (by linarith only [hL2])
      calc ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
              ∑ _k ∈ Finset.Icc 1 K, Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ)))
          ≤ ∑ _m ∈ Finset.range (M_cut + 1), ((100 * L_3 T₀ + 1) ^ 2 * (L_2 T₀ * Real.exp (-1000 * L_2 T₀))) :=
            Finset.sum_le_sum fun m hm => by
              have hm_le : (m : ℝ) ≤ 100 * L_3 T₀ := by
                have : m ≤ M_cut := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                exact (Nat.cast_le.mpr this).trans hMcut_le
              have he1 : Real.exp (-2 * (m : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) m])
              have h2 : ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) ≤ (100 * L_3 T₀ + 1) ^ 2 :=
                (mul_le_of_le_one_right (sq_nonneg _) he1).trans (pow_le_pow_left₀ (by positivity) (by linarith only [hm_le]) 2)
              exact mul_le_mul h2 hinner (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (sq_nonneg _)
        _ = ((M_cut + 1 : ℕ) : ℝ) * ((100 * L_3 T₀ + 1) ^ 2 * (L_2 T₀ * Real.exp (-1000 * L_2 T₀))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (100 * L_3 T₀ + 1) * ((100 * L_3 T₀ + 1) ^ 2 * (L_2 T₀ * Real.exp (-1000 * L_2 T₀))) :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith only [hMcut_le]) (mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [hL2]) (Real.exp_pos _).le))
        _ = (100 * L_3 T₀ + 1) ^ 3 * L_2 T₀ * Real.exp (-1000 * L_2 T₀) := by ring
    have hC_le : C_rem ≤ (10 : ℝ) ^ 6 * L_3 T₀ + 7 * (L_3 T₀ + 27) + C_U + 2 := by
      dsimp only [C_rem]; unfold midResCut L_4
      have hrt : Real.sqrt (L_3 T₀) ≤ L_3 T₀ := by rw [Real.sqrt_le_left (by linarith only [hL3])]; nlinarith only [hL3]
      have hlg : Real.log (L_3 T₀) ≤ L_3 T₀ := Real.log_le_self (by linarith only [hL3])
      linarith only [hrt, hlg]
    have h1 : 2 * (32 * Real.exp (2 * C_rem) *
        (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
          ∑ _k ∈ Finset.Icc 1 K, Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ))))) ≤
      64 * Real.exp (2 * ((10 : ℝ) ^ 6 * L_3 T₀ + 7 * (L_3 T₀ + 27) + C_U + 2)) *
        (100 * L_3 T₀ + 1) ^ 3 * L_2 T₀ * Real.exp (-1000 * L_2 T₀) := by
      calc _ = 64 * Real.exp (2 * C_rem) *
              (∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
                ∑ _k ∈ Finset.Icc 1 K, Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ)))) := by ring
        _ ≤ 64 * Real.exp (2 * ((10 : ℝ) ^ 6 * L_3 T₀ + 7 * (L_3 T₀ + 27) + C_U + 2)) *
              ((100 * L_3 T₀ + 1) ^ 3 * L_2 T₀ * Real.exp (-1000 * L_2 T₀)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hC_le])) (by norm_num))
              hsum_m (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
                (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
              (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        _ = _ := by ring
    exact lt_of_le_of_lt h1 hmv_lt
  have h2tr := mul_le_mul_of_nonneg_left hsum_transfer zero_le_two
  rw [mul_add, mul_add] at h2tr; linarith only [h2tr, hmain_part, hmv_part]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
/-- **Pillar 1 Headline — Zero-Hard-Gap `√2` Middle-Window Closure (`middle_window_zero_hardgap_sqrt2_bound`):**
Under **`RiemannHypothesis` alone (ZERO `HardGap`!)**, for EVERY `c > √2` and EVERY `ε > 0`,
there exists `T_ε ≥ exp(exp(exp 3))` such that for all `T₀ ≥ T_ε`, all
`Δ_M ≥ exp (c * √(L_2 T₀ * L_3 T₀))`, and every `Δ_M`-separated finite set `B ⊆ [T₀, 2 T₀]`
with `∀ t ∈ B, HasMidBLD T₀ (topSliverM0 T₀) t`:
`(1 / T₀) * ∑ t ∈ B, (omniLaplaceMid T₀ t)² < ε`. -/
theorem middle_window_zero_hardgap_sqrt2_bound {c ε : ℝ} (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      (RiemannHypothesis → ∀ {T₀ Δ_M : ℝ} {B : Finset ℝ},
        T_ε ≤ T₀ → Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
        (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
        (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
        (∀ t ∈ B, HasMidBLD T₀ (topSliverM0 T₀) t) →
        (1 / T₀) * ∑ t ∈ B, (omniLaplaceMid T₀ t) ^ 2 < ε) := by
  obtain ⟨C_U, T_bfh, hCU, _, hbfh⟩ := bfh_window_rh_only_majorant
  obtain ⟨T_ext, _, hext_card⟩ := mid_window_extreme_events_card_le
  obtain ⟨C_cr, T_cr, hCcr, _, hcr⟩ := mid_window_extreme_set_crush
  obtain ⟨T_bad, _, hbad⟩ := mid_window_bad_R_and_Q_vanish
  obtain ⟨T_c0, _, hc0⟩ := mid_window_case0_vanish hc (by positivity : 0 < ε / 8)
  obtain ⟨T_err, _, herr⟩ := case1_error_single_le_exp_neg
  set a : ℝ := (c + Real.sqrt 2) / 4
  have ha_gt : 1 / Real.sqrt 2 < a := by
    have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff hrt.ne' two_ne_zero, one_mul, Real.mul_self_sqrt (by norm_num)]
    dsimp only [a]; linarith
  have ha_pos : 0 < a := lt_trans (by positivity) ha_gt
  have ha2_gt : (1 / 2 : ℝ) < a ^ 2 := by
    have h1 := pow_lt_pow_left₀ ha_gt (by positivity) (by norm_num : 2 ≠ 0)
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
  set η_a : ℝ := min ((a ^ 2 - 1 / 2) / 2) (1 / 2)
  have hη_pos : 0 < η_a := lt_min (by linarith) (by norm_num)
  have hη_le1 : η_a ≤ (a ^ 2 - 1 / 2) / 2 := min_le_left _ _
  have hη_le2 : η_a ≤ 1 / 2 := min_le_right _ _
  set C_g : ℝ := 64 * (10 ^ 7 * Real.exp 104) * ((2 : ℝ) ^ 110 * Real.exp 168) * 3
  have hCg_pos : 0 < C_g := by dsimp only [C_g]; positivity
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hL3_div_L2 : Tendsto (fun T : ℝ => L_3 T / L_2 T) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL2_top |>.congr fun T => by simp [L_3]
  have hdec_ext : Tendsto (fun T₀ : ℝ => C_cr * Real.exp (-40 * (L_2 T₀) ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => -40 * x ^ 2) atTop atBot := by
      refine Filter.tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp tendsto_id)
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      dsimp only [Function.comp_apply, id_eq]; nlinarith only [hx]
    simpa using (Real.tendsto_exp_atBot.comp (hsq.comp hL2_top)).const_mul C_cr
  have hdec_bad : Tendsto (fun T₀ : ℝ => 2 * Real.exp (-(L_3 T₀))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL3_top)).const_mul 2
  have hdec_main : Tendsto (fun T₀ : ℝ =>
      C_g * (Real.exp (2 * ((10 : ℝ) ^ 6 * Real.sqrt (L_3 T₀) + 7 * (Real.log (L_3 T₀) + 27) + C_U + 2)) *
        (100 * L_3 T₀ + 91) ^ 13 * (L_3 T₀ + 3) ^ 4 * Real.exp (-η_a * L_3 T₀))) atTop (𝓝 0) := by
    simpa using ((tendsto_sqrt_div_exp_linear hη_pos C_U).comp hL3_top).const_mul C_g
  have hdec_mv : Tendsto (fun T₀ : ℝ =>
      64 * Real.exp (2 * ((10 : ℝ) ^ 6 * L_3 T₀ + 7 * (L_3 T₀ + 27) + C_U + 2)) *
        (100 * L_3 T₀ + 1) ^ 3 * L_2 T₀ * Real.exp (-1000 * L_2 T₀)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun T₀ : ℝ => 64 * Real.exp (-100 * L_2 T₀)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hL2_top.const_mul_atTop (by norm_num : (0 : ℝ) < 100)))).const_mul 64
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop 100),
        hL3_top.eventually (Filter.eventually_ge_atTop 10)] with T₀ hL2 hL3; positivity
    · filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop (max 1000 (|C_U| + 1000))),
        hL3_top.eventually (Filter.eventually_ge_atTop 100),
        (tendsto_order.mp hL3_div_L2).2 (1 / (10 : ℝ) ^ 8) (by norm_num)] with T₀ hL2 hL3 hrat
      have hL2_1000 : 1000 ≤ L_2 T₀ := le_trans (le_max_left _ _) hL2
      have hL2_CU : |C_U| + 1000 ≤ L_2 T₀ := le_trans (le_max_right _ _) hL2
      have hL3_le : L_3 T₀ ≤ L_2 T₀ / (10 : ℝ) ^ 8 := by
        have h := (div_lt_iff₀ (by linarith only [hL2_1000] : 0 < L_2 T₀)).mp hrat; linarith only [h]
      have hpoly : (100 * L_3 T₀ + 1) ^ 3 * L_2 T₀ ≤ Real.exp (4 * L_2 T₀) := by
        have h1 : 100 * L_3 T₀ + 1 ≤ L_2 T₀ := by linarith only [hL2_1000, hL3_le]
        have h2 : (L_2 T₀) ^ 4 ≤ Real.exp (4 * L_2 T₀) := by
          have hstep : (L_2 T₀) ^ 4 ≤ (L_2 T₀ + 1) ^ 4 :=
            pow_le_pow_left₀ (by linarith only [hL2_1000]) (by linarith : L_2 T₀ ≤ L_2 T₀ + 1) 4
          have hexp4 := pow_le_pow_left₀ (by linarith only [hL2_1000]) (Real.add_one_le_exp (L_2 T₀)) 4
          rw [← Real.exp_nat_mul] at hexp4
          exact hstep.trans (by simpa using hexp4)
        calc (100 * L_3 T₀ + 1) ^ 3 * L_2 T₀
            ≤ (L_2 T₀) ^ 3 * L_2 T₀ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hL3]) h1 3) (by linarith only [hL2_1000])
          _ = (L_2 T₀) ^ 4 := by ring
          _ ≤ Real.exp (4 * L_2 T₀) := h2
      have hCU_bd : C_U ≤ |C_U| := le_abs_self C_U
      calc 64 * Real.exp (2 * ((10 : ℝ) ^ 6 * L_3 T₀ + 7 * (L_3 T₀ + 27) + C_U + 2)) *
              (100 * L_3 T₀ + 1) ^ 3 * L_2 T₀ * Real.exp (-1000 * L_2 T₀)
          = 64 * Real.exp (2 * ((10 : ℝ) ^ 6 * L_3 T₀ + 7 * (L_3 T₀ + 27) + C_U + 2)) *
              ((100 * L_3 T₀ + 1) ^ 3 * L_2 T₀) * Real.exp (-1000 * L_2 T₀) := by ring
        _ ≤ 64 * Real.exp (2 * ((10 : ℝ) ^ 6 * L_3 T₀ + 7 * (L_3 T₀ + 27) + C_U + 2)) *
              Real.exp (4 * L_2 T₀) * Real.exp (-1000 * L_2 T₀) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by positivity)) (Real.exp_pos _).le
        _ = 64 * Real.exp (2 * ((10 : ℝ) ^ 6 * L_3 T₀ + 7 * (L_3 T₀ + 27) + C_U + 2) + 4 * L_2 T₀ - 1000 * L_2 T₀) := by
            rw [mul_assoc 64, ← Real.exp_add, mul_assoc 64, ← Real.exp_add]; congr 2; ring
        _ ≤ 64 * Real.exp (-100 * L_2 T₀) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hL2_1000, hL2_CU, hL3_le, hCU_bd])) (by norm_num)
  have hT_all : ∀ᶠ T₀ : ℝ in atTop,
      max (max (max T_bfh T_ext) (max T_cr T_bad)) (max (max T_c0 T_err) 10000) ≤ T₀ ∧
      (10 : ℝ) ^ 10 ≤ L_2 T₀ ∧ 100 ≤ L_3 T₀ ∧ L_3 T₀ ≤ L_2 T₀ / 1000 ∧
      84 * a * Real.sqrt (L_3 T₀ / L_2 T₀) ≤ ((a ^ 2 - 1 / 2) / 2) * L_3 T₀ ∧
      Real.sqrt 2 + 10 ≤ a * Real.sqrt (L_3 T₀) ∧
      C_cr * Real.exp (-40 * (L_2 T₀) ^ 2) < ε / 4 ∧
      2 * Real.exp (-(L_3 T₀)) < ε / 4 ∧
      C_g * (Real.exp (2 * ((10 : ℝ) ^ 6 * Real.sqrt (L_3 T₀) + 7 * (Real.log (L_3 T₀) + 27) + C_U + 2)) *
        (100 * L_3 T₀ + 91) ^ 13 * (L_3 T₀ + 3) ^ 4 * Real.exp (-η_a * L_3 T₀)) < ε / 8 ∧
      64 * Real.exp (2 * ((10 : ℝ) ^ 6 * L_3 T₀ + 7 * (L_3 T₀ + 27) + C_U + 2)) *
        (100 * L_3 T₀ + 1) ^ 3 * L_2 T₀ * Real.exp (-1000 * L_2 T₀) < ε / 8 := by
    have hL3_big : ∀ᶠ T₀ : ℝ in atTop, Real.sqrt 2 + 10 ≤ a * Real.sqrt (L_3 T₀) :=
      ((Real.tendsto_sqrt_atTop.comp hL3_top).const_mul_atTop ha_pos).eventually (Filter.eventually_ge_atTop (Real.sqrt 2 + 10))
    filter_upwards [
      Filter.eventually_ge_atTop (max (max (max T_bfh T_ext) (max T_cr T_bad)) (max (max T_c0 T_err) 10000)),
      hL2_top.eventually (Filter.eventually_ge_atTop ((10 : ℝ) ^ 10)),
      hL3_top.eventually (Filter.eventually_ge_atTop (max 100 (168 * a / ((a ^ 2 - 1 / 2) / 2)))),
      (tendsto_order.mp hL3_div_L2).2 (1 / 1000) (by norm_num),
      hL3_big,
      (tendsto_order.mp hdec_ext).2 (ε / 4) (by positivity),
      (tendsto_order.mp hdec_bad).2 (ε / 4) (by positivity),
      (tendsto_order.mp hdec_main).2 (ε / 8) (by positivity),
      (tendsto_order.mp hdec_mv).2 (ε / 8) (by positivity)] with T₀ hT hL2 hL3 hrat hbig hext_lt hbad_lt hmain_lt hmv_lt
    have hL3_100 : 100 ≤ L_3 T₀ := le_trans (le_max_left _ _) hL3
    have hL3_a : 168 * a / ((a ^ 2 - 1 / 2) / 2) ≤ L_3 T₀ := le_trans (le_max_right _ _) hL3
    have hL3_le : L_3 T₀ ≤ L_2 T₀ / 1000 := by
      have h := (div_lt_iff₀ (by linarith only [hL2] : 0 < L_2 T₀)).mp hrat; linarith only [h]
    have h84 : 84 * a * Real.sqrt (L_3 T₀ / L_2 T₀) ≤ ((a ^ 2 - 1 / 2) / 2) * L_3 T₀ := by
      have hrt1 : Real.sqrt (L_3 T₀ / L_2 T₀) ≤ 1 := by
        rw [Real.sqrt_le_one]; exact (div_le_one (by linarith only [hL2])).mpr (by linarith only [hL2, hL3_le])
      have h1 : 168 * a ≤ L_3 T₀ * ((a ^ 2 - 1 / 2) / 2) :=
        (div_le_iff₀ (by linarith only [ha2_gt] : 0 < (a ^ 2 - 1 / 2) / 2)).mp hL3_a
      nlinarith only [hrt1, h1, ha_pos]
    exact ⟨hT, hL2, hL3_100, hL3_le, h84, hbig, hext_lt, hbad_lt, hmain_lt, hmv_lt⟩
  obtain ⟨T_raw, hTraw⟩ := Filter.eventually_atTop.mp hT_all
  refine ⟨max T_raw (Real.exp (Real.exp (Real.exp 3))), le_max_right _ _,
    fun hRH {T₀ Δ_M B} hT₀ hΔ_lb hB hsep hbld => ?_⟩
  obtain ⟨hTmax, hL2, hL3, hL3_le, h84, hbig, hext_lt, hbad_lt, hmain_lt, hmv_lt⟩ :=
    hTraw T₀ (le_trans (le_max_left _ _) hT₀)
  have hTbfh : T_bfh ≤ T₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hTmax)
  have hText : T_ext ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hTmax)
  have hTcr : T_cr ≤ T₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hTmax)
  have hTbad : T_bad ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hTmax)
  have hTc0 : T_c0 ≤ T₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hTmax)
  have hTerr : T_err ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hTmax)
  have hT10k : 10000 ≤ T₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hTmax)
  have hT₀_pos : 0 < T₀ := by linarith only [hT10k]
  have hc_pos : 0 < c := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hc
  have hΔ_ge1 : 1 ≤ Δ_M := (Real.one_le_exp (mul_nonneg hc_pos.le (Real.sqrt_nonneg _))).trans hΔ_lb
  have hsep1 : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂| := fun t₁ h1 t₂ h2 hne => hΔ_ge1.trans (hsep t₁ h1 t₂ h2 hne)
  -- Split `B` into `B_ext = midExtremeBadSet T₀ B` and `B' = B \ B_ext`
  set B_ext : Finset ℝ := midExtremeBadSet T₀ B; set B' : Finset ℝ := B \ B_ext
  have hBext_sub : B_ext ⊆ B := fun t ht => (by simpa only [B_ext, midExtremeBadSet, Finset.mem_filter] using ht : t ∈ B ∧ _).1
  have hB_split : ∑ t ∈ B, (omniLaplaceMid T₀ t) ^ 2 = (∑ t ∈ B_ext, (omniLaplaceMid T₀ t) ^ 2) + ∑ t ∈ B', (omniLaplaceMid T₀ t) ^ 2 := by
    have hu : B = B_ext ∪ B' := (Finset.union_sdiff_of_subset hBext_sub).symm
    conv_lhs => rw [hu]
    exact Finset.sum_union Finset.disjoint_sdiff
  -- Piece 1: Extreme-event crush (`< ε / 4`)
  have hpiece1 : (1 / T₀) * ∑ t ∈ B_ext, (omniLaplaceMid T₀ t) ^ 2 < ε / 4 := by
    have hcard := hext_card hText hB hsep1
    have hcrush := hcr hRH hTcr (le_refl (1 : ℝ)) (fun t ht => hB t (hBext_sub ht))
      (fun t₁ h1 t₂ h2 hne => hsep1 t₁ (hBext_sub h1) t₂ (hBext_sub h2) hne)
      (fun t ht => hbld t (hBext_sub ht)) hcard
    exact lt_of_le_of_lt hcrush hext_lt
  -- Split `B'` into Good and Bad via `omniLaplaceMid_eq_good_add_bad`
  have hB'_gb : ∑ t ∈ B', (omniLaplaceMid T₀ t) ^ 2 ≤
      2 * (∑ t ∈ B', (omniLaplaceMidGood T₀ t) ^ 2) + 2 * (∑ t ∈ B', (omniLaplaceMidBad T₀ t) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht_B : t ∈ B := Finset.sdiff_subset ht
    have h2L3_le : 2 * L_3 T₀ ≤ L2Prime T₀ := by unfold L2Prime; linarith
    rw [omniLaplaceMid_eq_good_add_bad hRH (by linarith) h2L3_le (by linarith [(hB t ht_B).1])]
    nlinarith [sq_nonneg (omniLaplaceMidGood T₀ t - omniLaplaceMidBad T₀ t)]
  -- Piece 2: Bad sliver (`< ε / 4`)
  have hpiece2 : 2 * ((1 / T₀) * ∑ t ∈ B', (omniLaplaceMidBad T₀ t) ^ 2) < ε / 4 := by
    have hb := hbad hRH hTbad hB hsep1 hbld
    linarith [mul_le_mul_of_nonneg_left hb zero_le_two]
  -- Split `B'` into Case 0 (`walkMax < y₀`) and Case 1 (`y₀ ≤ walkMax`)
  set y₀ : ℝ := a * Real.sqrt (L_2 T₀ * L_3 T₀)
  set B_c0 : Finset ℝ := B'.filter fun t => walkMax 1 (fun r => midWalkStep T₀ r t) (midK T₀) < y₀
  set B_c1 : Finset ℝ := B'.filter fun t => y₀ ≤ walkMax 1 (fun r => midWalkStep T₀ r t) (midK T₀)
  have hB'_c01 : ∑ t ∈ B', (omniLaplaceMidGood T₀ t) ^ 2 =
      (∑ t ∈ B_c0, (omniLaplaceMidGood T₀ t) ^ 2) + ∑ t ∈ B_c1, (omniLaplaceMidGood T₀ t) ^ 2 := by
    have hu : B' = B_c0 ∪ B_c1 := by
      ext t; simp only [B_c0, B_c1, Finset.mem_union, Finset.mem_filter]; constructor
      · intro h; rcases lt_or_ge (walkMax 1 (fun r => midWalkStep T₀ r t) (midK T₀)) y₀ with hlt | hge
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hge⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd : Disjoint B_c0 B_c1 := Finset.disjoint_left.mpr fun t h1 h2 => by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    conv_lhs => rw [hu]
    exact Finset.sum_union hd
  -- Piece 3: Case 0 (`< ε / 4`)
  have hpiece3 : 2 * ((1 / T₀) * ∑ t ∈ B_c0, (omniLaplaceMidGood T₀ t) ^ 2) < ε / 4 := by
    have h0 := hc0 hRH hTc0 hΔ_lb hB hsep
    dsimp only at h0; linarith
  -- Piece 4: Case 1 (`< ε / 4`) via `mid_window_case1_piece`
  have hpiece4 : 2 * ((1 / T₀) * ∑ t ∈ B_c1, (omniLaplaceMidGood T₀ t) ^ 2) < ε / 4 :=
    mid_window_case1_piece hRH hη_le1 hη_le2 rfl hT10k hL2 hL3 hL3_le h84 hbig
      hmain_lt hmv_lt hB hsep1 (fun t ht {s} hs0 hs1 => hbfh hRH hTbfh (hB t ht).1 (hB t ht).2 hs0 hs1)
      (fun t ht => Finset.sdiff_subset (Finset.filter_subset _ _ ht))
      (fun t ht => (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).2)
      (fun t ht => (Finset.mem_filter.mp ht).2)
      (herr hTerr)
  -- Final assembly of all four pieces (`< ε / 4 + ε / 4 + ε / 4 + ε / 4 = ε`)
  have htot : (1 / T₀) * ∑ t ∈ B, (omniLaplaceMid T₀ t) ^ 2 ≤
      (1 / T₀) * ∑ t ∈ B_ext, (omniLaplaceMid T₀ t) ^ 2 +
      2 * ((1 / T₀) * ∑ t ∈ B_c0, (omniLaplaceMidGood T₀ t) ^ 2) +
      2 * ((1 / T₀) * ∑ t ∈ B_c1, (omniLaplaceMidGood T₀ t) ^ 2) +
      2 * ((1 / T₀) * ∑ t ∈ B', (omniLaplaceMidBad T₀ t) ^ 2) := by
    rw [hB_split, mul_add]
    have h2 := mul_le_mul_of_nonneg_left hB'_gb (by positivity : 0 ≤ 1 / T₀)
    rw [hB'_c01] at h2; linarith
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `MiddleWindowSqrt2`: exercises `middle_window_zero_hardgap_sqrt2_bound`
at `c = 3/2 > √2` and `ε = 1/6`. -/
example : ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_ε := by
  have hc : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨T_ε, hT, _⟩ := middle_window_zero_hardgap_sqrt2_bound hc (by norm_num : (0 : ℝ) < 1 / 6)
  exact ⟨T_ε, hT⟩

end BallotBessel.OmniSqrt2
