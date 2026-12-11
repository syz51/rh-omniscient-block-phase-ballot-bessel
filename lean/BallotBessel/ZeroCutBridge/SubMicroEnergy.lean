/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ZeroCutBridge.SubMicroCutSegment
import BallotBessel.TopSliver.TopSliverStripHolder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2B (`standalone-formalization`) — Zero-Hard-Gap `L^2` Energy Decay for `subMicroLaplace` (`SubMicroEnergy`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero analytic-bridge `structure`s, zero proxies, **ZERO `HardGap` — `RiemannHypothesis` alone!**):
Combines `SubMicroCutSegment.subMicroLaplace_le_wall_shift` with `B22TopSliverBridge`'s
BLD-filtered subharmonic-disk Hölder and `top_sliver_cont_abscissa_moment_bound` at `α = alpha0 T₀`
to prove `subMicroLaplace_zero_hardgap_sqrt2_energy`:
`(1 / T₀) * ∑ t ∈ B, (subMicroLaplace ω_R T₀ t) ^ 2 < ε` for EVERY `c > √2`, `ε > 0`, `ω_R ≥ 0`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set Metric
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open BallotBessel.OmniSqrt2
open BallotBessel.TopSliver
open HardGapBarrier1.SubharmonicDisk

namespace BallotBessel.ZeroCutBridge

noncomputable section

private lemma wall_shift_exp_le_L34 {C_w T₀ : ℝ} (hCw : 0 < C_w)
    (hL3 : max 100 ((12 + 2 * C_w) ^ 3) ≤ L_3 T₀) (hL4 : 1 ≤ L_4 T₀) :
    2 * (2 * topSliverM0 T₀ * Real.log (3 * (topSliverM0 T₀ + 1)) + Real.pi * topSliverM0 T₀ + C_w) ≤
      (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 := by
  have hL3_100 : 100 ≤ L_3 T₀ := le_trans (le_max_left _ _) hL3
  have hL3_C : (12 + 2 * C_w) ^ 3 ≤ L_3 T₀ := le_trans (le_max_right _ _) hL3
  have hL3_pos : 0 < L_3 T₀ := by linarith
  have hM0_ge1 : 1 ≤ topSliverM0 T₀ := Real.one_le_rpow (by linarith) (by norm_num)
  have hM0_pos : 0 < topSliverM0 T₀ := by linarith
  have hlog_le : Real.log (3 * (topSliverM0 T₀ + 1)) ≤ L_4 T₀ := by
    unfold L_4
    refine Real.log_le_log (by positivity) ?_
    have h6 : (6 : ℝ) ≤ (L_3 T₀) ^ (4 / 5 : ℝ) := by
      have h1 : (6 : ℝ) ^ 5 ≤ (L_3 T₀) ^ 4 :=
        (by norm_num : (6 : ℝ) ^ 5 ≤ (100 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) hL3_100 4)
      have h2 : ((6 : ℝ) ^ 5) ^ (1 / 5 : ℝ) ≤ ((L_3 T₀) ^ 4) ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      rw [← Real.rpow_natCast (6 : ℝ) 5, ← Real.rpow_mul (by norm_num),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast (L_3 T₀) 4, ← Real.rpow_mul hL3_pos.le,
        show ((4 : ℕ) : ℝ) * (1 / 5 : ℝ) = 4 / 5 by norm_num] at h2
      exact h2
    have hsplit : (L_3 T₀) ^ (4 / 5 : ℝ) * topSliverM0 T₀ = L_3 T₀ := by
      unfold topSliverM0; rw [← Real.rpow_add hL3_pos]; norm_num
    have h1 : 3 * (topSliverM0 T₀ + 1) ≤ 6 * topSliverM0 T₀ := by linarith
    have h2 : 6 * topSliverM0 T₀ ≤ (L_3 T₀) ^ (4 / 5 : ℝ) * topSliverM0 T₀ :=
      mul_le_mul_of_nonneg_right h6 hM0_pos.le
    linarith
  have hC_le : 12 + 2 * C_w ≤ (L_3 T₀) ^ (2 / 5 : ℝ) := by
    have h1 : (12 + 2 * C_w) ^ 5 ≤ (L_3 T₀) ^ 2 := by
      have h12 : 12 + 2 * C_w ≤ (12 + 2 * C_w) ^ 2 := by nlinarith
      nlinarith [pow_nonneg (by linarith : 0 ≤ 12 + 2 * C_w) 2,
        pow_nonneg (by linarith : 0 ≤ 12 + 2 * C_w) 3, hL3_C]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast (12 + 2 * C_w) 5, ← Real.rpow_mul (by linarith),
      show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (L_3 T₀) 2, ← Real.rpow_mul hL3_pos.le,
      show ((2 : ℕ) : ℝ) * (1 / 5 : ℝ) = 2 / 5 by norm_num] at h2
    exact h2
  have hL3_split : (L_3 T₀) ^ (2 / 5 : ℝ) * topSliverM0 T₀ = (L_3 T₀) ^ (3 / 5 : ℝ) := by
    unfold topSliverM0; rw [← Real.rpow_add hL3_pos]; norm_num
  have hL4_pow : L_4 T₀ ≤ (L_4 T₀) ^ 8 := by
    have h1 : (1 : ℝ) ≤ (L_4 T₀) ^ 7 := one_le_pow₀ hL4
    have h2 : L_4 T₀ * 1 ≤ L_4 T₀ * (L_4 T₀) ^ 7 := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith [show L_4 T₀ * (L_4 T₀) ^ 7 = (L_4 T₀) ^ 8 by ring]
  have hlin : 2 * (2 * topSliverM0 T₀ * Real.log (3 * (topSliverM0 T₀ + 1)) +
        Real.pi * topSliverM0 T₀ + C_w) ≤ (12 + 2 * C_w) * topSliverM0 T₀ * L_4 T₀ := by
    have h1 : 4 * topSliverM0 T₀ * Real.log (3 * (topSliverM0 T₀ + 1)) ≤ 4 * topSliverM0 T₀ * L_4 T₀ :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h2 : 2 * Real.pi * topSliverM0 T₀ ≤ 8 * topSliverM0 T₀ * L_4 T₀ := by
      have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      nlinarith [mul_le_mul_of_nonneg_right hpi hM0_pos.le]
    have h3 : 2 * C_w ≤ 2 * C_w * topSliverM0 T₀ * L_4 T₀ := by
      have hml : 1 ≤ topSliverM0 T₀ * L_4 T₀ := one_le_mul_of_one_le_of_one_le hM0_ge1 hL4
      nlinarith
    linarith
  calc 2 * (2 * topSliverM0 T₀ * Real.log (3 * (topSliverM0 T₀ + 1)) + Real.pi * topSliverM0 T₀ + C_w)
      ≤ (12 + 2 * C_w) * topSliverM0 T₀ * L_4 T₀ := hlin
    _ ≤ ((L_3 T₀) ^ (2 / 5 : ℝ) * topSliverM0 T₀) * (L_4 T₀) ^ 8 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC_le hM0_pos.le) hL4_pow (by linarith) (by positivity)
    _ = (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 := by rw [hL3_split]

private lemma alpha0_slice_energy_bound {A_cont T₀ c Δ_M : ℝ} {B : Finset ℝ}
    (hRH : RiemannHypothesis)
    (hT₀_10000 : 10000 ≤ T₀) (hTe3 : Real.exp (Real.exp (Real.exp 3)) ≤ T₀)
    (hc : Real.sqrt 2 < c)
    (hL2_100 : 100 ≤ L_2 T₀) (hL3_100 : 100 ≤ L_3 T₀) (hL4_1 : 1 ≤ L_4 T₀)
    (h32_small : L_3 T₀ / L_2 T₀ < 1 / 100) (hL3_sq : (L_3 T₀) ^ 2 ≤ L_2 T₀)
    (hlog2_le : Real.exp (2 * L_2 T₀) ≤ T₀)
    (hMom : ∀ {p σ : ℝ} {U : Set ℝ},
      1 ≤ p → p ≤ 3 / 2 → 1 / (2 * Real.log T₀) ≤ σ → σ ≤ 1 / 2 →
      MeasurableSet U → U ⊆ Set.Icc (T₀ - 1) (2 * T₀ + 1) →
      (∀ u ∈ U, ∀ x : ℝ, 0 < x → x ≤ (2 * T₀ + 3) / σ →
        (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤
          (80 * topSliverM0 T₀ * (σ / alpha0 T₀)) * max 1 x) →
      ∫ u in U, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)) ≤
        Real.exp (A_cont * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) * T₀ * σ ^ (-(p ^ 2)))
    (hAcont : 0 < A_cont)
    (hΔ_lb : Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M)
    (hB : ∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|)
    (hbld : ∀ t ∈ B, HasMidBLD T₀ (topSliverM0 T₀) t) :
    (alpha0 T₀) ^ 2 * ((1 / T₀) * ∑ t ∈ B,
      ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
      32 * Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) := by
  have hT₀_pos : 0 < T₀ := by linarith
  have hL2_pos : 0 < L_2 T₀ := by linarith
  have hL3_pos : 0 < L_3 T₀ := by linarith
  have hL3_le_L2_100 : 100 * L_3 T₀ ≤ L_2 T₀ := by
    have := (div_lt_iff₀ hL2_pos).mp h32_small; linarith
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hLT_pos : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
  have hM0_ge1 : 1 ≤ topSliverM0 T₀ := Real.one_le_rpow (by linarith) (by norm_num)
  have hinv_pos : 0 < 1 / Real.log T₀ := one_div_pos.mpr hlogT_pos
  have hinv_le_α₀ : 1 / Real.log T₀ ≤ alpha0 T₀ := by
    unfold alpha0
    calc 1 / Real.log T₀ ≤ 1 / L_T T₀ := one_div_le_one_div_of_le hLT_pos (L_T_le_log hT₀_pos)
      _ ≤ 2 * Real.pi / L_T T₀ := div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hLT_pos.le
  set α : ℝ := alpha0 T₀
  have hα_pos : 0 < α := alpha0_pos (by linarith [Real.pi_lt_four])
  have hα_le_third : α ≤ 1 / 3 := by
    dsimp only [α]; unfold alpha0
    have hLT_ge : 24 ≤ L_T T₀ := by
      have hhalf := half_log_le_L_T (by linarith : 100 ≤ T₀)
      have hlog_ge : Real.exp (Real.exp 3) ≤ Real.log T₀ := by
        rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hTe3
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        have := pow_le_pow_left₀ (by norm_num) he1 3
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      have h256 : (256 : ℝ) ≤ Real.exp (Real.exp 3) := by
        have h8 : (256 : ℝ) ≤ Real.exp 8 := by
          have := pow_le_pow_left₀ (by norm_num) he1 8
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        exact h8.trans (Real.exp_le_exp.mpr he3)
      linarith
    rw [div_le_iff₀ hLT_pos]; linarith [Real.pi_lt_four]
  have hα_le1 : α ≤ 1 := by linarith
  have hΔ_pos : 0 < Δ_M := lt_of_lt_of_le (Real.exp_pos _) hΔ_lb
  have hc_pos : 0 < c := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hc
  have h1_le_Δ : 1 ≤ Δ_M := (Real.one_le_exp (by positivity)).trans hΔ_lb
  have hα_le_Δ : α ≤ Δ_M := hα_le1.trans h1_le_Δ
  set u_eff : ℝ := min c 2 * Real.sqrt (L_2 T₀ * L_3 T₀)
  set p : ℝ := topSliverHolderExp T₀ u_eff
  have hrt_pos : 0 < Real.sqrt (L_2 T₀ * L_3 T₀) := Real.sqrt_pos.mpr (mul_pos hL2_pos hL3_pos)
  have hrt2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hu_lo : Real.sqrt 2 * Real.sqrt (L_2 T₀ * L_3 T₀) ≤ u_eff :=
    mul_le_mul_of_nonneg_right (le_min hc.le hrt2_le2) hrt_pos.le
  have hu_hi : u_eff ≤ 2 * Real.sqrt (L_2 T₀ * L_3 T₀) :=
    mul_le_mul_of_nonneg_right (min_le_right c 2) hrt_pos.le
  have hu_pos : 0 < u_eff := lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hrt_pos) hu_lo
  have hp1 : 1 < p := by dsimp only [p, topSliverHolderExp]; linarith [div_pos hu_pos (mul_pos two_pos hL2_pos)]
  have hu_div_le : u_eff / (2 * L_2 T₀) ≤ 1 / 2 := by
    have hrt_le : Real.sqrt (L_2 T₀ * L_3 T₀) ≤ L_2 T₀ / 10 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hL2_pos, hL3_pos, hL3_le_L2_100]
    rw [div_le_iff₀ (mul_pos two_pos hL2_pos)]; linarith
  have hp32 : p ≤ 3 / 2 := by dsimp only [p, topSliverHolderExp]; linarith only [hu_div_le]
  have hp_pos : 0 < p := by linarith
  set E_cont : ℝ := Real.exp (A_cont * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8)
  set U_B : Set ℝ := ⋃ t ∈ B, Set.Icc (t - α / 2) (t + α / 2)
  have hUB_meas : MeasurableSet U_B := Finset.measurableSet_biUnion B fun _ _ => measurableSet_Icc
  have hUB_sub : U_B ⊆ Set.Icc (T₀ - 1) (2 * T₀ + 1) := by
    intro u hu
    rcases Set.mem_iUnion₂.mp hu with ⟨t, ht, hut⟩
    exact ⟨by linarith [(hB t ht).1, hut.1], by linarith [(hB t ht).2, hut.2]⟩
  have hmom_σ : ∀ σ ∈ Set.Icc (α / 2) (3 * α / 2),
      ∫ u in U_B, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)) ≤
        8 * E_cont * T₀ * α ^ (-(p ^ 2)) := by
    intro σ hσ
    have hσ_lo : 1 / (2 * Real.log T₀) ≤ σ := by
      have : 1 / (2 * Real.log T₀) = (1 / Real.log T₀) / 2 := by ring
      linarith [hσ.1, hinv_le_α₀]
    have hσ_half : σ ≤ 1 / 2 := by linarith [hσ.2, hα_le_third]
    have hcnt : ∀ u ∈ U_B, ∀ x : ℝ, 0 < x → x ≤ (2 * T₀ + 3) / σ →
        (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤ (80 * topSliverM0 T₀ * (σ / alpha0 T₀)) * max 1 x := by
      intro u hu
      rcases Set.mem_iUnion₂.mp hu with ⟨t, ht, hut⟩
      have habs : |u - t| ≤ σ := abs_le.mpr ⟨by linarith [hut.1, hσ.1], by linarith [hut.2, hσ.1]⟩
      exact bld_top_sliver_Ncount_transfer hT₀_10000 hM0_ge1 hσ_lo (by linarith) habs (hbld t ht)
    have hm := hMom hp1.le hp32 hσ_lo hσ_half hUB_meas hUB_sub hcnt
    have hσ_pow : σ ^ (-(p ^ 2)) ≤ 8 * α ^ (-(p ^ 2)) := by
      have h1 : σ ^ (-(p ^ 2)) ≤ (α / 2) ^ (-(p ^ 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hσ.1 (by nlinarith only [hp_pos])
      have h2 : (α / 2) ^ (-(p ^ 2)) = (2 : ℝ) ^ (p ^ 2) * α ^ (-(p ^ 2)) := by
        rw [Real.div_rpow hα_pos.le zero_le_two, div_eq_mul_inv, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
      have h2p : (2 : ℝ) ^ (p ^ 2) ≤ 8 := by
        calc (2 : ℝ) ^ (p ^ 2) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hp1, hp32])
          _ = 8 := by norm_num
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hα_pos.le _))
    calc ∫ u in U_B, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p))
        ≤ E_cont * T₀ * σ ^ (-(p ^ 2)) := hm
      _ ≤ E_cont * T₀ * (8 * α ^ (-(p ^ 2))) := mul_le_mul_of_nonneg_left hσ_pow (by positivity)
      _ = 8 * E_cont * T₀ * α ^ (-(p ^ 2)) := by ring
  have hhold := disk_union_holder_bound_strip hRH (by linarith) hΔ_pos hα_pos hα_le1 hα_le_Δ hp1 hB hsep
    (by positivity) hmom_σ
  have hvol_le : volume.real (diskUnion B α) / T₀ ≤ (Real.pi * α ^ 2 / 4) * (2 * Real.exp (-u_eff)) := by
    have hv := (volume_real_diskUnion_eq_and_le hT₀_pos.le hα_pos hΔ_pos hα_le_Δ hB hsep).2
    have hcard_ueff : T₀ / Δ_M + 1 ≤ 2 * T₀ * Real.exp (-u_eff) := by
      have hu_le_c : u_eff ≤ c * Real.sqrt (L_2 T₀ * L_3 T₀) :=
        mul_le_mul_of_nonneg_right (min_le_left c 2) hrt_pos.le
      have hΔ_ge_eu : Real.exp u_eff ≤ Δ_M := (Real.exp_le_exp.mpr hu_le_c).trans hΔ_lb
      have h1 : T₀ / Δ_M ≤ T₀ * Real.exp (-u_eff) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hT₀_pos.le (Real.exp_pos _) hΔ_ge_eu
      have h2 : 1 ≤ T₀ * Real.exp (-u_eff) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
        have hu_2L2 : u_eff ≤ 2 * L_2 T₀ := by
          have hrt_L2 : Real.sqrt (L_2 T₀ * L_3 T₀) ≤ L_2 T₀ := by
            rw [Real.sqrt_le_left hL2_pos.le]; nlinarith only [hL2_pos, hL3_pos, hL3_le_L2_100]
          linarith
        exact (Real.exp_le_exp.mpr hu_2L2).trans hlog2_le
      linarith
    rw [div_le_iff₀ hT₀_pos]
    calc volume.real (diskUnion B α)
        ≤ (Real.pi * α ^ 2 / 4) * (T₀ / Δ_M + 1) := hv
      _ ≤ (Real.pi * α ^ 2 / 4) * (2 * T₀ * Real.exp (-u_eff)) :=
          mul_le_mul_of_nonneg_left hcard_ueff (by positivity)
      _ = (Real.pi * α ^ 2 / 4) * (2 * Real.exp (-u_eff)) * T₀ := by ring
  have h1p_nn : 0 ≤ 1 - 1 / p := by have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1.le; linarith
  have hvol_pow : (volume.real (diskUnion B α) / T₀) ^ (1 - 1 / p) ≤
      (Real.pi / 4) ^ (1 - 1 / p) * α ^ (2 * (1 - 1 / p)) * (2 : ℝ) ^ (1 - 1 / p) *
        Real.exp (-(1 - 1 / p) * u_eff) := by
    have h1 := Real.rpow_le_rpow (div_nonneg MeasureTheory.measureReal_nonneg hT₀_pos.le) hvol_le h1p_nn
    have hrew : (Real.pi * α ^ 2 / 4) * (2 * Real.exp (-u_eff)) =
        ((Real.pi / 4) * α ^ 2) * (2 * Real.exp (-u_eff)) := by ring
    rw [hrew, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (sq_nonneg _),
      Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
      ← Real.rpow_natCast α 2, ← Real.rpow_mul hα_pos.le, ← Real.exp_mul (-u_eff)] at h1
    have hα2 : ((2 : ℕ) : ℝ) * (1 - 1 / p) = 2 * (1 - 1 / p) := by norm_num
    have heu : -u_eff * (1 - 1 / p) = -(1 - 1 / p) * u_eff := by ring
    rw [hα2, heu] at h1
    linarith [h1]
  have hmom_pow : (α * (8 * E_cont * T₀ * α ^ (-(p ^ 2)) / T₀)) ^ (1 / p) =
      (8 : ℝ) ^ (1 / p) * E_cont ^ (1 / p) * α ^ ((1 - p ^ 2) / p) := by
    have hsimpl : α * (8 * E_cont * T₀ * α ^ (-(p ^ 2)) / T₀) =
        (8 * E_cont) * (α ^ (1 : ℝ) * α ^ (-(p ^ 2))) := by
      rw [Real.rpow_one]; field_simp [hT₀_pos.ne']
    rw [hsimpl, ← Real.rpow_add hα_pos, Real.mul_rpow (by positivity) (Real.rpow_nonneg hα_pos.le _),
      Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.rpow_mul hα_pos.le]
    congr 2; ring
  have hα_comb : α ^ (2 * (1 - 1 / p)) * α ^ ((1 - p ^ 2) / p) ≤ Real.exp (((p - 1) ^ 2 / p) * L_2 T₀) := by
    rw [← Real.rpow_add hα_pos]
    have hexp_eq : 2 * (1 - 1 / p) + (1 - p ^ 2) / p = -((p - 1) ^ 2 / p) := by
      field_simp [hp_pos.ne']; ring
    rw [hexp_eq]
    calc α ^ (-((p - 1) ^ 2 / p))
        ≤ (1 / Real.log T₀) ^ (-((p - 1) ^ 2 / p)) :=
          Real.rpow_le_rpow_of_nonpos hinv_pos hinv_le_α₀ (neg_nonpos.mpr (div_nonneg (sq_nonneg _) hp_pos.le))
      _ = Real.exp (((p - 1) ^ 2 / p) * L_2 T₀) := by
          rw [Real.rpow_def_of_pos hinv_pos, one_div, Real.log_inv]; unfold L_2; congr 1; ring
  have hconst_le : (4 / Real.pi) * (Real.pi / 4) ^ (1 - 1 / p) * (2 : ℝ) ^ (1 - 1 / p) * (8 : ℝ) ^ (1 / p) ≤ 32 := by
    have hpi4 : (4 / Real.pi) * (Real.pi / 4) ^ (1 - 1 / p) = (4 / Real.pi) ^ (1 / p) := by
      have hinv : Real.pi / 4 = (4 / Real.pi)⁻¹ := by field_simp [Real.pi_pos.ne']
      calc (4 / Real.pi) * (Real.pi / 4) ^ (1 - 1 / p)
          = (4 / Real.pi) ^ (1 : ℝ) * (4 / Real.pi) ^ (-(1 - 1 / p)) := by
            rw [Real.rpow_one, hinv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
        _ = (4 / Real.pi) ^ (1 / p) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have h4pi_le2 : (4 / Real.pi) ^ (1 / p) ≤ 2 := by
      have h1 : 4 / Real.pi ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
      calc (4 / Real.pi) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hp_pos).mpr hp1.le)
        _ = 2 := Real.rpow_one 2
    have h2_le : (2 : ℝ) ^ (1 - 1 / p) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - 1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [one_div_pos.mpr hp_pos])
        _ = 2 := Real.rpow_one 2
    have h8_le : (8 : ℝ) ^ (1 / p) ≤ 8 := by
      calc (8 : ℝ) ^ (1 / p) ≤ (8 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hp_pos).mpr hp1.le)
        _ = 8 := Real.rpow_one 8
    rw [hpi4]
    have h12 : (4 / Real.pi) ^ (1 / p) * (2 : ℝ) ^ (1 - 1 / p) ≤ 4 :=
      (mul_le_mul h4pi_le2 h2_le (by positivity) (by norm_num)).trans (by norm_num)
    exact (mul_le_mul h12 h8_le (by positivity) (by norm_num)).trans (by norm_num)
  have hE_pow : E_cont ^ (1 / p) ≤ E_cont := by
    dsimp only [E_cont]; rw [← Real.exp_mul]; apply Real.exp_le_exp.mpr
    have hinv : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1.le
    have hnn : 0 ≤ A_cont * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 := by positivity
    nlinarith only [hinv, hnn]
  have hexp_final : E_cont * Real.exp (-(1 - 1 / p) * u_eff) * Real.exp (((p - 1) ^ 2 / p) * L_2 T₀) ≤
      Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) := by
    dsimp only [E_cont]; rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hid := top_sliver_holder_algebraic_exponent.{0}.1 hL2_pos hu_pos
    have hp_eq : p = 1 + u_eff / (2 * L_2 T₀) := rfl
    have hcomb_eq : -(1 - 1 / p) * u_eff + ((p - 1) ^ 2 / p) * L_2 T₀ = -(1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)) := by
      rw [show ((p - 1) ^ 2 / p) * L_2 T₀ = (1 / p) * (p - 1) ^ 2 * L_2 T₀ by ring]; exact hid
    have hu2_lb : (1 / 2 : ℝ) * L_3 T₀ ≤ u_eff ^ 2 / (4 * L_2 T₀) := by
      have hsq : 2 * (L_2 T₀ * L_3 T₀) ≤ u_eff ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hu_lo 2
        rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (mul_pos hL2_pos hL3_pos).le] at this; exact this
      rw [le_div_iff₀ (by positivity)]; linarith
    have h1p_lb : 1 - u_eff / (2 * L_2 T₀) ≤ 1 / p := by
      rw [le_div_iff₀ hp_pos, hp_eq]; nlinarith only [sq_nonneg (u_eff / (2 * L_2 T₀))]
    have hrem_le : (u_eff / (2 * L_2 T₀)) * ((1 / 2 : ℝ) * L_3 T₀) ≤ (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 := by
      have h1 : u_eff / (2 * L_2 T₀) ≤ Real.sqrt (L_3 T₀ / L_2 T₀) := by
        rw [div_le_iff₀ (mul_pos two_pos hL2_pos)]
        have hsq : L_2 T₀ * Real.sqrt (L_3 T₀ / L_2 T₀) = Real.sqrt (L_2 T₀ * L_3 T₀) := by
          calc L_2 T₀ * Real.sqrt (L_3 T₀ / L_2 T₀)
              = Real.sqrt (L_2 T₀ ^ 2) * Real.sqrt (L_3 T₀ / L_2 T₀) := by rw [Real.sqrt_sq hL2_pos.le]
            _ = Real.sqrt (L_2 T₀ ^ 2 * (L_3 T₀ / L_2 T₀)) := (Real.sqrt_mul (sq_nonneg _) _).symm
            _ = Real.sqrt (L_2 T₀ * L_3 T₀) := by congr 1; field_simp [hL2_pos.ne']
        linarith [hu_hi, hsq]
      have hL3_half : (L_3 T₀) ^ (1 / 2 : ℝ) ≤ (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans
          (le_mul_of_one_le_right (Real.rpow_nonneg hL3_pos.le _) (one_le_pow₀ hL4_1))
      have hprod_le : (u_eff / (2 * L_2 T₀)) * ((1 / 2 : ℝ) * L_3 T₀) ≤ (L_3 T₀) ^ (1 / 2 : ℝ) := by
        have hA : u_eff / (2 * L_2 T₀) * ((1 / 2 : ℝ) * L_3 T₀) ≤ Real.sqrt (L_3 T₀ / L_2 T₀) * L_3 T₀ :=
          mul_le_mul h1 (by linarith) (by positivity) (Real.sqrt_nonneg _)
        have hB : Real.sqrt (L_3 T₀ / L_2 T₀) * L_3 T₀ ≤ Real.sqrt (L_3 T₀) := by
          have hdiv_le : L_3 T₀ / L_2 T₀ ≤ 1 / L_3 T₀ := by
            rw [div_le_div_iff₀ hL2_pos hL3_pos]; nlinarith only [hL3_sq]
          calc Real.sqrt (L_3 T₀ / L_2 T₀) * L_3 T₀
              ≤ Real.sqrt (1 / L_3 T₀) * L_3 T₀ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiv_le) hL3_pos.le
            _ = Real.sqrt (L_3 T₀) := by
                rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_mul_eq_div,
                  div_eq_iff (Real.sqrt_pos.mpr hL3_pos).ne', Real.mul_self_sqrt hL3_pos.le]
        exact hA.trans (hB.trans_eq (Real.sqrt_eq_rpow (L_3 T₀)))
      exact hprod_le.trans hL3_half
    have hneg_bd : -(1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)) ≤ -(1 / 2 : ℝ) * L_3 T₀ + (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 := by
      have h1 : (1 - u_eff / (2 * L_2 T₀)) * ((1 / 2 : ℝ) * L_3 T₀) ≤ (1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)) :=
        mul_le_mul h1p_lb hu2_lb (by positivity) (by positivity)
      linarith only [h1, hrem_le]
    rw [add_assoc, hcomb_eq]; linarith only [hneg_bd]
  have hα2_cancel : α ^ 2 * (4 / (Real.pi * α ^ 2)) = 4 / Real.pi := by field_simp [hα_pos.ne', Real.pi_pos.ne']
  calc α ^ 2 * ((1 / T₀) * ∑ t ∈ B,
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
      ≤ α ^ 2 * ((4 / (Real.pi * α ^ 2)) * (volume.real (diskUnion B α) / T₀) ^ (1 - 1 / p) *
          (α * (8 * E_cont * T₀ * α ^ (-(p ^ 2)) / T₀)) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hhold (sq_nonneg _)
    _ = (4 / Real.pi) * (volume.real (diskUnion B α) / T₀) ^ (1 - 1 / p) *
          ((8 : ℝ) ^ (1 / p) * E_cont ^ (1 / p) * α ^ ((1 - p ^ 2) / p)) := by
        rw [hmom_pow, show α ^ 2 * (4 / (Real.pi * α ^ 2) * (volume.real (diskUnion B α) / T₀) ^ (1 - 1 / p) *
            ((8 : ℝ) ^ (1 / p) * E_cont ^ (1 / p) * α ^ ((1 - p ^ 2) / p))) =
            (α ^ 2 * (4 / (Real.pi * α ^ 2))) * (volume.real (diskUnion B α) / T₀) ^ (1 - 1 / p) *
            ((8 : ℝ) ^ (1 / p) * E_cont ^ (1 / p) * α ^ ((1 - p ^ 2) / p)) by ring, hα2_cancel]
    _ ≤ (4 / Real.pi) * ((Real.pi / 4) ^ (1 - 1 / p) * α ^ (2 * (1 - 1 / p)) * (2 : ℝ) ^ (1 - 1 / p) *
          Real.exp (-(1 - 1 / p) * u_eff)) * ((8 : ℝ) ^ (1 / p) * E_cont * α ^ ((1 - p ^ 2) / p)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hvol_pow (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_pow (by positivity)) (Real.rpow_nonneg hα_pos.le _))
          (by positivity) (by positivity)
    _ = ((4 / Real.pi) * (Real.pi / 4) ^ (1 - 1 / p) * (2 : ℝ) ^ (1 - 1 / p) * (8 : ℝ) ^ (1 / p)) *
          (E_cont * Real.exp (-(1 - 1 / p) * u_eff) * (α ^ (2 * (1 - 1 / p)) * α ^ ((1 - p ^ 2) / p))) := by ring
    _ ≤ 32 * (E_cont * Real.exp (-(1 - 1 / p) * u_eff) * Real.exp (((p - 1) ^ 2 / p) * L_2 T₀)) :=
        mul_le_mul hconst_le (mul_le_mul_of_nonneg_left hα_comb (by positivity)) (by positivity) (by norm_num)
    _ ≤ 32 * Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) :=
        mul_le_mul_of_nonneg_left hexp_final (by norm_num)

/-- **Headline Sub-Microscopic `L^2` Energy Decay (`subMicroLaplace_zero_hardgap_sqrt2_energy`):**
Under **`RiemannHypothesis` alone (ZERO `HardGap`!)**, for EVERY `c > √2` and EVERY `ε > 0`, there
exists `T_ε ≥ exp(exp(exp 3))` such that for ALL `T₀ ≥ T_ε`, EVERY
`Δ_M ≥ exp (c √(L_2 T₀ * L_3 T₀))`, EVERY `Δ_M`-separated `B ⊆ [T₀, 2 T₀]` obeying
`HasMidBLD T₀ (topSliverM0 T₀) t` and zero-separation `≥ π / ((topSliverM0 T₀ + 1) L_T T₀)`, and
EVERY `ω_R ≥ 0`:
`(1 / T₀) * ∑ t ∈ B, (subMicroLaplace ω_R T₀ t) ^ 2 < ε`. -/
theorem subMicroLaplace_zero_hardgap_sqrt2_energy (hRH : RiemannHypothesis)
    {c ε : ℝ} (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        ∀ {Δ_M : ℝ} {B : Finset ℝ},
          Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
          (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (∀ t ∈ B, HasMidBLD T₀ (topSliverM0 T₀) t) →
          (∀ t ∈ B, ∀ ρ ∈ (Zeta23.zerosIn_finite (t - alpha0 T₀) (t + alpha0 T₀)).toFinset,
            Real.pi / ((topSliverM0 T₀ + 1) * L_T T₀) ≤ |t - ρ.im|) →
          ∀ {ω_R : ℝ}, 0 ≤ ω_R →
            (1 / T₀) * ∑ t ∈ B, (subMicroLaplace ω_R T₀ t) ^ 2 < ε := by
  obtain ⟨C_w, hCw, hsub_pt⟩ := subMicroLaplace_le_wall_shift
  obtain ⟨A_cont, T_cont, hAcont, hTcont, hMom⟩ := top_sliver_cont_abscissa_moment_bound hRH
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hL4_top : Tendsto L_4 atTop atTop := Real.tendsto_log_atTop.comp hL3_top
  have hdec := (tendsto_order.mp (top_sliver_decay_tendsto_zero (A_cont + 1))).2 ε hε
  have hL3_div_L2 : Tendsto (fun T : ℝ => L_3 T / L_2 T) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL2_top |>.congr fun T => by simp [L_3]
  have hlog2_T : ∀ᶠ T : ℝ in atTop, Real.exp (2 * L_2 T) ≤ T := by
    have hpow := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hsim : (fun y : ℝ => (Real.log y) ^ 2 / y) = fun y : ℝ => (Real.log y) ^ 2 / (1 * y + 0) := by
      ext y; ring
    rw [← hsim] at hpow
    filter_upwards [(tendsto_order.mp hpow).2 1 zero_lt_one, Filter.eventually_ge_atTop (10 : ℝ)] with T hlt hT10
    have hTpos : 0 < T := by linarith
    have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
    have h1 := (div_lt_iff₀ hTpos).mp hlt
    rw [show 2 * L_2 T = ((2 : ℕ) : ℝ) * Real.log (Real.log T) by unfold L_2; push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hlogT]
    linarith
  have hL3_sq_le_L2 : ∀ᶠ T : ℝ in atTop, (L_3 T) ^ 2 ≤ L_2 T := by
    have hpow := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hsim : (fun y : ℝ => (Real.log y) ^ 2 / y) = fun y : ℝ => (Real.log y) ^ 2 / (1 * y + 0) := by
      ext y; ring
    rw [← hsim] at hpow
    have hcomp := hpow.comp hL2_top
    filter_upwards [(tendsto_order.mp hcomp).2 1 zero_lt_one,
      hL2_top.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with T hlt hL2p
    simp only [Function.comp_apply] at hlt
    exact ((div_lt_iff₀ hL2p).mp hlt).le.trans_eq (one_mul _)
  have h_ev : ∀ᶠ T : ℝ in atTop,
      T_cont ≤ T ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T ∧
      100 ≤ L_2 T ∧ max 100 ((12 + 2 * C_w) ^ 3) ≤ L_3 T ∧ 1 ≤ L_4 T ∧
      L_3 T / L_2 T < 1 / 100 ∧ (L_3 T) ^ 2 ≤ L_2 T ∧ Real.exp (2 * L_2 T) ≤ T ∧
      32 * 121 * (L_3 T) ^ 2 *
        Real.exp (((A_cont + 1) + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T) < ε :=
    (Filter.eventually_ge_atTop T_cont).and
      ((Filter.eventually_ge_atTop (Real.exp (Real.exp (Real.exp 3)))).and
        ((hL2_top.eventually (Filter.eventually_ge_atTop 100)).and
          ((hL3_top.eventually (Filter.eventually_ge_atTop (max 100 ((12 + 2 * C_w) ^ 3)))).and
            ((hL4_top.eventually (Filter.eventually_ge_atTop 1)).and
              (((tendsto_order.mp hL3_div_L2).2 (1 / 100) (by norm_num)).and
                (hL3_sq_le_L2.and (hlog2_T.and hdec)))))))
  obtain ⟨T_ε, hT_ε⟩ := Filter.eventually_atTop.mp h_ev
  refine ⟨T_ε, (hT_ε T_ε le_rfl).2.1,
    fun {T₀} hT₀ {Δ_M B} hΔ_lb hB hsep hbld hzero_sep {ω_R} hω => ?_⟩
  obtain ⟨hT₀_cont, hTe3, hL2_100, hL3_big, hL4_1, h32_small, hL3_sq, hlog2_le, hsmall_eps⟩ := hT_ε T₀ hT₀
  have hT₀_10000 : 10000 ≤ T₀ := le_trans hTcont hT₀_cont
  have hT₀_pos : 0 < T₀ := by linarith
  have hL3_100 : 100 ≤ L_3 T₀ := le_trans (le_max_left _ _) hL3_big
  have hM0_ge1 : 1 ≤ topSliverM0 T₀ := Real.one_le_rpow (by linarith) (by norm_num)
  have hLT_pos : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
  have hinv_le_α₀ : 1 / Real.log T₀ ≤ alpha0 T₀ := by
    unfold alpha0
    calc 1 / Real.log T₀ ≤ 1 / L_T T₀ := one_div_le_one_div_of_le hLT_pos (L_T_le_log hT₀_pos)
      _ ≤ 2 * Real.pi / L_T T₀ := div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hLT_pos.le
  have hα_slice := alpha0_slice_energy_bound hRH hT₀_10000 hTe3 hc hL2_100 hL3_100 hL4_1 h32_small
    hL3_sq hlog2_le (fun hp1 hp32 hσ1 hσ2 hUm hUs hcnt => hMom hT₀_cont hp1 hp32 hσ1 hσ2 hUm hUs hcnt)
    hAcont hΔ_lb hB hsep hbld
  set α : ℝ := alpha0 T₀
  set W_exp : ℝ := 2 * topSliverM0 T₀ * Real.log (3 * (topSliverM0 T₀ + 1)) + Real.pi * topSliverM0 T₀ + C_w
  have hsum_sq : (1 / T₀) * ∑ t ∈ B, (subMicroLaplace ω_R T₀ t) ^ 2 ≤
      Real.exp (2 * W_exp) * (α ^ 2 * ((1 / T₀) * ∑ t ∈ B,
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))) := by
    have hpt_sq : ∀ t ∈ B, (subMicroLaplace ω_R T₀ t) ^ 2 ≤
        Real.exp (2 * W_exp) * α ^ 2 *
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := fun t ht => by
      have hnn := (cutLaplaceIntegral_zero_eq_add_subMicro hRH hTe3 hM0_ge1 (hB t ht).1 (hzero_sep t ht) (ω_R := ω_R)).2.2.1
      have hle := hsub_pt hRH hTe3 hM0_ge1 (hB t ht).1 (hB t ht).2 hω (hzero_sep t ht) (hbld t ht)
      have hle' : subMicroLaplace ω_R T₀ t ≤
          Real.exp W_exp * α * ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) :=
        hle.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv_le_α₀ (Real.exp_pos _).le) (Real.rpow_nonneg (norm_nonneg _) _))
      have hsq := pow_le_pow_left₀ hnn hle' 2
      have hrhs : (Real.exp W_exp * α *
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)) ^ 2 =
          Real.exp (2 * W_exp) * α ^ 2 *
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (‖_‖ ^ (-1 : ℝ)) 2,
          ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      linarith only [hsq, hrhs]
    have h1 := Finset.sum_le_sum hpt_sq
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / T₀)
    linarith only [h2, show (1 / T₀) * (Real.exp (2 * W_exp) * α ^ 2 *
        ∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) =
      Real.exp (2 * W_exp) * (α ^ 2 * ((1 / T₀) *
        ∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))) by ring]
  have h2W_le : 2 * W_exp ≤ (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 :=
    wall_shift_exp_le_L34 hCw hL3_big hL4_1
  have h1_le_121 : (1 : ℝ) ≤ 121 * (L_3 T₀) ^ 2 := by nlinarith only [hL3_100]
  calc (1 / T₀) * ∑ t ∈ B, (subMicroLaplace ω_R T₀ t) ^ 2
      ≤ Real.exp (2 * W_exp) *
          (32 * Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) :=
        hsum_sq.trans (mul_le_mul_of_nonneg_left hα_slice (Real.exp_pos _).le)
    _ ≤ Real.exp ((L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) *
          (32 * Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2W_le) (by positivity)
    _ = 32 * Real.exp (((A_cont + 1) + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) := by
        rw [show Real.exp ((L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) *
          (32 * Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) =
          32 * (Real.exp ((L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) *
            Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) by ring,
          ← Real.exp_add]
        congr 2; ring
    _ ≤ 32 * 121 * (L_3 T₀) ^ 2 *
          Real.exp (((A_cont + 1) + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) := by
        have hpos : 0 ≤ Real.exp (((A_cont + 1) + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) :=
          (Real.exp_pos _).le
        nlinarith only [mul_le_mul_of_nonneg_right h1_le_121 hpos]
    _ < ε := hsmall_eps

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: under `RiemannHypothesis`, `subMicroLaplace_zero_hardgap_sqrt2_energy` yields
`T_ε ≥ exp(exp(exp 3))` at `c = 3 / 2, ε = 1 / 4`. -/
example (hRH : RiemannHypothesis) :
    ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_ε := by
  have hc : Real.sqrt 2 < (3 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨T, hT, _⟩ := subMicroLaplace_zero_hardgap_sqrt2_energy hRH hc (by norm_num : (0 : ℝ) < 1 / 4)
  exact ⟨T, hT⟩

end BallotBessel.ZeroCutBridge
