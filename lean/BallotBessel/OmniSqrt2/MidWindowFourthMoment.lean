/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MidWindowTail
import HardGapBarrier1.SubharmonicDisk.T3C_OverlapAndHolder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — RH-Only `BLD(M₀)` Mid-Window 4th Moment & Extreme-Set Crush

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s,
zero `HardGap` hypotheses!):
1. **`rh_only_bld_mid_fourth_moment`:** Layer-cake integration of `MidWindowTail.bld_mid_pointwise_and_tail`
   yielding `(1 / T) ∫_U ‖ζ(1/2 + σ + i u)‖⁻⁴ du ≤ C_mid exp (4 (L₂ T)²)` on any `BLD(M₀)`-controlled
   measurable `U ⊆ [T - 1, 2 T + 1]` and `σ ∈ [(1/4) exp (-L2Prime T), 1]`.
2. **`mid_window_extreme_set_crush`:** Subharmonic disk-averaging + Cauchy–Schwarz crush showing
   that for ANY `Δ_M`-separated (`1 ≤ Δ_M`) extreme set `B_ext ⊆ [T₀, 2 T₀]` satisfying
   `HasMidBLD T₀ (topSliverM0 T₀)` and `|B_ext| / T₀ ≤ exp (-100 (L₂ T₀)²)`:
   `(1 / T₀) ∑_{t ∈ B_ext} (omniLaplaceMid T₀ t)² ≤ C_cr * exp (-40 (L₂ T₀)²)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open MicroWindow.SeamC (W_delta)
open HardGapBarrier1.SubharmonicDisk
  (diskAt diskUnion rectC isCompact_rectC disks_pairwiseDisjoint_of_le diskAt_subset_rectC
   continuousOn_zeta_inv_rpow_rectC zeta_inv_sq_le_disk_avg_rpow riemannZeta_ne_zero_of_re_gt_half)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. RH-Only `BLD(M₀)` Mid-Window 4th-Moment Ceiling -/

/-- **RH-Only `BLD(M₀)` Mid-Window 4th-Moment Ceiling (`rh_only_bld_mid_fourth_moment`):**
Under **`RiemannHypothesis` alone (ZERO `HardGap`!)**, on any measurable `U ⊆ [T - 1, 2 T + 1]`
whose points satisfy `roof_ibp_hadamard_bound`'s `Ncount` bound at `2 * topSliverM0 T`:
`(1 / T) * ∫ u in U, ‖ζ(1/2 + σ + i u)‖⁻⁴ ≤ C_mid * exp (4 (L₂ T)²)` for all
`σ ∈ [(1/4) exp (-L2Prime T), 1]`. -/
theorem rh_only_bld_mid_fourth_moment :
    ∃ C_mid T_mid : ℝ, 0 < C_mid ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_mid ∧
      (RiemannHypothesis → ∀ {T σ : ℝ} {U : Set ℝ}, T_mid ≤ T →
        (1 / 4 : ℝ) * Real.exp (-L2Prime T) ≤ σ → σ ≤ 1 →
        MeasurableSet U → U ⊆ Set.Icc (T - 1) (2 * T + 1) →
        (∀ u ∈ U, ∀ x : ℝ, 0 < x → x ≤ (2 * (T + 1) + 1) / σ →
          (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤
            4 * (2 * topSliverM0 T) * (σ / alpha0 (T - 1)) * max 1 x) →
        (1 / T) * ∫ u in U, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) ≤
          C_mid * Real.exp (4 * (L_2 T) ^ 2)) := by
  obtain ⟨C_t, T_t, hCt, hTt_e3, hpt_tail⟩ := bld_mid_pointwise_and_tail
  refine ⟨2 * Real.exp 4 + C_t * Real.exp 8 * 2, max T_t 10000, by positivity,
    hTt_e3.trans (le_max_left _ _), fun hRH {T σ U} hT hσ_lo hσ_hi hU_meas hU_sub hNcnt => ?_⟩
  have hTt_le : T_t ≤ T := le_trans (le_max_left _ _) hT
  have hT10k : 10000 ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : 0 < T := by linarith
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  obtain ⟨hceil, htail⟩ := hpt_tail hRH hTt_le hσ_lo hσ_hi hU_sub hNcnt
  set V₀ : ℝ := (L_2 T) ^ 2
  set N : ℕ := ⌈4 * Real.log T⌉₊
  have hV0_pos : 0 < V₀ := by
    have hL2_pos : 0 < L_2 T := by
      have hTe3 : Real.exp (Real.exp (Real.exp 3)) ≤ T := hTt_e3.trans hTt_le
      unfold L_2
      have h1 : Real.exp (Real.exp 3) ≤ Real.log T := by
        rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hTe3
      have h2 : Real.exp 3 ≤ Real.log (Real.log T) := by
        rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) h1
      exact lt_of_lt_of_le (Real.exp_pos 3) h2
    dsimp only [V₀]; positivity
  have hpt_decomp : ∀ u ∈ U,
      Real.exp (4 * W_delta σ u) ≤
        Real.exp (4 * (V₀ + 1)) +
        ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
          Set.indicator {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u := fun u hu => by
    by_cases hle : W_delta σ u ≤ V₀ + 1
    · have h1 : Real.exp (4 * W_delta σ u) ≤ Real.exp (4 * (V₀ + 1)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : 0 ≤ ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
          Set.indicator {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      linarith
    · push Not at hle
      set k₀ : ℕ := ⌊W_delta σ u - V₀⌋₊
      have hk0_ge1 : 1 ≤ k₀ := Nat.le_floor (by push_cast; linarith)
      have hk0_lt : W_delta σ u < V₀ + (k₀ : ℝ) + 1 := by linarith [Nat.lt_floor_add_one (W_delta σ u - V₀)]
      set k₁ : ℕ := k₀ - 1
      have hk1_cast : (k₁ : ℝ) = (k₀ : ℝ) - 1 := Nat.cast_sub hk0_ge1
      have hk1_mem : k₁ ∈ Finset.range N := by
        rw [Finset.mem_range]
        have hlt : (k₁ : ℝ) < (N : ℝ) := by
          have h1 : (k₀ : ℝ) ≤ W_delta σ u - V₀ := Nat.floor_le (by linarith)
          have h2 : 4 * Real.log T ≤ (N : ℝ) := Nat.le_ceil _
          linarith [hceil u hu]
        exact_mod_cast hlt
      have hterm_ge : Real.exp (4 * W_delta σ u) ≤
          Real.exp (4 * (V₀ + (k₁ : ℝ) + 2)) *
            Set.indicator {v : ℝ | V₀ + (k₁ : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u := by
        have h1 : V₀ + (k₁ : ℝ) < W_delta σ u := by linarith [Nat.floor_le (show 0 ≤ W_delta σ u - V₀ by linarith)]
        rw [Set.indicator_of_mem h1, mul_one]; exact Real.exp_le_exp.mpr (by linarith)
      have hsum_ge := Finset.single_le_sum
        (f := fun k : ℕ => Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
          Set.indicator {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u)
        (fun _ _ => mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hk1_mem
      linarith [Real.exp_pos (4 * (V₀ + 1))]
  have hcont_W : ContinuousOn (fun u : ℝ => W_delta σ u) (Set.Icc (T - 1) (2 * T + 1)) := by
    have hne : ∀ u ∈ Set.Icc (T - 1) (2 * T + 1), (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 1 := fun u hu heq => by
      have him := congrArg Complex.im heq; simp at him; linarith [hu.1]
    have hcont_z : ContinuousOn (fun u : ℝ => ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖)
        (Set.Icc (T - 1) (2 * T + 1)) :=
      ContinuousOn.norm fun u hu => (differentiableAt_riemannZeta (hne u hu)).continuousAt.comp_continuousWithinAt
        (f := fun v : ℝ => (((1 / 2 + σ : ℝ) : ℂ) + (v : ℂ) * Complex.I))
        (by fun_prop : Continuous fun v : ℝ => (((1 / 2 + σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)).continuousWithinAt
    have hne0 : ∀ u ∈ Set.Icc (T - 1) (2 * T + 1), ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≠ 0 :=
      fun u hu => norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_re_gt_half hRH (by simp; linarith) (hne u hu))
    exact ((hcont_z.log hne0).neg).congr fun u _ => by
      dsimp only [Pi.neg_apply]; exact MicroWindow.SeamC.W_delta_eq_neg_log σ u
  have hmeas_U_slice : ∀ k : ℕ, MeasurableSet (U ∩ {v : ℝ | V₀ + (k : ℝ) < W_delta σ v}) := fun k => by
    obtain ⟨O, hO_open, hO_eq⟩ := continuousOn_iff'.mp hcont_W (Set.Ioi (V₀ + (k : ℝ))) isOpen_Ioi
    have h1 : U ∩ {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} = U ∩ (O ∩ Set.Icc (T - 1) (2 * T + 1)) := by
      rw [← hO_eq]; ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hU_sub h1⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
    rw [h1]; exact hU_meas.inter (hO_open.measurableSet.inter measurableSet_Icc)
  have hfin_U : volume U < ⊤ := lt_of_le_of_lt (measure_mono hU_sub) measure_Icc_lt_top
  have hU_vol : volume.real U ≤ 2 * T := by
    have h1 : volume.real U ≤ volume.real (Set.Icc (T - 1) (2 * T + 1)) :=
      ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hU_sub)
    rw [Real.volume_real_Icc_of_le (by linarith)] at h1; linarith
  have heq_rpow : ∀ u ∈ U, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) =
      Real.exp (4 * W_delta σ u) := fun u hu => by
    have hpos : 0 < ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hσ_pos (by linarith [(hU_sub hu).1]))
    rw [Real.rpow_def_of_pos hpos]; unfold W_delta; rw [Real.log_inv]; congr 1; ring
  have hint_lhs : IntegrableOn (fun u : ℝ => Real.exp (4 * W_delta σ u)) U :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont_W)).integrableOn_Icc).mono_set hU_sub
  have hint_term : ∀ k ∈ Finset.range N, IntegrableOn (fun u : ℝ =>
      Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
        Set.indicator {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u) U := fun k _ => by
    refine Integrable.const_mul ?_ _
    refine ((integrableOn_const (C := (1 : ℝ)) hfin_U.ne).indicator (hmeas_U_slice k)).congr_fun ?_ hU_meas
    intro u hu; by_cases hv : V₀ + (k : ℝ) < W_delta σ u <;> simp [Set.indicator, hu, hv]
  have hint_sum : IntegrableOn (fun u : ℝ => ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
      Set.indicator {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u) U := by
    have hgen : ∀ (S : Finset ℕ), (∀ k ∈ S, IntegrableOn (fun u : ℝ => Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
        Set.indicator {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u) U) →
        IntegrableOn (fun u : ℝ => ∑ k ∈ S, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
          Set.indicator {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u) U := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert k s hk ih =>
        intro hs
        have hrew : (fun u => ∑ j ∈ insert k s, Real.exp (4 * (V₀ + (j : ℝ) + 2)) *
              Set.indicator {v : ℝ | V₀ + (j : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u) =
            fun u => Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
              Set.indicator {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u +
              ∑ j ∈ s, Real.exp (4 * (V₀ + (j : ℝ) + 2)) *
                Set.indicator {v : ℝ | V₀ + (j : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u := by
          ext u; exact Finset.sum_insert hk
        rw [hrew]; exact (hs k (Finset.mem_insert_self k s)).add (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
    exact hgen (Finset.range N) hint_term
  have hint_rhs : IntegrableOn (fun u : ℝ => Real.exp (4 * (V₀ + 1)) +
      ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
        Set.indicator {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u) U :=
    (integrableOn_const hfin_U.ne).add hint_sum
  have hint_mono : ∫ u in U, Real.exp (4 * W_delta σ u) ≤
      Real.exp (4 * (V₀ + 1)) * volume.real U +
      ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
        volume.real (U ∩ {v : ℝ | V₀ + (k : ℝ) < W_delta σ v}) := by
    have h1 := setIntegral_mono_on hint_lhs hint_rhs hU_meas hpt_decomp
    rw [integral_add (integrableOn_const (C := Real.exp (4 * (V₀ + 1))) hfin_U.ne) hint_sum,
      setIntegral_const, smul_eq_mul, mul_comm (volume.real U), MeasureTheory.integral_finsetSum _ hint_term] at h1
    refine h1.trans_eq (congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
    rw [integral_const_mul]
    have hcon : ∫ u in U, Set.indicator {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} (fun _ => (1 : ℝ)) u =
        ∫ u in U, Set.indicator (U ∩ {v : ℝ | V₀ + (k : ℝ) < W_delta σ v}) (fun _ => (1 : ℝ)) u :=
      setIntegral_congr_fun hU_meas fun u hu => by by_cases hv : V₀ + (k : ℝ) < W_delta σ u <;> simp [Set.indicator, hu, hv]
    rw [hcon, setIntegral_indicator (hmeas_U_slice k), setIntegral_const, smul_eq_mul, mul_one,
      show U ∩ (U ∩ {v : ℝ | V₀ + (k : ℝ) < W_delta σ v}) = U ∩ {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} by ext v; simp]
  have hsum_k : ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
      (volume.real (U ∩ {v : ℝ | V₀ + (k : ℝ) < W_delta σ v}) / T) ≤
      C_t * Real.exp 8 * 2 * Real.exp (4 * V₀) := by
    have hterm_k : ∀ k ∈ Finset.range N,
        Real.exp (4 * (V₀ + (k : ℝ) + 2)) * (volume.real (U ∩ {v : ℝ | V₀ + (k : ℝ) < W_delta σ v}) / T) ≤
          (C_t * Real.exp 8 * Real.exp (4 * V₀)) * ((1 / 2 : ℝ) ^ k) := fun k _ => by
      by_cases hVk : V₀ + (k : ℝ) ≤ 4 * Real.log T
      · have ht := htail (V₀ + (k : ℝ)) (by linarith) hVk
        have h6k : Real.exp (-(6 * (k : ℝ))) ≤ (1 / 2 : ℝ) ^ k := by
          have he6 : Real.exp (-6) ≤ 1 / 2 := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (6 : ℝ)])
          calc Real.exp (-(6 * (k : ℝ))) = (Real.exp (-6)) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le he6 k
        have heq_e : Real.exp (4 * (V₀ + (k : ℝ) + 2)) * Real.exp (-10 * (V₀ + (k : ℝ))) =
            Real.exp 8 * Real.exp (-6 * V₀) * Real.exp (-(6 * (k : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hV0_neg : Real.exp (-6 * V₀) ≤ Real.exp (4 * V₀) := Real.exp_le_exp.mpr (by linarith)
        calc Real.exp (4 * (V₀ + (k : ℝ) + 2)) * (volume.real (U ∩ {v : ℝ | V₀ + (k : ℝ) < W_delta σ v}) / T)
            ≤ Real.exp (4 * (V₀ + (k : ℝ) + 2)) * (C_t * Real.exp (-10 * (V₀ + (k : ℝ)))) :=
              mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
          _ = C_t * (Real.exp 8 * Real.exp (-6 * V₀) * Real.exp (-(6 * (k : ℝ)))) := by rw [← heq_e]; ring
          _ ≤ C_t * (Real.exp 8 * Real.exp (4 * V₀) * (1 / 2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hV0_neg (Real.exp_pos _).le) h6k
                (Real.exp_pos _).le (by positivity)) hCt.le
          _ = (C_t * Real.exp 8 * Real.exp (4 * V₀)) * ((1 / 2 : ℝ) ^ k) := by ring
      · push Not at hVk
        have hempty : U ∩ {v : ℝ | V₀ + (k : ℝ) < W_delta σ v} = ∅ := by
          ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hv; linarith [hceil v hv]
        rw [hempty, measureReal_empty, zero_div, mul_zero]; positivity
    calc ∑ k ∈ Finset.range N, _
        ≤ ∑ k ∈ Finset.range N, (C_t * Real.exp 8 * Real.exp (4 * V₀)) * ((1 / 2 : ℝ) ^ k) := Finset.sum_le_sum hterm_k
      _ = (C_t * Real.exp 8 * Real.exp (4 * V₀)) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_t * Real.exp 8 * Real.exp (4 * V₀)) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num), show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
      _ = C_t * Real.exp 8 * 2 * Real.exp (4 * V₀) := by ring
  rw [setIntegral_congr_fun hU_meas heq_rpow]
  calc (1 / T) * ∫ u in U, Real.exp (4 * W_delta σ u)
      ≤ Real.exp (4 * (V₀ + 1)) * (volume.real U / T) +
          ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
            (volume.real (U ∩ {v : ℝ | V₀ + (k : ℝ) < W_delta σ v}) / T) := by
        have := mul_le_mul_of_nonneg_left hint_mono (by positivity : (0 : ℝ) ≤ 1 / T)
        rw [mul_add, Finset.mul_sum] at this
        refine this.trans_eq ?_; congr 1
        · ring
        · exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.exp (4 * (V₀ + 1)) * 2 + C_t * Real.exp 8 * 2 * Real.exp (4 * V₀) :=
        add_le_add (mul_le_mul_of_nonneg_left ((div_le_iff₀ hT_pos).mpr hU_vol) (Real.exp_pos _).le) hsum_k
    _ = (2 * Real.exp 4 + C_t * Real.exp 8 * 2) * Real.exp (4 * V₀) := by
        rw [show 4 * (V₀ + 1) = 4 + 4 * V₀ by ring, Real.exp_add]; ring

/-! ## 2. Subharmonic Disk Extreme-Set Crush on `[2 L₃, L₂']` -/

/-- **Mid-Window Extreme-Set Crush (`mid_window_extreme_set_crush`):**
Under **`RiemannHypothesis` alone (ZERO `HardGap`!)**, for ANY `Δ_M`-separated (`1 ≤ Δ_M`)
`B_ext ⊆ [T₀, 2 T₀]` satisfying `HasMidBLD T₀ (topSliverM0 T₀)` and
`(B_ext.card : ℝ) / T₀ ≤ exp (-100 (L₂ T₀)²)`:
`(1 / T₀) * ∑ t ∈ B_ext, (omniLaplaceMid T₀ t)² ≤ C_cr * exp (-40 (L₂ T₀)²)`. -/
theorem mid_window_extreme_set_crush :
    ∃ C_cr T_cr : ℝ, 0 < C_cr ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_cr ∧
      (RiemannHypothesis → ∀ {T₀ Δ_M : ℝ} {B_ext : Finset ℝ},
        T_cr ≤ T₀ → 1 ≤ Δ_M →
        (∀ t ∈ B_ext, T₀ ≤ t ∧ t ≤ 2 * T₀) →
        (∀ t₁ ∈ B_ext, ∀ t₂ ∈ B_ext, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
        (∀ t ∈ B_ext, HasMidBLD T₀ (topSliverM0 T₀) t) →
        (B_ext.card : ℝ) / T₀ ≤ Real.exp (-100 * (L_2 T₀) ^ 2) →
        (1 / T₀) * ∑ t ∈ B_ext, (omniLaplaceMid T₀ t) ^ 2 ≤
          C_cr * Real.exp (-40 * (L_2 T₀) ^ 2)) := by
  obtain ⟨C_mid, T_mid, hCmid, hTmid_e3, h4th⟩ := rh_only_bld_mid_fourth_moment
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hM0_top : Tendsto topSliverM0 atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hL3_top
  have hev : ∀ᶠ T₀ : ℝ in atTop,
      max T_mid 10000 ≤ T₀ ∧ 1 ≤ topSliverM0 T₀ ∧
      20 ≤ L_3 T₀ ∧ 2 * L_3 T₀ ≤ L2Prime T₀ ∧
      4 * alpha0 T₀ ≤ Real.exp (-L2Prime T₀) := by
    have hL3_div_L2 : Tendsto (fun T : ℝ => L_3 T / L_2 T) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp hL2_top
      refine h.congr' ?_
      filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop 1)] with T hT
      simp only [Function.comp_apply, L_3, Real.rpow_one]
    filter_upwards [Filter.eventually_ge_atTop (max T_mid 10000),
      hM0_top.eventually (Filter.eventually_ge_atTop 1),
      hL2_top.eventually (Filter.eventually_ge_atTop 100),
      hL3_top.eventually (Filter.eventually_ge_atTop 20),
      (tendsto_order.mp hL3_div_L2).2 (1 / 20) (by norm_num)] with T₀ hT hM0 hL2 hL3 hrat
    have hT10k : 10000 ≤ T₀ := le_trans (le_max_right _ _) hT
    have hlogT : 0 < Real.log T₀ := Real.log_pos (by linarith)
    have hLT_ge : Real.log T₀ / 2 ≤ L_T T₀ := by
      unfold L_T; rw [Real.log_div (by linarith) (by positivity)]
      have hl2p : Real.log (2 * Real.pi) ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi), Real.pi_lt_four]
      have hlogT20 : 20 ≤ Real.log T₀ := by
        have h1 : Real.exp 100 ≤ Real.log T₀ := by
          unfold L_2 at hL2; rw [← Real.exp_log hlogT]; exact Real.exp_le_exp.mpr hL2
        linarith [Real.add_one_le_exp (100 : ℝ)]
      linarith
    have hLT_pos : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
    have he_eq : Real.exp (-L2Prime T₀) = Real.exp (11 * L_3 T₀) / Real.log T₀ := by
      unfold L2Prime; rw [show -(L_2 T₀ - 11 * L_3 T₀) = 11 * L_3 T₀ - L_2 T₀ by ring, Real.exp_sub]
      congr 1; unfold L_2; exact Real.exp_log hlogT
    have hα_le : 4 * alpha0 T₀ ≤ Real.exp (-L2Prime T₀) := by
      rw [he_eq]; unfold alpha0
      have h1 : 4 * (2 * Real.pi / L_T T₀) ≤ 16 * Real.pi / Real.log T₀ := by
        rw [show 4 * (2 * Real.pi / L_T T₀) = 8 * Real.pi / L_T T₀ by ring, div_le_div_iff₀ hLT_pos hlogT]
        nlinarith [Real.pi_pos, hLT_ge]
      have h2 : 16 * Real.pi ≤ Real.exp (11 * L_3 T₀) := by linarith [Real.add_one_le_exp (11 * L_3 T₀), Real.pi_lt_four]
      exact h1.trans (div_le_div_of_nonneg_right h2 hlogT.le)
    refine ⟨hT, hM0, hL3, ?_, hα_le⟩
    have := (div_lt_iff₀ (by linarith : 0 < L_2 T₀)).mp hrat
    unfold L2Prime; linarith
  obtain ⟨T_cr, hTcr⟩ := Filter.eventually_atTop.mp hev
  refine ⟨8 * Real.sqrt C_mid, max T_cr (Real.exp (Real.exp (Real.exp 3))), by positivity, le_max_right _ _,
    fun hRH {T₀ Δ_M B_ext} hT₀ hΔ1 hB hsep hbld hcard => ?_⟩
  obtain ⟨hTmid10k, hM0_1, hL3_20, h2L3_le, h4α0_le⟩ := hTcr T₀ (le_trans (le_max_left _ _) hT₀)
  have hTmid_le : T_mid ≤ T₀ := le_trans (le_max_left _ _) hTmid10k
  have hT10k : 10000 ≤ T₀ := le_trans (le_max_right _ _) hTmid10k
  have hT₀_pos : 0 < T₀ := by linarith
  set a : ℝ := Real.exp (-L2Prime T₀)
  set b : ℝ := Real.exp (-(2 * L_3 T₀))
  have ha_pos : 0 < a := Real.exp_pos _
  have hb_le1 : b ≤ 1 := by
    dsimp only [b]; rw [Real.exp_le_one_iff]
    have hL2 : 1 ≤ L_2 T₀ := by
      have hTe3 : Real.exp (Real.exp (Real.exp 3)) ≤ T₀ := (le_max_right _ _).trans hT₀
      unfold L_2
      have h1 : Real.exp (Real.exp 3) ≤ Real.log T₀ := by
        rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hTe3
      have h2 : Real.exp 3 ≤ Real.log (Real.log T₀) := by
        rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) h1
      linarith [Real.add_one_le_exp (3 : ℝ)]
    have : 0 ≤ L_3 T₀ := Real.log_nonneg hL2
    linarith
  have ha_le_b : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  -- Step 1: Cauchy–Schwarz on `omniLaplaceMid T₀ t = ∫_a^b ‖ζ(1/2 + α + i t)‖⁻¹ dα`
  have hcs : ∀ t ∈ B_ext, (omniLaplaceMid T₀ t) ^ 2 ≤
      ∫ α in a..b, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := fun t ht => by
    have ht2 : 2 ≤ t := by linarith [(hB t ht).1]
    have h0L3 : 0 ≤ 2 * L_3 T₀ := by
      have h1 : 0 ≤ -( -(2 * L_3 T₀)) := by
        have := Real.exp_le_one_iff.mp hb_le1; linarith
      linarith
    have heq := omniLaplaceSeg_eq_alpha_integral hRH h0L3 h2L3_le ht2
    have hcont_f : ContinuousOn (fun α : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)) (Set.Icc a b) := by
      have hc := continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + a) (b := 1 / 2 + b)
        (u₁ := t) (u₂ := t) (p := 1 / 2) (by linarith) (by linarith)
      exact (hc.comp (by fun_prop : Continuous fun α : ℝ => (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)).continuousOn
        (fun α hα => ⟨⟨by simp [hα.1], by simp [hα.2]⟩, ⟨by simp, by simp⟩⟩)).congr fun α _ => by norm_num
    have hsq_eq : ∀ α : ℝ, (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)) ^ 2 =
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := fun α => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hsq_l : (∫ α in a..b, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)) ^ 2 ≤
        (b - a) * ∫ α in a..b, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
      set g : ℝ → ℝ := fun α => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)
      have hg2 : ∀ α, (g α) ^ 2 = ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := hsq_eq
      have hint1 : IntervalIntegrable g volume a b := hcont_f.intervalIntegrable_of_Icc ha_le_b
      have hint2 : IntervalIntegrable (fun α => (g α) ^ 2) volume a b := (hcont_f.pow 2).intervalIntegrable_of_Icc ha_le_b
      simp_rw [← hg2]
      by_cases hI2 : ∫ α in a..b, (g α) ^ 2 = 0
      · have hI2' : ∫ α in Set.Ioc a b, (g α) ^ 2 = 0 := by rwa [← intervalIntegral.integral_of_le ha_le_b]
        have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le_b |>.mp hint2)).mp hI2'
        have h0 : ∫ α in a..b, g α = 0 := by
          rw [intervalIntegral.integral_of_le ha_le_b]
          exact integral_eq_zero_of_ae (hae.mono fun α hα => sq_eq_zero_iff.mp hα)
        rw [h0, hI2]; norm_num
      · have hI2_pos : 0 < ∫ α in a..b, (g α) ^ 2 :=
          lt_of_le_of_ne (intervalIntegral.integral_nonneg ha_le_b fun _ _ => sq_nonneg _) (Ne.symm hI2)
        set c : ℝ := (∫ α in a..b, g α) / (∫ α in a..b, (g α) ^ 2)
        have hq : 0 ≤ ∫ α in a..b, (1 - c * g α) ^ 2 :=
          intervalIntegral.integral_nonneg ha_le_b fun _ _ => sq_nonneg _
        have hexp : ∫ α in a..b, (1 - c * g α) ^ 2 =
            (b - a) - 2 * c * (∫ α in a..b, g α) + c ^ 2 * (∫ α in a..b, (g α) ^ 2) := by
          have hrew : (fun α => (1 - c * g α) ^ 2) = fun α => ((1 : ℝ) + (-2 * c) * g α) + (c ^ 2) * (g α) ^ 2 := by ext; ring
          rw [hrew, intervalIntegral.integral_add (intervalIntegrable_const.add (hint1.const_mul _)) (hint2.const_mul _),
            intervalIntegral.integral_add intervalIntegrable_const (hint1.const_mul _),
            intervalIntegral.integral_const, smul_eq_mul, mul_one,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
        rw [hexp] at hq
        have hmul := mul_nonneg hq hI2_pos.le
        have hsimp : ((b - a) - 2 * c * (∫ α in a..b, g α) + c ^ 2 * (∫ α in a..b, (g α) ^ 2)) * (∫ α in a..b, (g α) ^ 2) =
            (b - a) * (∫ α in a..b, (g α) ^ 2) - (∫ α in a..b, g α) ^ 2 := by
          dsimp only [c]; field_simp [hI2_pos.ne']; ring
        linarith
    have hba1 : b - a ≤ 1 := by linarith
    have hint_nn : 0 ≤ ∫ α in a..b, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) :=
      intervalIntegral.integral_nonneg ha_le_b fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    calc (omniLaplaceMid T₀ t) ^ 2
        = (∫ α in a..b, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)) ^ 2 := by
          unfold omniLaplaceMid; rw [heq]
      _ ≤ (b - a) * ∫ α in a..b, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := hsq_l
      _ ≤ 1 * ∫ α in a..b, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right hba1 hint_nn
      _ = _ := one_mul _
  -- Step 2: For each `α ∈ [a, b]`, bound `(1 / T₀) ∑_{t ∈ B_ext} ‖ζ(1/2 + α + i t)‖⁻²` via `zeta_inv_sq_le_disk_avg_rpow` (`p = 2`)
  have hα_bd : ∀ α ∈ Set.Icc a b,
      (1 / T₀) * ∑ t ∈ B_ext, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
        4 * Real.sqrt C_mid * α ^ (-(1 / 2 : ℝ)) * Real.exp (-40 * (L_2 T₀) ^ 2) := fun α hα => by
    have hα_pos : 0 < α := lt_of_lt_of_le ha_pos hα.1
    have hα_le1 : α ≤ 1 := hα.2.trans hb_le1
    set U_ext : Set ℝ := ⋃ t ∈ B_ext, Set.Icc (t - α / 2) (t + α / 2)
    have hU_meas : MeasurableSet U_ext :=
      Finset.measurableSet_biUnion B_ext fun _ _ => measurableSet_Icc
    have hU_sub : U_ext ⊆ Set.Icc (T₀ - 1) (2 * T₀ + 1) := by
      intro u hu; obtain ⟨t, ht, hI⟩ := Set.mem_iUnion₂.mp hu
      exact ⟨by linarith [(hB t ht).1, hI.1], by linarith [(hB t ht).2, hI.2]⟩
    -- Pointwise `‖ζ‖⁻² ≤ ((4 / (π α²)) ∫_{diskAt α t} ‖ζ‖⁻⁴)^{1/2}`
    have hpt_avg : ∀ t ∈ B_ext,
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
          Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)) := fun t ht => by
      have h1 := zeta_inv_sq_le_disk_avg_rpow hRH (t := t) hα_pos (by linarith [(hB t ht).1, hT10k]) (p := 2) (by norm_num)
      have hfac : 1 / (Real.pi * (α / 2) ^ 2) = 4 / (Real.pi * α ^ 2) := by field_simp [Real.pi_pos.ne', hα_pos.ne']; ring
      rw [hfac, ← Real.sqrt_eq_rpow] at h1
      simpa only [show -(2 * (2 : ℝ)) = (-4 : ℝ) by norm_num, diskAt] using h1
    -- Cauchy–Schwarz on `∑_{t ∈ B_ext} √(A_t) ≤ √|B_ext| * √(∑_{t ∈ B_ext} A_t)`
    have hcs_sum : ∑ t ∈ B_ext, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
        Real.sqrt (B_ext.card : ℝ) *
          Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)) := by
      have h1 := Finset.sum_le_sum hpt_avg
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq B_ext (fun _ => (1 : ℝ))
        (fun t => Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      have hsq_int : ∀ t ∈ B_ext,
          (Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ))) ^ 2 =
            (4 / (Real.pi * α ^ 2)) * ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ) := fun t _ =>
        Real.sq_sqrt (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
      rw [Finset.sum_congr rfl hsq_int, ← Finset.mul_sum] at h2
      have hrhs_nn : 0 ≤ Real.sqrt (B_ext.card : ℝ) *
          Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)) := by positivity
      have hsq_le : (∑ t ∈ B_ext, Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ))) ^ 2 ≤
          (Real.sqrt (B_ext.card : ℝ) *
            Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ))) ^ 2 := by
        have hsum_nn : 0 ≤ (4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
            setIntegral_nonneg (by unfold diskAt; exact measurableSet_ball) fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hsum_nn]
        exact h2
      exact h1.trans (le_of_sq_le_sq hsq_le hrhs_nn)
    -- Disjoint disks lie in `rectC ∩ {z | z.im ∈ U_ext}`; Fubini bounds by `α * T₀ * C_mid * exp (4 L₂²)`
    set R : Set ℂ := rectC (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) (T₀ - 1) (2 * T₀ + 1)
    have hf_cont : ContinuousOn (fun z : ℂ => ‖riemannZeta z‖ ^ (-4 : ℝ)) R := by
      simpa only [show -(2 * (2 : ℝ)) = (-4 : ℝ) by norm_num] using
        continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + α / 2) (b := 1 / 2 + 3 * α / 2)
          (u₁ := T₀ - 1) (u₂ := 2 * T₀ + 1) (p := 2) (by linarith) (by linarith)
    have hf_int_R : IntegrableOn (fun z : ℂ => ‖riemannZeta z‖ ^ (-4 : ℝ)) R :=
      hf_cont.integrableOn_compact (isCompact_rectC _ _ _ _)
    have hdisj := disks_pairwiseDisjoint_of_le (B := B_ext) (α := α) (Δ_M := Δ_M) (by linarith) hsep
    have hdisk_sub_R : ∀ t ∈ B_ext, diskAt α t ⊆ R := fun t ht =>
      diskAt_subset_rectC (by linarith [(hB t ht).1]) (by linarith [(hB t ht).2])
    have hdisk_sub_S : diskUnion B_ext α ⊆ R ∩ {z : ℂ | z.im ∈ U_ext} := by
      intro z hz
      obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp hz
      refine ⟨hdisk_sub_R t ht hzt, Set.mem_iUnion₂.mpr ⟨t, ht, ?_⟩⟩
      have hdist : ‖z - (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ < α / 2 :=
        (dist_eq_norm z _).symm ▸ (Metric.mem_ball.mp hzt)
      have him : |z.im - t| < α / 2 := by
        have h1 := Complex.abs_im_le_norm (z - (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        have h2 : (z - (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)).im = z.im - t := by simp
        rw [h2] at h1; linarith
      exact ⟨by linarith [(abs_lt.mp him).1], by linarith [(abs_lt.mp him).2]⟩
    have hsum_disks : ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ) ≤
        ∫ σ in Set.Icc (α / 2) (3 * α / 2), ∫ u in U_ext,
          ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) := by
      have h1 : ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ) =
          ∫ z in diskUnion B_ext α, ‖riemannZeta z‖ ^ (-4 : ℝ) :=
        (MeasureTheory.integral_biUnion_finset B_ext (fun _ _ => measurableSet_ball) hdisj
          (fun t ht => hf_int_R.mono_set (hdisk_sub_R t ht))).symm
      rw [h1]
      set S : Set ℂ := R ∩ {z : ℂ | z.im ∈ U_ext}
      have hS_int : IntegrableOn (fun z : ℂ => ‖riemannZeta z‖ ^ (-4 : ℝ)) S :=
        hf_int_R.mono_set Set.inter_subset_left
      have h2 : ∫ z in diskUnion B_ext α, ‖riemannZeta z‖ ^ (-4 : ℝ) ≤ ∫ z in S, ‖riemannZeta z‖ ^ (-4 : ℝ) :=
        setIntegral_mono_set hS_int (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          (Filter.Eventually.of_forall hdisk_sub_S)
      refine h2.trans (le_of_eq ?_)
      have hpre : Complex.measurableEquivRealProd.symm ⁻¹' S =
          Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ U_ext := by
        ext ⟨x, y⟩; simp only [S, R, rectC, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq]
        have hre : (Complex.measurableEquivRealProd.symm (x, y)).re = x := rfl
        have him : (Complex.measurableEquivRealProd.symm (x, y)).im = y := rfl
        rw [hre, him]; exact ⟨fun ⟨⟨hx, _⟩, hy⟩ => ⟨hx, hy⟩, fun ⟨hx, hy⟩ => ⟨⟨hx, hU_sub hy⟩, hy⟩⟩
      have hmap : ∫ z in S, ‖riemannZeta z‖ ^ (-4 : ℝ) =
          ∫ p in Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ U_ext,
            ‖riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-4 : ℝ) := by
        have h1 := Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
          Complex.measurableEquivRealProd.symm.measurableEmbedding (fun z : ℂ => ‖riemannZeta z‖ ^ (-4 : ℝ)) S
        rw [hpre] at h1; rw [← h1]
        refine setIntegral_congr_fun (measurableSet_Icc.prod hU_meas) fun p _ => ?_
        congr 3; apply Complex.ext <;> simp
      have hp_int : IntegrableOn (fun p : ℝ × ℝ => ‖riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
          (Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ U_ext) := by
        have hfull : IntegrableOn (fun p : ℝ × ℝ => ‖riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
            (Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ Set.Icc (T₀ - 1) (2 * T₀ + 1)) :=
          (hf_cont.comp ((Complex.continuous_ofReal.comp continuous_fst).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
            (fun p hp => ⟨by simpa using hp.1, by simpa using hp.2⟩)).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
        exact hfull.mono_set (Set.prod_mono Subset.rfl hU_sub)
      rw [hmap, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hp_int]
      have hsh : ∫ x in Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2),
            ∫ u in U_ext, ‖riemannZeta ((x : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) =
          ∫ σ in Set.Icc (α / 2) (3 * α / 2),
            ∫ u in U_ext, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith)]
        have hcomp := intervalIntegral.integral_comp_add_left
          (f := fun x : ℝ => ∫ u in U_ext, ‖riemannZeta ((x : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
          (a := α / 2) (b := 3 * α / 2) (1 / 2 : ℝ)
        simpa using hcomp.symm
      exact hsh
    -- Bound the `σ`-integral using `h4th`!
    have hσ_int_le : (1 / T₀) * ∫ σ in Set.Icc (α / 2) (3 * α / 2), ∫ u in U_ext,
        ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) ≤
        α * (C_mid * Real.exp (4 * (L_2 T₀) ^ 2)) := by
      have hint_σ : IntegrableOn (fun σ : ℝ => ∫ u in U_ext,
          ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ)) (Set.Icc (α / 2) (3 * α / 2)) := by
        have hp_int : IntegrableOn (fun p : ℝ × ℝ => ‖riemannZeta (((1 / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
            (Set.Icc (α / 2) (3 * α / 2) ×ˢ U_ext) := by
          have hfull : IntegrableOn (fun p : ℝ × ℝ => ‖riemannZeta (((1 / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
              (Set.Icc (α / 2) (3 * α / 2) ×ˢ Set.Icc (T₀ - 1) (2 * T₀ + 1)) :=
            (hf_cont.comp (((Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).add
              ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn
              (fun p hp => ⟨⟨by simp; linarith [hp.1.1], by simp; linarith [hp.1.2]⟩, by simpa using hp.2⟩)).integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)
          exact hfull.mono_set (Set.prod_mono Subset.rfl hU_sub)
        have hp_prod : Integrable (fun p : ℝ × ℝ => ‖riemannZeta (((1 / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
            ((volume.restrict (Set.Icc (α / 2) (3 * α / 2))).prod (volume.restrict U_ext)) := by
          unfold IntegrableOn at hp_int
          rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hp_int
        exact hp_prod.integral_prod_left
      have hpt_σ : ∀ σ ∈ Set.Icc (α / 2) (3 * α / 2),
          (1 / T₀) * ∫ u in U_ext, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) ≤
            C_mid * Real.exp (4 * (L_2 T₀) ^ 2) := fun σ hσ => by
        by_cases hσ1 : σ ≤ 1
        · refine h4th hRH hTmid_le (by linarith [hσ.1, hα.1]) hσ1 hU_meas hU_sub fun u hu x hx0 hx_hi => ?_
          obtain ⟨t, ht, hI⟩ := Set.mem_iUnion₂.mp hu
          have hut : |u - t| ≤ α / 2 := abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
          exact bld_disk_Ncount_transfer hT10k hM0_1 (h4α0_le.trans hα.1) hα_le1 hσ.1 hσ.2 hut (hbld t ht) x hx0 hx_hi
        · -- Wait: `σ ∈ (1, 3/2]` can only happen if `α > 2/3`, i.e., `b > 2/3`! Wait: `b = exp (-2 L₃) ≤ exp (-40) < 1/2`!!
          exfalso
          have hb_half : b ≤ 1 / 2 := by
            dsimp only [b]; rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos _) (by norm_num)]
            linarith [Real.add_one_le_exp (2 * L_3 T₀), hL3_20]
          linarith [hσ.2, hα.2]
      rw [← integral_const_mul]
      calc ∫ σ in Set.Icc (α / 2) (3 * α / 2), (1 / T₀) * ∫ u in U_ext,
              ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ)
          ≤ ∫ _σ in Set.Icc (α / 2) (3 * α / 2), (C_mid * Real.exp (4 * (L_2 T₀) ^ 2)) :=
            setIntegral_mono_on (hint_σ.const_mul _) (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hpt_σ
        _ = α * (C_mid * Real.exp (4 * (L_2 T₀) ^ 2)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
    -- Combine `hcs_sum`, `hsum_disks`, `hσ_int_le`, and `hcard`!
    have h4pi : Real.sqrt (4 / (Real.pi * α ^ 2) * α) ≤ 4 * α ^ (-(1 / 2 : ℝ)) := by
      rw [show 4 / (Real.pi * α ^ 2) * α = (4 / Real.pi) / α by field_simp [Real.pi_pos.ne', hα_pos.ne'],
        Real.sqrt_div (by positivity), Real.rpow_neg hα_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Real.sqrt_le_left (by norm_num)]; rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hexp_comb : Real.sqrt (Real.exp (-100 * (L_2 T₀) ^ 2)) * Real.sqrt (Real.exp (4 * (L_2 T₀) ^ 2)) ≤
        Real.exp (-40 * (L_2 T₀) ^ 2) := by
      rw [← Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (L_2 T₀)]
    calc (1 / T₀) * ∑ t ∈ B_ext, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)
        ≤ Real.sqrt ((B_ext.card : ℝ) / T₀) *
            Real.sqrt ((4 / (Real.pi * α ^ 2)) * ((1 / T₀) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ))) := by
          have hrew : Real.sqrt ((B_ext.card : ℝ) / T₀) *
              Real.sqrt ((4 / (Real.pi * α ^ 2)) * ((1 / T₀) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ))) =
            (1 / T₀) * (Real.sqrt (B_ext.card : ℝ) *
              Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ))) := by
            have hsum_nn : 0 ≤ (4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ) :=
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
                setIntegral_nonneg (by unfold diskAt; exact measurableSet_ball) fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
            rw [Real.sqrt_div (Nat.cast_nonneg _), show (4 / (Real.pi * α ^ 2)) * ((1 / T₀) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)) =
              ((4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)) / T₀ by ring,
              Real.sqrt_div hsum_nn]
            field_simp [hT₀_pos.ne', (Real.sqrt_pos.mpr hT₀_pos).ne']
            rw [Real.sq_sqrt hT₀_pos.le]; ring
          rw [hrew]; exact mul_le_mul_of_nonneg_left hcs_sum (by positivity)
      _ ≤ Real.sqrt (Real.exp (-100 * (L_2 T₀) ^ 2)) *
            Real.sqrt ((4 / (Real.pi * α ^ 2)) * (α * (C_mid * Real.exp (4 * (L_2 T₀) ^ 2)))) := by
          refine mul_le_mul (Real.sqrt_le_sqrt hcard) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity)))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          exact (mul_le_mul_of_nonneg_left hsum_disks (by positivity)).trans hσ_int_le
      _ = Real.sqrt (4 / (Real.pi * α ^ 2) * α) * Real.sqrt C_mid *
            (Real.sqrt (Real.exp (-100 * (L_2 T₀) ^ 2)) * Real.sqrt (Real.exp (4 * (L_2 T₀) ^ 2))) := by
          rw [show (4 / (Real.pi * α ^ 2)) * (α * (C_mid * Real.exp (4 * (L_2 T₀) ^ 2))) =
            (4 / (Real.pi * α ^ 2) * α) * (C_mid * Real.exp (4 * (L_2 T₀) ^ 2)) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_mul hCmid.le]; ring
      _ ≤ (4 * α ^ (-(1 / 2 : ℝ))) * Real.sqrt C_mid * Real.exp (-40 * (L_2 T₀) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h4pi (Real.sqrt_nonneg _)) hexp_comb (by positivity) (by positivity)
      _ = 4 * Real.sqrt C_mid * α ^ (-(1 / 2 : ℝ)) * Real.exp (-40 * (L_2 T₀) ^ 2) := by ring
  -- Step 3: Integrate over `α ∈ [a, b]` using `∫_a^b α^{-1/2} dα ≤ 2`
  have hcont_sum : ∀ t ∈ B_ext, ContinuousOn (fun α : ℝ =>
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) (Set.Icc a b) := fun t ht => by
    have hc := continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + a) (b := 1 / 2 + b)
      (u₁ := t) (u₂ := t) (p := 1) (by linarith) (by linarith [(hB t ht).1])
    exact (hc.comp (by fun_prop : Continuous fun α : ℝ => (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)).continuousOn
      (fun α hα => ⟨⟨by simp [hα.1], by simp [hα.2]⟩, ⟨by simp, by simp⟩⟩)).congr fun α _ => by norm_num
  have hsum_int : ∫ α in a..b, ∑ t ∈ B_ext, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) =
      ∑ t ∈ B_ext, ∫ α in a..b, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
    simp_rw [intervalIntegral.integral_of_le ha_le_b]
    exact MeasureTheory.integral_finsetSum B_ext fun t ht =>
      (hcont_sum t ht).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hcont_tot : ContinuousOn (fun α : ℝ => ∑ t ∈ B_ext, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
      (Set.Icc a b) := by
    have hgen : ∀ (S : Finset ℝ), (∀ t ∈ S, ContinuousOn (fun α : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) (Set.Icc a b)) →
        ContinuousOn (fun α : ℝ => ∑ t ∈ S, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) (Set.Icc a b) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => intro _; simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc a b))
      | @insert x s hx ih =>
        intro hs
        have hrew : (fun α : ℝ => ∑ t ∈ insert x s, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) =
            fun α => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (x : ℂ) * Complex.I)‖ ^ (-2 : ℝ) +
              ∑ t ∈ s, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
          ext α; exact Finset.sum_insert hx
        rw [hrew]
        exact (hs x (Finset.mem_insert_self x s)).add (ih fun t ht => hs t (Finset.mem_insert_of_mem ht))
    exact hgen B_ext hcont_sum
  have hint_rpow : ∫ α in a..b, α ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    have h1 := integral_rpow (a := a) (b := b) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
    rw [h1, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    have hb_r : b ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (Real.exp_pos _).le hb_le1 (by norm_num)
    have ha_nn : 0 ≤ a ^ (1 / 2 : ℝ) := Real.rpow_nonneg ha_pos.le _
    linarith
  calc (1 / T₀) * ∑ t ∈ B_ext, (omniLaplaceMid T₀ t) ^ 2
      ≤ (1 / T₀) * ∑ t ∈ B_ext, ∫ α in a..b, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcs) (by positivity)
    _ = ∫ α in a..b, ((1 / T₀) * ∑ t ∈ B_ext, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) := by
        rw [← hsum_int, ← intervalIntegral.integral_const_mul]
    _ ≤ ∫ α in a..b, (4 * Real.sqrt C_mid * α ^ (-(1 / 2 : ℝ)) * Real.exp (-40 * (L_2 T₀) ^ 2)) := by
        refine intervalIntegral.integral_mono_on ha_le_b
          ((continuousOn_const.mul hcont_tot).intervalIntegrable_of_Icc ha_le_b) ?_ hα_bd
        have hr : ContinuousOn (fun α : ℝ => α ^ (-(1 / 2 : ℝ))) (Set.Icc a b) :=
          continuousOn_id.rpow_const fun α hα => Or.inl (lt_of_lt_of_le ha_pos hα.1).ne'
        exact ((continuousOn_const.mul hr).mul continuousOn_const).intervalIntegrable_of_Icc ha_le_b
    _ = (4 * Real.sqrt C_mid * Real.exp (-40 * (L_2 T₀) ^ 2)) * ∫ α in a..b, α ^ (-(1 / 2 : ℝ)) := by
        have hrew : (fun α : ℝ => 4 * Real.sqrt C_mid * α ^ (-(1 / 2 : ℝ)) * Real.exp (-40 * (L_2 T₀) ^ 2)) =
          fun α => (4 * Real.sqrt C_mid * Real.exp (-40 * (L_2 T₀) ^ 2)) * α ^ (-(1 / 2 : ℝ)) := by ext α; ring
        rw [hrew, intervalIntegral.integral_const_mul]
    _ ≤ (4 * Real.sqrt C_mid * Real.exp (-40 * (L_2 T₀) ^ 2)) * 2 :=
        mul_le_mul_of_nonneg_left hint_rpow (by positivity)
    _ = 8 * Real.sqrt C_mid * Real.exp (-40 * (L_2 T₀) ^ 2) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `MidWindowFourthMoment`: exercises `mid_window_extreme_set_crush`
existence under `RiemannHypothesis` alone (zero `HardGap`). -/
example : ∃ C_cr T_cr : ℝ, 0 < C_cr ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_cr :=
  let ⟨C_cr, T_cr, hC, hT, _⟩ := mid_window_extreme_set_crush; ⟨C_cr, T_cr, hC, hT⟩

end BallotBessel.OmniSqrt2
