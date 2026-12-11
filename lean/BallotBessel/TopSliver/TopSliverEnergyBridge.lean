/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.TopSliverStripHolder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — Deliverable 2: Top-Sliver Energy Bridge (`TopSliverEnergyBridge`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Proves `omniLaplaceTop_zero_hardgap_sqrt2_energy`, bounding `(1 / T₀) ∑_{t ∈ B} (omniLaplaceTop T₀ t)² < ε`
for every `c > √2`, `ε > 0`, `Δ_M ≥ exp(c √(L₂ L₃))`, and `Δ_M`-separated `B ⊆ [T₀, 2 T₀]` obeying `HasMidBLD`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set Metric
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open BallotBessel.OmniSqrt2
open HardGapBarrier1.SubharmonicDisk

namespace BallotBessel.TopSliver

noncomputable section

/-- **Deliverable 2 — Zero-Hard-Gap Continuous-Integral Top-Sliver Energy Bound
(`omniLaplaceTop_zero_hardgap_sqrt2_energy`):**
Under `RiemannHypothesis` alone (ZERO `HardGap`), for EVERY `c > √2` and EVERY `ε > 0`, there exist
`A_cont > 0` and `T_ε ≥ 10000` such that for ALL `T₀ ≥ T_ε`, EVERY `Δ_M ≥ exp (c √(L_2 T₀ * L_3 T₀))`,
and EVERY `Δ_M`-separated `B ⊆ [T₀, 2 T₀]` obeying `HasMidBLD T₀ (topSliverM0 T₀) t`:
`(1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 ≤ 32 * 121 * (L_3 T₀)² * exp((A_cont + 1) (L_3 T₀)^{3/5} (L_4 T₀)^8 - (1/2) L_3 T₀) < ε`. -/
theorem omniLaplaceTop_zero_hardgap_sqrt2_energy (hRH : RiemannHypothesis)
    {c ε : ℝ} (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    ∃ A_cont T_ε : ℝ, 0 < A_cont ∧ 10000 ≤ T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        ∀ {Δ_M : ℝ} {B : Finset ℝ},
          Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
          (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (∀ t ∈ B, HasMidBLD T₀ (topSliverM0 T₀) t) →
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 ≤
            32 * 121 * (L_3 T₀) ^ 2 *
              Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) ∧
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 < ε := by
  obtain ⟨A_cont, T_cont, hAcont, hTcont, hMom⟩ := top_sliver_cont_abscissa_moment_bound hRH
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hL4_top : Tendsto L_4 atTop atTop := Real.tendsto_log_atTop.comp hL3_top
  have hdec := (tendsto_order.mp (top_sliver_decay_tendsto_zero A_cont)).2 ε hε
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
    filter_upwards [(tendsto_order.mp hcomp).2 1 zero_lt_one, hL2_top.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with T hlt hL2p
    simp only [Function.comp_apply] at hlt
    exact ((div_lt_iff₀ hL2p).mp hlt).le.trans_eq (one_mul _)
  have h_ev : ∀ᶠ T : ℝ in atTop,
      T_cont ≤ T ∧ 100 ≤ L_2 T ∧ 100 ≤ L_3 T ∧ 1 ≤ L_4 T ∧
      L_3 T / L_2 T < 1 / 100 ∧ (L_3 T) ^ 2 ≤ L_2 T ∧ Real.exp (2 * L_2 T) ≤ T ∧
      32 * 121 * (L_3 T) ^ 2 *
        Real.exp ((A_cont + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T) < ε :=
    (Filter.eventually_ge_atTop T_cont).and
      ((hL2_top.eventually (Filter.eventually_ge_atTop 100)).and
        ((hL3_top.eventually (Filter.eventually_ge_atTop 100)).and
          ((hL4_top.eventually (Filter.eventually_ge_atTop 1)).and
            (((tendsto_order.mp hL3_div_L2).2 (1 / 100) (by norm_num)).and
              (hL3_sq_le_L2.and (hlog2_T.and hdec))))))
  obtain ⟨T_ε, hT_ε⟩ := Filter.eventually_atTop.mp h_ev
  refine ⟨A_cont, T_ε, hAcont, le_trans hTcont (hT_ε T_ε le_rfl).1,
    fun {T₀} hT₀ {Δ_M B} hΔ_lb hB hsep hbld => ?_⟩
  obtain ⟨hT₀_cont, hL2_100, hL3_100, hL4_1, h32_small, hL3_sq, hlog2_le, hsmall_eps⟩ := hT_ε T₀ hT₀
  have hT₀_10000 : 10000 ≤ T₀ := le_trans hTcont hT₀_cont
  have hT₀_pos : 0 < T₀ := by linarith
  have hL2_pos : 0 < L_2 T₀ := by linarith
  have hL3_pos : 0 < L_3 T₀ := by linarith
  have hL3_le_L2_100 : 100 * L_3 T₀ ≤ L_2 T₀ := by
    have := (div_lt_iff₀ hL2_pos).mp h32_small; linarith
  have hL2p_ge : Real.log 3 ≤ L2Prime T₀ := by
    unfold L2Prime
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hL2p_pos : 0 < L2Prime T₀ := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL2p_ge
  have hL2p_le : L2Prime T₀ ≤ L_2 T₀ := by unfold L2Prime; linarith
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hM0_ge1 : 1 ≤ topSliverM0 T₀ := Real.one_le_rpow (by linarith) (by norm_num)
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
  have hp32 : p ≤ 3 / 2 := by
    dsimp only [p, topSliverHolderExp]
    have hrt_le : Real.sqrt (L_2 T₀ * L_3 T₀) ≤ L_2 T₀ / 10 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hL2_pos, hL3_pos, hL3_le_L2_100]
    have hdiv : u_eff / (2 * L_2 T₀) ≤ 1 / 2 := by
      rw [div_le_iff₀ (mul_pos two_pos hL2_pos)]; linarith
    linarith
  have hp_pos : 0 < p := by linarith
  have hΔ_pos : 0 < Δ_M := lt_of_lt_of_le (Real.exp_pos _) hΔ_lb
  have hc_pos : 0 < c := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hc
  have h1_le_Δ : 1 ≤ Δ_M := (Real.one_le_exp (by positivity)).trans hΔ_lb
  -- Pointwise-in-s slice bound for s ∈ [L2Prime T₀, L_2 T₀]
  set E_cont : ℝ := Real.exp (A_cont * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8)
  set Bound_s : ℝ := 32 * Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)
  have hslice : ∀ s ∈ Set.Icc (L2Prime T₀) (L_2 T₀),
      Real.exp (-2 * s) * ((1 / T₀) * ∑ t ∈ B,
        ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤ Bound_s := by
    intro s hs
    set α : ℝ := Real.exp (-s)
    have hα_pos : 0 < α := Real.exp_pos _
    have hα_le_third : α ≤ 1 / 3 := by
      dsimp only [α]; rw [one_div, ← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith [hs.1])
    have hα_le1 : α ≤ 1 := by linarith
    have hα_le_Δ : α ≤ Δ_M := hα_le1.trans h1_le_Δ
    have hα_ge_invlog : 1 / Real.log T₀ ≤ α := by
      dsimp only [α]; rw [one_div, ← Real.exp_log hlogT_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by unfold L_2 at hs; linarith [hs.2])
    set U_B : Set ℝ := ⋃ t ∈ B, Set.Icc (t - α / 2) (t + α / 2)
    have hUB_meas : MeasurableSet U_B := Finset.measurableSet_biUnion B fun _ _ => measurableSet_Icc
    have hUB_sub : U_B ⊆ Set.Icc (T₀ - 1) (2 * T₀ + 1) := by
      intro u hu
      rcases Set.mem_iUnion₂.mp hu with ⟨t, ht, hut⟩
      exact ⟨by linarith [(hB t ht).1, hut.1], by linarith [(hB t ht).2, hut.2]⟩
    -- Moment bound on U_B uniformly for σ ∈ [α/2, 3α/2]
    have hmom_σ : ∀ σ ∈ Set.Icc (α / 2) (3 * α / 2),
        ∫ u in U_B, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)) ≤
          8 * E_cont * T₀ * α ^ (-(p ^ 2)) := by
      intro σ hσ
      have hσ_lo : 1 / (2 * Real.log T₀) ≤ σ := by
        have : 1 / (2 * Real.log T₀) = (1 / Real.log T₀) / 2 := by ring
        linarith [hσ.1]
      have hσ_half : σ ≤ 1 / 2 := by linarith [hσ.2, hα_le_third]
      have hcnt : ∀ u ∈ U_B, ∀ x : ℝ, 0 < x → x ≤ (2 * T₀ + 3) / σ →
          (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤ (80 * topSliverM0 T₀ * (σ / alpha0 T₀)) * max 1 x := by
        intro u hu
        rcases Set.mem_iUnion₂.mp hu with ⟨t, ht, hut⟩
        have habs : |u - t| ≤ σ := abs_le.mpr ⟨by linarith [hut.1, hσ.1], by linarith [hut.2, hσ.1]⟩
        exact bld_top_sliver_Ncount_transfer hT₀_10000 hM0_ge1 hσ_lo (by linarith) habs (hbld t ht)
      have hm := hMom hT₀_cont hp1.le hp32 hσ_lo hσ_half hUB_meas hUB_sub hcnt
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
    -- Bound volume.real (diskUnion B α) / T₀ ≤ (π α² / 4) * (2 * exp (-u_eff))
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
    -- Combine powers of α and constants!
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
      rw [hexp_eq]; dsimp only [α]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      apply Real.exp_le_exp.mpr
      have : -s * -((p - 1) ^ 2 / p) = ((p - 1) ^ 2 / p) * s := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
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
        calc (2 : ℝ) ^ (1 - 1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [one_div_pos.mpr hp_pos])
          _ = 2 := Real.rpow_one 2
      have h8_le : (8 : ℝ) ^ (1 / p) ≤ 8 := by
        calc (8 : ℝ) ^ (1 / p) ≤ (8 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hp_pos).mpr hp1.le)
          _ = 8 := Real.rpow_one 8
      rw [hpi4]
      have h12 : (4 / Real.pi) ^ (1 / p) * (2 : ℝ) ^ (1 - 1 / p) ≤ 4 :=
        (mul_le_mul h4pi_le2 h2_le (by positivity) (by norm_num)).trans (by norm_num)
      exact (mul_le_mul h12 h8_le (by positivity) (by norm_num)).trans (by norm_num)
    have hE_pow : E_cont ^ (1 / p) ≤ E_cont := by
      dsimp only [E_cont]
      rw [← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have hinv : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1.le
      have hnn : 0 ≤ A_cont * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 := by positivity
      nlinarith only [hinv, hnn]
    -- Exponent combination: -(1 - 1/p) u_eff + ((p-1)^2/p) L_2 = -(1/p) u_eff^2 / (4 L_2) ≤ -(1/2) L_3 + (L_3)^{3/5} (L_4)^8
    have hexp_final : E_cont * Real.exp (-(1 - 1 / p) * u_eff) * Real.exp (((p - 1) ^ 2 / p) * L_2 T₀) ≤
        Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) := by
      dsimp only [E_cont]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hid := top_sliver_holder_algebraic_exponent.{0}.1 hL2_pos hu_pos
      have hp_eq : p = 1 + u_eff / (2 * L_2 T₀) := rfl
      have hcomb_eq : -(1 - 1 / p) * u_eff + ((p - 1) ^ 2 / p) * L_2 T₀ = -(1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)) := by
        rw [show ((p - 1) ^ 2 / p) * L_2 T₀ = (1 / p) * (p - 1) ^ 2 * L_2 T₀ by ring]; exact hid
      -- Since u_eff ≥ √2 √(L_2 L_3), u_eff^2 / (4 L_2) ≥ (1/2) L_3, and 1/p = 1 - (p-1)/p ≥ 1 - u_eff/(2 L_2)
      -- so -(1/p) * u_eff^2 / (4 L_2) ≤ -(1/2) L_3 + (u_eff/(2 L_2)) * (1/2) L_3 ≤ -(1/2) L_3 + (L_3)^{3/5} (L_4)^8!
      have hu2_lb : (1 / 2 : ℝ) * L_3 T₀ ≤ u_eff ^ 2 / (4 * L_2 T₀) := by
        have hsq : 2 * (L_2 T₀ * L_3 T₀) ≤ u_eff ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hu_lo 2
          rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (mul_pos hL2_pos hL3_pos).le] at this
          exact this
        rw [le_div_iff₀ (by positivity)]; linarith
      have h1p_lb : 1 - u_eff / (2 * L_2 T₀) ≤ 1 / p := by
        rw [le_div_iff₀ hp_pos, hp_eq]
        nlinarith only [sq_nonneg (u_eff / (2 * L_2 T₀))]
      have hrem_le : (u_eff / (2 * L_2 T₀)) * ((1 / 2 : ℝ) * L_3 T₀) ≤ (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 := by
        have h1 : u_eff / (2 * L_2 T₀) ≤ Real.sqrt (L_3 T₀ / L_2 T₀) := by
          rw [div_le_iff₀ (mul_pos two_pos hL2_pos)]
          have hsq : L_2 T₀ * Real.sqrt (L_3 T₀ / L_2 T₀) = Real.sqrt (L_2 T₀ * L_3 T₀) := by
            calc L_2 T₀ * Real.sqrt (L_3 T₀ / L_2 T₀)
                = Real.sqrt (L_2 T₀ ^ 2) * Real.sqrt (L_3 T₀ / L_2 T₀) := by rw [Real.sqrt_sq hL2_pos.le]
              _ = Real.sqrt (L_2 T₀ ^ 2 * (L_3 T₀ / L_2 T₀)) := (Real.sqrt_mul (sq_nonneg _) _).symm
              _ = Real.sqrt (L_2 T₀ * L_3 T₀) := by congr 1; field_simp [hL2_pos.ne']
          linarith [hu_hi, hsq]
        have hL3_half : (L_3 T₀) ^ (1 / 2 : ℝ) ≤ (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 := by
          have h1' : (L_3 T₀) ^ (1 / 2 : ℝ) ≤ (L_3 T₀) ^ (3 / 5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          exact h1'.trans (le_mul_of_one_le_right (Real.rpow_nonneg hL3_pos.le _) (one_le_pow₀ hL4_1))
        have hprod_le : (u_eff / (2 * L_2 T₀)) * ((1 / 2 : ℝ) * L_3 T₀) ≤ (L_3 T₀) ^ (1 / 2 : ℝ) := by
          have hA : u_eff / (2 * L_2 T₀) * ((1 / 2 : ℝ) * L_3 T₀) ≤
              Real.sqrt (L_3 T₀ / L_2 T₀) * L_3 T₀ :=
            mul_le_mul h1 (by linarith) (by positivity) (Real.sqrt_nonneg _)
          have hB : Real.sqrt (L_3 T₀ / L_2 T₀) * L_3 T₀ ≤ Real.sqrt (L_3 T₀) := by
            have hdiv_le : L_3 T₀ / L_2 T₀ ≤ 1 / L_3 T₀ := by
              rw [div_le_div_iff₀ hL2_pos hL3_pos]; nlinarith only [hL3_sq]
            calc Real.sqrt (L_3 T₀ / L_2 T₀) * L_3 T₀
                ≤ Real.sqrt (1 / L_3 T₀) * L_3 T₀ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiv_le) hL3_pos.le
              _ = Real.sqrt (L_3 T₀) := by
                  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hL3_pos).ne',
                    Real.mul_self_sqrt hL3_pos.le]
          exact hA.trans (hB.trans_eq (Real.sqrt_eq_rpow (L_3 T₀)))
        exact hprod_le.trans hL3_half
      have hneg_bd : -(1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)) ≤ -(1 / 2 : ℝ) * L_3 T₀ + (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 := by
        have h1 : (1 - u_eff / (2 * L_2 T₀)) * ((1 / 2 : ℝ) * L_3 T₀) ≤ (1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)) := by
          have h1p_nn' : 0 ≤ 1 - u_eff / (2 * L_2 T₀) := by
            have : u_eff / (2 * L_2 T₀) ≤ 1 / 2 := by linarith [hp32]
            linarith
          exact mul_le_mul h1p_lb hu2_lb (by positivity) (by positivity)
        linarith [h1, hrem_le]
      rw [add_assoc, hcomb_eq]; linarith
    have hexp2s : Real.exp (-2 * s) = α ^ 2 := by
      dsimp only [α]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hα2_cancel : α ^ 2 * (4 / (Real.pi * α ^ 2)) = 4 / Real.pi := by
      field_simp [hα_pos.ne', Real.pi_pos.ne']
    calc Real.exp (-2 * s) * ((1 / T₀) * ∑ t ∈ B,
            ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
        ≤ α ^ 2 * ((4 / (Real.pi * α ^ 2)) * (volume.real (diskUnion B α) / T₀) ^ (1 - 1 / p) *
            (α * (8 * E_cont * T₀ * α ^ (-(p ^ 2)) / T₀)) ^ (1 / p)) := by
          rw [hexp2s]; exact mul_le_mul_of_nonneg_left hhold (sq_nonneg _)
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
      _ ≤ Bound_s := mul_le_mul_of_nonneg_left hexp_final (by norm_num)
  -- Sum Cauchy–Schwarz over B, swap finite sum and integral, integrate Bound_s over [L2Prime T₀, L_2 T₀]
  have hint_t : ∀ t ∈ B, IntervalIntegrable (fun s : ℝ =>
      Real.exp (-2 * s) * ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
      volume (L2Prime T₀) (L_2 T₀) := fun t ht => by
    have hmap : Continuous (fun s : ℝ => (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
    have hne1 : ∀ s ∈ Set.Icc (L2Prime T₀) (L_2 T₀),
        (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun s _ heq => by
      have him := congr_arg Complex.im heq
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
        Complex.one_im, mul_zero, mul_one, zero_add] at him
      linarith [(hB t ht).1]
    have hζ_cont : ContinuousOn (fun s : ℝ =>
        ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) (Set.Icc (L2Prime T₀) (L_2 T₀)) :=
      ContinuousOn.norm (fun s hs =>
        ((differentiableAt_riemannZeta (hne1 s hs)).continuousAt.comp
          (g := riemannZeta) (f := fun v : ℝ => (((1 / 2 + Real.exp (-v) : ℝ) : ℂ) + (t : ℂ) * Complex.I))
          hmap.continuousAt).continuousWithinAt)
    have hζ_ne : ∀ s ∈ Set.Icc (L2Prime T₀) (L_2 T₀),
        ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≠ 0 := fun s _ =>
      norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH (Real.exp_pos _) (by linarith [(hB t ht).1]))
    have hcont : ContinuousOn (fun s : ℝ =>
        Real.exp (-2 * s) * ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
        (Set.Icc (L2Prime T₀) (L_2 T₀)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hζ_cont.rpow_const fun s hs => Or.inl (hζ_ne s hs))
    exact hcont.intervalIntegrable_of_Icc hL2p_le
  have hmain_bound : (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 ≤
      32 * 121 * (L_3 T₀) ^ 2 *
        Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) := by
    calc (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2
        ≤ (1 / T₀) * ∑ t ∈ B, (11 * L_3 T₀) * ∫ s in L2Prime T₀..L_2 T₀,
            Real.exp (-2 * s) * ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun t ht => omniLaplaceTop_sq_le_cs hRH (by linarith) hL2p_pos hL2p_le (hB t ht).1)
            (by positivity)
      _ = (11 * L_3 T₀) * ((1 / T₀) * ∑ t ∈ B, ∫ s in L2Prime T₀..L_2 T₀,
            Real.exp (-2 * s) * ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) := by
          rw [← Finset.mul_sum]; ring
      _ = (11 * L_3 T₀) * ∫ s in L2Prime T₀..L_2 T₀,
            Real.exp (-2 * s) * ((1 / T₀) * ∑ t ∈ B,
              ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) := by
          have hint_sum : ∑ t ∈ B, ∫ s in L2Prime T₀..L_2 T₀,
                Real.exp (-2 * s) * ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) =
              ∫ s in L2Prime T₀..L_2 T₀, ∑ t ∈ B,
                Real.exp (-2 * s) * ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
            revert hint_t
            refine Finset.induction_on B ?_ ?_
            · intro _; simp
            · intro a S ha ih hS
              have hsum_int : IntervalIntegrable (fun s => ∑ t ∈ S,
                  Real.exp (-2 * s) * ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
                  volume (L2Prime T₀) (L_2 T₀) :=
                (IntervalIntegrable.sum S fun t ht => hS t (Finset.mem_insert_of_mem ht)).congr
                  fun s _ => by simp only [Finset.sum_apply]
              rw [Finset.sum_insert ha, ih fun t ht => hS t (Finset.mem_insert_of_mem ht),
                ← intervalIntegral.integral_add (hS a (Finset.mem_insert_self a S)) hsum_int]
              refine intervalIntegral.integral_congr fun s _ => by rw [Finset.sum_insert ha]
          rw [hint_sum, ← intervalIntegral.integral_const_mul]
          congr 1; refine intervalIntegral.integral_congr fun s _ => ?_
          rw [← Finset.mul_sum]; ring
      _ ≤ (11 * L_3 T₀) * ∫ _s in L2Prime T₀..L_2 T₀, Bound_s := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine intervalIntegral.integral_mono_on hL2p_le ?_ intervalIntegrable_const hslice
          have h1 := (IntervalIntegrable.sum B hint_t).const_mul (1 / T₀)
          refine h1.congr fun s _ => ?_
          simp only [Finset.sum_apply]; rw [← Finset.mul_sum]; ring
      _ = (11 * L_3 T₀) * ((L_2 T₀ - L2Prime T₀) * Bound_s) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = 32 * 121 * (L_3 T₀) ^ 2 *
            Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) := by
          unfold L2Prime; dsimp only [Bound_s]; ring
  exact ⟨hmain_bound, lt_of_le_of_lt hmain_bound hsmall_eps⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: under `RiemannHypothesis`, `omniLaplaceTop_zero_hardgap_sqrt2_energy` yields
positive `(A_cont, T_ε)` at `c = 3 / 2, ε = 1 / 9`. -/
example (hRH : RiemannHypothesis) : ∃ A_cont T_ε : ℝ, 0 < A_cont ∧ 10000 ≤ T_ε := by
  have hc : Real.sqrt 2 < (3 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨A, T, hA, hT, _⟩ := omniLaplaceTop_zero_hardgap_sqrt2_energy hRH hc (by norm_num : (0 : ℝ) < 1 / 9)
  exact ⟨A, T, hA, hT⟩

end BallotBessel.TopSliver
