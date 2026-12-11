/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.UniformContHarper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — Deliverable 1: Continuous-Abscissa Top-Sliver Moment Bound (`TopSliverContMoment`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Specializes `uniform_growing_cont_moment_bound` to `M₀ = (L_3 T)^{1/5}` and `p ∈ [1, 3/2]`,
proves `measurableSet_hasMidBLD_Icc`, and exports `top_sliver_hasMidBLD_s_moment_bound`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Filter MeasureTheory Set
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambda
open BallotBessel.CZCover
open BallotBessel.OmniSqrt2

namespace BallotBessel.TopSliver

noncomputable section

/-! ## 2. Specialization to `M₀ = (L_3 T)^{1/5}` & `p ∈ [1, 3/2]` -/

/-- **Continuous-Abscissa Top-Sliver Moment Bound (`top_sliver_cont_abscissa_moment_bound`):**
Under `RiemannHypothesis`, there exist universal constants `A_cont > 0` and `T_cont ≥ 10000` such
that for EVERY `T ≥ T_cont`, EVERY `p ∈ [1, 3 / 2]`, EVERY continuous abscissa
`σ ∈ [1 / (2 * Real.log T), 1 / 2]`, and EVERY measurable `U ⊆ Set.Icc (T - 1) (2 * T + 1)`
obeying the `BLD(M₀)` zero-density transfer bound at `M₀ = topSliverM0 T = (L_3 T)^{1/5}`:
`∫ u in U, ‖riemannZeta (1/2 + σ + i u)‖ ^ (-(2 * p)) ≤ exp(A_cont * (L_3 T)^{3/5} * (L_4 T)^8) * T * σ ^ (-(p ^ 2))`. -/
theorem top_sliver_cont_abscissa_moment_bound (hRH : RiemannHypothesis) :
    ∃ A_cont T_cont : ℝ, 0 < A_cont ∧ 10000 ≤ T_cont ∧
      ∀ {T p σ : ℝ} {U : Set ℝ},
        T_cont ≤ T → 1 ≤ p → p ≤ 3 / 2 →
        1 / (2 * Real.log T) ≤ σ → σ ≤ 1 / 2 →
        MeasurableSet U → U ⊆ Set.Icc (T - 1) (2 * T + 1) →
        (∀ u ∈ U, ∀ x : ℝ, 0 < x → x ≤ (2 * T + 3) / σ →
          (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤
            (80 * topSliverM0 T * (σ / alpha0 T)) * max 1 x) →
        ∫ u in U, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)) ≤
          Real.exp (A_cont * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) * T * σ ^ (-(p ^ 2)) := by
  obtain ⟨K₀_c, A_c, T₀, hK0, hAc, hT₀_10000, hMom⟩ :=
    uniform_growing_cont_moment_bound hRH (K_max := 3 / 2) (by norm_num)
  set C_fac : ℝ := 40 * C_roof
  have hCfac_ge16 : 16 ≤ C_fac := by
    dsimp only [C_fac, C_roof]; linarith [Real.pi_gt_three]
  have hCfac_pos : 0 < C_fac := by linarith
  set A_cont : ℝ := A_c * C_fac ^ 3 * 2 ^ 8 + max 0 (Real.log K₀_c) + 1
  have hAcont_pos : 0 < A_cont := by positivity
  -- Threshold so L_3 T ≥ exp 1, L_4 T ≥ max 1 (log C_fac), 4 * C_fac * L_3 T ≤ L_2 T
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hL4_top : Tendsto L_4 atTop atTop := Real.tendsto_log_atTop.comp hL3_top
  have hL3_L2 : ∀ᶠ T : ℝ in atTop, 4 * C_fac * L_3 T ≤ L_2 T := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL2_top
    have hlt := (tendsto_order.mp h).2 (1 / (4 * C_fac)) (by positivity)
    filter_upwards [hlt, hL2_top.eventually (eventually_gt_atTop (0 : ℝ))] with T hT hL2p
    simp only [Function.comp_apply, pow_one, one_mul, add_zero] at hT
    have hdiv := (div_lt_iff₀ hL2p).mp hT
    have h1 := mul_le_mul_of_nonneg_left hdiv.le (by positivity : 0 ≤ 4 * C_fac)
    rwa [show 4 * C_fac * (1 / (4 * C_fac) * L_2 T) = L_2 T by field_simp [hCfac_pos.ne']] at h1
  have h_ev : ∀ᶠ T : ℝ in atTop,
      T₀ ≤ T ∧ Real.exp 1 ≤ L_3 T ∧ max 1 (Real.log C_fac) ≤ L_4 T ∧ 4 * C_fac * L_3 T ≤ L_2 T :=
    (eventually_ge_atTop T₀).and
      ((hL3_top.eventually (eventually_ge_atTop (Real.exp 1))).and
        ((hL4_top.eventually (eventually_ge_atTop (max 1 (Real.log C_fac)))).and hL3_L2))
  obtain ⟨T_cont, hT_cont⟩ := eventually_atTop.mp h_ev
  refine ⟨A_cont, T_cont, hAcont_pos, le_trans hT₀_10000 (hT_cont T_cont le_rfl).1,
    fun {T p σ U} hT hp1 hp32 hσ_lo hσ_half hU_meas hU_sub hcnt => ?_⟩
  obtain ⟨hT_T0, hL3_e, hL4_ge, hL3_le_L2⟩ := hT_cont T hT
  have hL3_ge1 : (1 : ℝ) ≤ L_3 T := (Real.one_le_exp zero_le_one).trans hL3_e
  have hL3_pos : 0 < L_3 T := by linarith
  have hL4_ge1 : (1 : ℝ) ≤ L_4 T := le_trans (le_max_left _ _) hL4_ge
  have hL4_logC : Real.log C_fac ≤ L_4 T := le_trans (le_max_right _ _) hL4_ge
  have hM0_ge1 : 1 ≤ topSliverM0 T := Real.one_le_rpow hL3_ge1 (by norm_num)
  have hM0_le_L3 : topSliverM0 T ≤ L_3 T := by
    unfold topSliverM0
    calc (L_3 T) ^ (1 / 5 : ℝ) ≤ (L_3 T) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL3_ge1 (by norm_num)
      _ = L_3 T := Real.rpow_one _
  have hC1_lo : 16 ≤ 40 * C_roof * topSliverM0 T := by
    change 16 ≤ C_fac * topSliverM0 T; nlinarith only [hCfac_ge16, hM0_ge1]
  have hC1_hi : 40 * C_roof * topSliverM0 T ≤ L_2 T / 4 := by
    change C_fac * topSliverM0 T ≤ L_2 T / 4
    have : C_fac * topSliverM0 T ≤ C_fac * L_3 T := mul_le_mul_of_nonneg_left hM0_le_L3 hCfac_pos.le
    linarith only [this, hL3_le_L2]
  have hmain := hMom hT_T0 (by linarith only [hp1]) hp32 hM0_ge1 hC1_lo hC1_hi hσ_lo hσ_half hU_meas hU_sub hcnt
  have hTpos : 0 < T := by linarith [le_trans hT₀_10000 hT_T0]
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith [le_trans hT₀_10000 hT_T0])
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  -- Bound C₁ ^ (2 p) ≤ C_fac ^ 3 * (L_3 T) ^ (3/5) and log C₁ ≤ 2 * L_4 T
  have hC1_pow : (40 * C_roof * topSliverM0 T) ^ (2 * p) ≤ C_fac ^ 3 * (L_3 T) ^ (3 / 5 : ℝ) := by
    change (C_fac * (L_3 T) ^ (1 / 5 : ℝ)) ^ (2 * p) ≤ C_fac ^ 3 * (L_3 T) ^ (3 / 5 : ℝ)
    rw [Real.mul_rpow hCfac_pos.le (Real.rpow_nonneg hL3_pos.le _), ← Real.rpow_mul hL3_pos.le]
    have h1 : C_fac ^ (2 * p) ≤ C_fac ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hCfac_ge16]) (by linarith only [hp32])
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    have h2 : (L_3 T) ^ ((1 / 5 : ℝ) * (2 * p)) ≤ (L_3 T) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL3_ge1 (by linarith only [hp32])
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hL3_pos.le _) (by positivity)
  have hlogC1 : Real.log (40 * C_roof * topSliverM0 T) ≤ 2 * L_4 T := by
    change Real.log (C_fac * (L_3 T) ^ (1 / 5 : ℝ)) ≤ 2 * L_4 T
    rw [Real.log_mul hCfac_pos.ne' (Real.rpow_pos_of_pos hL3_pos _).ne', Real.log_rpow hL3_pos]
    change Real.log C_fac + (1 / 5 : ℝ) * L_4 T ≤ 2 * L_4 T
    linarith only [hL4_logC, hL4_ge1]
  have hlogC1_nn : 0 ≤ Real.log (40 * C_roof * topSliverM0 T) := Real.log_nonneg (by linarith only [hC1_lo])
  have hL34_ge1 : (1 : ℝ) ≤ (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hL3_ge1 (by norm_num)) (one_le_pow₀ hL4_ge1)
  have hK0_exp : K₀_c ≤ Real.exp (max 0 (Real.log K₀_c) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) := by
    calc K₀_c = Real.exp (Real.log K₀_c) := (Real.exp_log hK0).symm
      _ ≤ Real.exp (max 0 (Real.log K₀_c) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) := by
        apply Real.exp_le_exp.mpr
        have h1 : Real.log K₀_c ≤ max 0 (Real.log K₀_c) := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_left hL34_ge1 (le_max_left (0 : ℝ) (Real.log K₀_c))
        linarith only [h1, h2, show max 0 (Real.log K₀_c) * ((L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) =
          max 0 (Real.log K₀_c) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 by ring]
  have hprod_exp : K₀_c * Real.exp (A_c * (40 * C_roof * topSliverM0 T) ^ (2 * p) *
        (Real.log (40 * C_roof * topSliverM0 T)) ^ 8) ≤
      Real.exp (A_cont * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) := by
    have hterm1 : A_c * (40 * C_roof * topSliverM0 T) ^ (2 * p) *
          (Real.log (40 * C_roof * topSliverM0 T)) ^ 8 ≤
        A_c * C_fac ^ 3 * 2 ^ 8 * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 := by
      have hpow8 : (Real.log (40 * C_roof * topSliverM0 T)) ^ 8 ≤ 2 ^ 8 * (L_4 T) ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hlogC1_nn hlogC1 8
      calc A_c * (40 * C_roof * topSliverM0 T) ^ (2 * p) * (Real.log (40 * C_roof * topSliverM0 T)) ^ 8
          ≤ A_c * (C_fac ^ 3 * (L_3 T) ^ (3 / 5 : ℝ)) * (2 ^ 8 * (L_4 T) ^ 8) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hC1_pow hAc.le) hpow8 (pow_nonneg hlogC1_nn 8) (by positivity)
        _ = _ := by ring
    calc K₀_c * Real.exp (A_c * (40 * C_roof * topSliverM0 T) ^ (2 * p) *
            (Real.log (40 * C_roof * topSliverM0 T)) ^ 8)
        ≤ Real.exp (max 0 (Real.log K₀_c) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) *
            Real.exp (A_c * C_fac ^ 3 * 2 ^ 8 * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) :=
          mul_le_mul hK0_exp (Real.exp_le_exp.mpr hterm1) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((A_c * C_fac ^ 3 * 2 ^ 8 + max 0 (Real.log K₀_c)) *
            (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (A_cont * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) := by
          apply Real.exp_le_exp.mpr; dsimp only [A_cont]; nlinarith only [hL34_ge1]
  exact hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_exp hTpos.le)
    (Real.rpow_nonneg hσ_pos.le _))

/-! ## 3. Measurability of `{t ∈ [T₀, 2 T₀] | HasMidBLD T₀ M₀ t}` & Deliverable 1 `s`-Moment Bound -/


/-- For fixed `R ∈ [0, 3 T₀]`, `t ↦ (Zeta23.Ncount (t - R) (t + R) : ℝ)` agrees on `Set.Icc T₀ (2 T₀)`
with a finite sum of measurable interval indicators. -/
private lemma measurableOn_Ncount_Icc {T₀ R M₀ : ℝ} (_hT₀ : 0 < T₀) (_hR0 : 0 ≤ R) (hR3 : R ≤ 3 * T₀) :
    MeasurableSet {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧
      (Zeta23.Ncount (t - R) (t + R) : ℝ) ≤ 2 * M₀ * (R / alpha0 T₀)} := by
  have hfin := Zeta23.zetaSeam.finite_window (-2 * T₀) (5 * T₀)
  set Z_big : Finset ℂ := hfin.toFinset
  let f : ℝ → ℝ := fun t =>
    ∑ ρ ∈ Z_big, (Set.Ico (ρ.im - R) (ρ.im + R)).indicator (fun _ => (Zeta23.zeroMult ρ : ℝ)) t
  have hf_meas : Measurable f := by
    refine Finset.measurable_sum Z_big fun ρ _ => ?_
    exact measurable_const.indicator measurableSet_Ico
  have hagree : ∀ t ∈ Set.Icc T₀ (2 * T₀), (Zeta23.Ncount (t - R) (t + R) : ℝ) = f t := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
    unfold Zeta23.Ncount
    have hsub : Zeta23.zerosIn (t - R) (t + R) ⊆ (Z_big : Set ℂ) := fun ρ hρ => by
      dsimp only [Z_big]; rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨hρ.1, by linarith [hρ.2.1], by linarith [hρ.2.2]⟩
    have hfin_loc : (Zeta23.zerosIn (t - R) (t + R)).Finite := hfin.subset (fun ρ hρ => by
      have := hsub hρ; dsimp only [Z_big] at this; rwa [Finset.mem_coe, Set.Finite.mem_toFinset] at this)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin_loc, Nat.cast_sum]
    dsimp only [f]
    have hsum_ind : ∑ ρ ∈ Z_big, (Set.Ico (ρ.im - R) (ρ.im + R)).indicator (fun _ => (Zeta23.zeroMult ρ : ℝ)) t =
        ∑ ρ ∈ Z_big.filter (fun ρ => t ∈ Set.Ico (ρ.im - R) (ρ.im + R)), (Zeta23.zeroMult ρ : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => by
        by_cases h : t ∈ Set.Ico (ρ.im - R) (ρ.im + R) <;> simp [Set.indicator, h]
    rw [hsum_ind]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ρ
    simp only [Z_big, Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_Ico]
    constructor
    · intro hρ
      refine ⟨⟨hρ.1, by linarith [hρ.2.1], by linarith [hρ.2.2]⟩, by linarith [hρ.2.2], by linarith [hρ.2.1]⟩
    · intro ⟨⟨hnt, _, _⟩, h1, h2⟩
      exact ⟨hnt, by linarith, by linarith⟩
  have hset_eq : {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧
        (Zeta23.Ncount (t - R) (t + R) : ℝ) ≤ 2 * M₀ * (R / alpha0 T₀)} =
      Set.Icc T₀ (2 * T₀) ∩ f ⁻¹' Set.Iic (2 * M₀ * (R / alpha0 T₀)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun ⟨ht, hle⟩ => ⟨ht, hagree t ht ▸ hle⟩, fun ⟨ht, hle⟩ => ⟨ht, (hagree t ht).symm ▸ hle⟩⟩
  rw [hset_eq]
  exact measurableSet_Icc.inter (hf_meas measurableSet_Iic)

/-- **Measurability of `{t ∈ [T₀, 2 T₀] | HasMidBLD T₀ M₀ t}` (`measurableSet_hasMidBLD_Icc`):** -/
theorem measurableSet_hasMidBLD_Icc {T₀ M₀ : ℝ} (hT₀ : 1000 ≤ T₀) (hM₀ : 0 ≤ M₀) :
    MeasurableSet {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧ HasMidBLD T₀ M₀ t} := by
  have hT₀_pos : 0 < T₀ := by linarith
  have hα₀_pos : 0 < alpha0 T₀ := alpha0_pos (by linarith [Real.pi_lt_four])
  have hα₀_le : alpha0 T₀ ≤ 3 * T₀ := by
    have hLT : 1 ≤ L_T T₀ := by
      have := half_log_le_L_T (by linarith : 100 ≤ T₀)
      have hlog : 2 ≤ Real.log T₀ := by
        rw [Real.le_log_iff_exp_le hT₀_pos]
        have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 2
        rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
      linarith
    unfold alpha0
    calc 2 * Real.pi / L_T T₀ ≤ 2 * Real.pi / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hLT
      _ = 2 * Real.pi := div_one _
      _ ≤ 3 * T₀ := by linarith [Real.pi_lt_four]
  let S_end : Set ℝ := {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧
    (Zeta23.Ncount (t - 3 * T₀) (t + 3 * T₀) : ℝ) ≤ 2 * M₀ * (3 * T₀ / alpha0 T₀)}
  let S_rat : ℚ → Set ℝ := fun q =>
    if alpha0 T₀ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 3 * T₀ then
      {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧
        (Zeta23.Ncount (t - (q : ℝ)) (t + (q : ℝ)) : ℝ) ≤ 2 * M₀ * ((q : ℝ) / alpha0 T₀)}
    else Set.Icc T₀ (2 * T₀)
  have hset_eq : {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧ HasMidBLD T₀ M₀ t} =
      S_end ∩ ⋂ q : ℚ, S_rat q := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, S_end, S_rat]
    constructor
    · intro ⟨ht, hbld⟩
      refine ⟨⟨ht, hbld (3 * T₀) hα₀_le le_rfl⟩, fun q => ?_⟩
      by_cases hq : alpha0 T₀ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 3 * T₀
      · simp only [hq, and_self, ite_true, Set.mem_ofPred_eq]
        exact ⟨ht, hbld (q : ℝ) hq.1 hq.2⟩
      · simp only [hq, ite_false]; exact ht
    · intro ⟨⟨ht, hend⟩, hrat⟩
      refine ⟨ht, fun R hR1 hR2 => ?_⟩
      rcases eq_or_lt_of_le hR2 with rfl | hR_lt
      · exact hend
      · apply le_of_forall_pos_le_add
        intro ε hε
        set δ : ℝ := min (3 * T₀ - R) (ε * alpha0 T₀ / (2 * M₀ + 1))
        have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (mul_pos hε hα₀_pos) (by linarith))
        obtain ⟨q, hRq, hqδ⟩ := exists_rat_btwn (show R < R + δ by linarith)
        have hq_lo : alpha0 T₀ ≤ (q : ℝ) := hR1.trans hRq.le
        have hq_hi : (q : ℝ) ≤ 3 * T₀ := by linarith [min_le_left (3 * T₀ - R) (ε * alpha0 T₀ / (2 * M₀ + 1))]
        have hq_mem := hrat q
        simp only [hq_lo, hq_hi, and_self, ite_true, Set.mem_ofPred_eq] at hq_mem
        have hmono : (Zeta23.Ncount (t - R) (t + R) : ℝ) ≤ (Zeta23.Ncount (t - (q : ℝ)) (t + (q : ℝ)) : ℝ) := by
          exact_mod_cast Zeta23.Ncount_mono (by linarith) (by linarith)
        have hdiff : 2 * M₀ * ((q : ℝ) / alpha0 T₀) - 2 * M₀ * (R / alpha0 T₀) ≤ ε := by
          have hqR : (q : ℝ) - R ≤ ε * alpha0 T₀ / (2 * M₀ + 1) := by
            linarith [min_le_right (3 * T₀ - R) (ε * alpha0 T₀ / (2 * M₀ + 1))]
          have hrew : 2 * M₀ * ((q : ℝ) / alpha0 T₀) - 2 * M₀ * (R / alpha0 T₀) =
              (2 * M₀ / alpha0 T₀) * ((q : ℝ) - R) := by ring
          rw [hrew]
          calc (2 * M₀ / alpha0 T₀) * ((q : ℝ) - R)
              ≤ (2 * M₀ / alpha0 T₀) * (ε * alpha0 T₀ / (2 * M₀ + 1)) :=
                mul_le_mul_of_nonneg_left hqR (by positivity)
            _ = ε * (2 * M₀ / (2 * M₀ + 1)) := by field_simp [hα₀_pos.ne', (by linarith : 2 * M₀ + 1 ≠ 0)]
            _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
            _ = ε := mul_one _
        linarith [hmono, hq_mem.2, hdiff]
  rw [hset_eq]
  refine (measurableOn_Ncount_Icc hT₀_pos (by linarith) le_rfl).inter (MeasurableSet.iInter fun q => ?_)
  dsimp only [S_rat]
  by_cases hq : alpha0 T₀ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 3 * T₀
  · simp only [hq, and_self, ite_true]
    exact measurableOn_Ncount_Icc hT₀_pos (hα₀_pos.le.trans hq.1) hq.2
  · simp only [hq, ite_false]; exact measurableSet_Icc

/-- **Deliverable 1 — Continuous-Abscissa Top-Sliver `s`-Moment Bound on `HasMidBLD` (`top_sliver_hasMidBLD_s_moment_bound`):**
Under `RiemannHypothesis` alone, for EVERY `T₀ ≥ T_cont`, EVERY `s ∈ [L_2 T₀ - 11 * L_3 T₀, L_2 T₀]`,
and EVERY `p ∈ [1, 3 / 2]` (including `p = topSliverHolderExp T₀ u_eff`), setting `M₀ = topSliverM0 T₀ = (L_3 T₀)^{1/5}`:
`∫ t in {t ∈ Set.Icc T₀ (2 * T₀) | HasMidBLD T₀ M₀ t}, ‖riemannZeta (1/2 + exp (-s) + i t)‖ ^ (-(2 * p)) ≤ exp(A_cont * (L_3 T₀)^{3/5} * (L_4 T₀)^8) * T₀ * exp(p² * s)`. -/
theorem top_sliver_hasMidBLD_s_moment_bound (hRH : RiemannHypothesis) :
    ∃ A_cont T_cont : ℝ, 0 < A_cont ∧ 10000 ≤ T_cont ∧
      ∀ {T₀ s p : ℝ}, T_cont ≤ T₀ →
        L_2 T₀ - 11 * L_3 T₀ ≤ s → s ≤ L_2 T₀ →
        1 ≤ p → p ≤ 3 / 2 →
        ∫ t in {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧ HasMidBLD T₀ (topSliverM0 T₀) t},
          ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * p)) ≤
          Real.exp (A_cont * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) * T₀ * Real.exp (p ^ 2 * s) := by
  obtain ⟨A_cont, T₁, hAcont, hT₁, hMom⟩ := top_sliver_cont_abscissa_moment_bound hRH
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hL2_11L3 : ∀ᶠ T : ℝ in atTop, 11 * L_3 T + Real.log 2 ≤ L_2 T := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL2_top
    have hlt := (tendsto_order.mp h).2 (1 / 22) (by norm_num)
    filter_upwards [hlt, hL2_top.eventually (eventually_ge_atTop (4 * Real.log 2 + 4))] with T hT hL2p
    simp only [Function.comp_apply, pow_one, one_mul, add_zero] at hT
    have hpos : 0 < L_2 T := by linarith [Real.log_pos one_lt_two]
    have hdiv := (div_lt_iff₀ hpos).mp hT
    unfold L_3; linarith
  have h_ev : ∀ᶠ T : ℝ in atTop, T₁ ≤ T ∧ 1 ≤ L_3 T ∧ 11 * L_3 T + Real.log 2 ≤ L_2 T :=
    (eventually_ge_atTop T₁).and ((hL3_top.eventually (eventually_ge_atTop (1 : ℝ))).and hL2_11L3)
  obtain ⟨T_cont, hT_cont⟩ := eventually_atTop.mp h_ev
  refine ⟨A_cont, T_cont, hAcont, le_trans hT₁ (hT_cont T_cont le_rfl).1,
    fun {T₀ s p} hT₀ hs_lo hs_hi hp1 hp32 => ?_⟩
  obtain ⟨hT₀_T1, hL3_1, h11L3⟩ := hT_cont T₀ hT₀
  have hT₀_10000 : 10000 ≤ T₀ := le_trans hT₁ hT₀_T1
  have hT₀_pos : 0 < T₀ := by linarith
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  set σ : ℝ := Real.exp (-s)
  have hσ_lo : 1 / (2 * Real.log T₀) ≤ σ := by
    have h1 : 1 / Real.log T₀ ≤ σ := by
      dsimp only [σ]
      rw [one_div, ← Real.exp_log hlogT_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by unfold L_2 at hs_hi; linarith)
    have h2 : 1 / (2 * Real.log T₀) ≤ 1 / Real.log T₀ :=
      one_div_le_one_div_of_le hlogT_pos (by linarith)
    exact h2.trans h1
  have hσ_half : σ ≤ 1 / 2 := by
    dsimp only [σ]
    rw [one_div, ← Real.exp_log two_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hM₀_ge1 : 1 ≤ topSliverM0 T₀ := Real.one_le_rpow hL3_1 (by norm_num)
  set U : Set ℝ := {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧ HasMidBLD T₀ (topSliverM0 T₀) t}
  have hU_meas : MeasurableSet U := measurableSet_hasMidBLD_Icc (by linarith) (by linarith)
  have hU_sub : U ⊆ Set.Icc (T₀ - 1) (2 * T₀ + 1) := fun t ht =>
    ⟨by linarith [(Set.mem_Icc.mp ht.1).1], by linarith [(Set.mem_Icc.mp ht.1).2]⟩
  have hcnt : ∀ u ∈ U, ∀ x : ℝ, 0 < x → x ≤ (2 * T₀ + 3) / σ →
      (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤ (80 * topSliverM0 T₀ * (σ / alpha0 T₀)) * max 1 x :=
    fun u hu => bld_top_sliver_Ncount_transfer hT₀_10000 hM₀_ge1 hσ_lo (by linarith)
      (by simp [abs_zero]; exact (Real.exp_pos _).le) hu.2
  have hbd := hMom hT₀_T1 hp1 hp32 hσ_lo hσ_half hU_meas hU_sub hcnt
  have hσ_pow : σ ^ (-(p ^ 2)) = Real.exp (p ^ 2 * s) := by
    dsimp only [σ]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; ring
  rwa [hσ_pow] at hbd

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `measurableSet_hasMidBLD_Icc` holds at `T₀ = 1000, M₀ = 2`. -/
example : MeasurableSet {t : ℝ | t ∈ Set.Icc (1000 : ℝ) (2 * 1000) ∧ HasMidBLD 1000 2 t} :=
  measurableSet_hasMidBLD_Icc (by norm_num) (by norm_num)

end BallotBessel.TopSliver
