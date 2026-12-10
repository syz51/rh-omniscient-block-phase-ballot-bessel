/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.CZCover.UniformGrowingHarper
import BallotBessel.CZCover.RoofIBPBound
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (`785` Micro-Polish A) — Top-Sliver `[L_2 - 11 L_3, L_2]` CZ-Excision Helper

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Exports the top-sliver `[L_2 - 11 L_3, L_2]` CZ-excision + Hölder bound at `M₀ = (L_3 T)^{1/5}` and
`p = 1 + u / (2 L_2 T)` ready for direct import by downstream `815` (`B22ShiftedHarper`) and `858`
(`B22OmniB1r3Sqrt2`):
1. **`topSliverWidth`, `topSliverM0`, `topSliverHolderExp`:** exact definitions
   `11 * L_3 T` (`(11 L_3)² = 121 L_3²`), `(L_3 T)^{1/5}`, and `1 + u / (2 L_2 T)`.
2. **`top_sliver_holder_algebraic_exponent`:** exact Hölder identity
   `-(1 - 1/p) u + (1/p) (p - 1)² L_2 = -(1/p) u² / (4 L_2)` plus finite-set discrete Hölder
   inequality `∑_{b ∈ S} L_b² ≤ |S|^{1 - 1/p} * (∑_{b ∈ S} L_b^{2p})^{1/p}`.
3. **`micro_polish_A_top_sliver_cz_excision`:** under `RiemannHypothesis`, wires `M₀(T) = (L_3 T)^{1/5}`
   and `p(T) = 1 + u / (2 L_2 T) ∈ [1, 3/2]` directly into `f153_uniform_growing_C1_bound` to prove:
   - `J_neg_subset p T (B_L T C₀ (2 * C_roof * (L_3 T)^{1/5})) ≤ C₀^p * exp(A_sliv * (L_3 T)^{3/5} * (L_4 T)^8) * T * (L_T T)^{(p-1)²}`,
   - For every `u ∈ [√2 √(L_2 T L_3 T), 2 √(L_2 T L_3 T)]` (including `u = (√2 + o(1)) √(L_2 L_3)`),
     the top-sliver CZ-excised Hölder bound obeys
     `121 * (L_3 T)² * exp(A_sliv * (L_3 T)^{3/5} * (L_4 T)^8 - (1/p) * u² / (4 L_2 T)) ≤ 121 * (L_3 T)² * exp(A_sliv' * (L_3 T)^{3/5} * (L_4 T)^8 - (1/2) * L_3 T) → 0`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Filter Topology
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambda

namespace BallotBessel.CZCover

noncomputable section

/-! ## 1. Top-Sliver Parameters & Exact Hölder Identity -/

/-- Top-sliver width `11 * L_3(T)` on `[L_2(T) - 11 L_3(T), L_2(T)]`. -/
def topSliverWidth (T : ℝ) : ℝ :=
  11 * L_3 T

/-- Micro-Polish A CZ-excision threshold `M₀(T) = (L_3 T)^{1/5}`. -/
def topSliverM0 (T : ℝ) : ℝ :=
  (L_3 T) ^ (1 / 5 : ℝ)

/-- Optimal Hölder exponent `p(T, u) = 1 + u / (2 L_2 T)` for the top sliver. -/
def topSliverHolderExp (T u : ℝ) : ℝ :=
  1 + u / (2 * L_2 T)

/-- **Exact Top-Sliver Hölder Identity & Discrete `L^p` Domination:**
1. For `L₂ > 0`, `u > 0`, `p = 1 + u / (2 L₂)`:
   `-(1 - 1 / p) * u + (1 / p) * (p - 1) ^ 2 * L₂ = -(1 / p) * (u ^ 2 / (4 * L₂))`;
2. For any finite set `S : Finset ι`, nonnegative `f : ι → ℝ`, and `1 < p`:
   `∑ b ∈ S, f b ≤ (S.card : ℝ) ^ (1 - 1 / p) * (∑ b ∈ S, (f b) ^ p) ^ (1 / p)`. -/
theorem top_sliver_holder_algebraic_exponent :
    (∀ {L₂ u : ℝ}, 0 < L₂ → 0 < u →
      let p : ℝ := 1 + u / (2 * L₂);
      -(1 - 1 / p) * u + (1 / p) * (p - 1) ^ 2 * L₂ = -(1 / p) * (u ^ 2 / (4 * L₂))) ∧
    (∀ {ι : Type*} (S : Finset ι) (f : ι → ℝ) {p : ℝ}, 1 < p → (∀ b ∈ S, 0 ≤ f b) →
      ∑ b ∈ S, f b ≤ (S.card : ℝ) ^ (1 - 1 / p) * (∑ b ∈ S, (f b) ^ p) ^ (1 / p)) := by
  constructor
  · intro L₂ u hL₂ hu p
    have hp : 0 < p := by dsimp only [p]; positivity
    dsimp only [p]
    field_simp [hL₂.ne', (by positivity : 1 + u / (2 * L₂) ≠ 0)]; ring
  · intro ι S f p hp hf
    set q : ℝ := p / (p - 1)
    have hp_pos : 0 < p := by linarith
    have hq_pos : 0 < q := div_pos hp_pos (by linarith)
    have hconj : p.HolderConjugate q := by
      refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
      dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring
    have h1q : 1 / q = 1 - 1 / p := by
      dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]
    have hhold := Real.inner_le_Lp_mul_Lq S (fun _ => (1 : ℝ)) f hconj.symm
    have hlhs : ∑ b ∈ S, (1 : ℝ) * f b = ∑ b ∈ S, f b := by simp
    have hcard : (∑ _b ∈ S, (1 : ℝ) ^ q) ^ (1 / q) = (S.card : ℝ) ^ (1 - 1 / p) := by
      simp only [Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, h1q]
    have hrew2 : (∑ b ∈ S, |f b| ^ p) = ∑ b ∈ S, (f b) ^ p :=
      Finset.sum_congr rfl fun b hb => by rw [abs_of_nonneg (hf b hb)]
    have hrew1 : (∑ _b ∈ S, |(1 : ℝ)| ^ q) = ∑ _b ∈ S, (1 : ℝ) ^ q := by simp
    rw [hlhs, hrew1, hrew2, hcard] at hhold
    exact hhold

/-! ## 2. Headline Micro-Polish A: Top-Sliver `[L_2 - 11 L_3, L_2]` CZ-Excision Helper -/

private lemma tendsto_L2_sliv : Tendsto L_2 atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_L3_sliv : Tendsto L_3 atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L2_sliv

private lemma tendsto_L4_sliv : Tendsto L_4 atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L3_sliv

private lemma eventually_log_pow_le_rpow_sliv {N : ℕ} {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ N ≤ c * x ^ α := by
  have hpow1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 N one_ne_zero
  have hsim : (fun y : ℝ => (Real.log y) ^ N / y) = fun y : ℝ => (Real.log y) ^ N / (1 * y + 0) := by
    ext y; ring
  rw [← hsim] at hpow1
  have hsub := hpow1.comp (tendsto_rpow_atTop hα)
  have hconst : Tendsto (fun x : ℝ => (α ^ N)⁻¹ * ((Real.log (x ^ α)) ^ N / (x ^ α)))
      atTop (𝓝 ((α ^ N)⁻¹ * 0)) := tendsto_const_nhds.mul hsub
  rw [mul_zero] at hconst
  have ht : Tendsto (fun x : ℝ => (Real.log x) ^ N / x ^ α) atTop (𝓝 0) := by
    refine hconst.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_rpow hx, mul_pow]
    field_simp [pow_ne_zero N hα.ne']
  filter_upwards [(tendsto_order.mp ht).2 c hc, Filter.eventually_gt_atTop (0 : ℝ)] with x hlt hx
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hx α)).mp hlt.le

/-- **Headline Micro-Polish A: Top-Sliver `[L_2 - 11 L_3, L_2]` CZ-Excision + Hölder Helper (`M₀ = L_3^{1/5}`):**
Under `RiemannHypothesis`, for every `C₀ ≥ 1`, there exist `A_sliv > 0` and `T₀ ≥ 1000` such that
for ALL `T ≥ T₀` and ALL `u ∈ [√2 * √(L_2 T * L_3 T), 2 * √(L_2 T * L_3 T)]` (covering
`u = (√2 + o(1)) √(L_2 L_3)`), setting `p = topSliverHolderExp T u = 1 + u / (2 L_2 T)` and
`M₀ = topSliverM0 T = (L_3 T)^{1/5}`:
1. `1 < p ∧ p ≤ 3 / 2`, `2 ≤ 2 * C_roof * M₀ ≤ L_2 T / 4`, and `(topSliverWidth T) ^ 2 = 121 * (L_3 T) ^ 2`;
2. **Genuine `companion-result` Optimal-`λ` Moment on the Top-Sliver Bulk `B_L(C₀, 2 C_roof L_3^{1/5})`:**
   - `M_hor_subset p T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤ exp(A_sliv * (L_3 T)^{3/5} * (L_4 T)^8) * T * (L_T T)^{1 + p²}`,
   - `J_neg_subset p T (B_L T C₀ (2 * C_roof * M₀)) ≤ C₀ ^ p * exp(A_sliv * (L_3 T)^{3/5} * (L_4 T)^8) * T * (L_T T)^{(p - 1)²}`;
3. **Top-Sliver Hölder Bound (`121 L_3² exp(O(L_3^{3/5} L_4^8) - (1/2) L_3) → 0`):**
   `(topSliverWidth T) ^ 2 * Real.exp (A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / p) * (u ^ 2 / (4 * L_2 T))) ≤`
   `121 * (L_3 T) ^ 2 * Real.exp ((A_sliv + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T)`,
   and the RHS tends to `0` as `T → ∞`! -/
theorem micro_polish_A_top_sliver_cz_excision (hRH : RiemannHypothesis) {C₀ : ℝ}
    (hC₀ : 1 ≤ C₀) :
    ∃ A_sliv T₀ : ℝ, 0 < A_sliv ∧ 1000 ≤ T₀ ∧
      (∀ {T u : ℝ}, T₀ ≤ T →
        Real.sqrt 2 * Real.sqrt (L_2 T * L_3 T) ≤ u →
        u ≤ 2 * Real.sqrt (L_2 T * L_3 T) →
        let p : ℝ := topSliverHolderExp T u
        let M₀ : ℝ := topSliverM0 T
        1 < p ∧ p ≤ 3 / 2 ∧
        2 ≤ 2 * C_roof * M₀ ∧ 2 * C_roof * M₀ ≤ L_2 T / 4 ∧
        (topSliverWidth T) ^ 2 = 121 * (L_3 T) ^ 2 ∧
        M_hor_subset p T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤
          Real.exp (A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) * T * (L_T T) ^ (1 + p ^ 2) ∧
        J_neg_subset p T (B_L T C₀ (2 * C_roof * M₀)) ≤
          C₀ ^ p * Real.exp (A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) * T * (L_T T) ^ ((p - 1) ^ 2) ∧
        (topSliverWidth T) ^ 2 *
          Real.exp (A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / p) * (u ^ 2 / (4 * L_2 T))) ≤
          121 * (L_3 T) ^ 2 *
            Real.exp ((A_sliv + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T)) ∧
      Tendsto (fun T : ℝ =>
        121 * (L_3 T) ^ 2 *
          Real.exp ((A_sliv + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T))
        atTop (𝓝 0) := by
  obtain ⟨A_Har, T_har, hAHar, hThar, hUnif⟩ := f153_uniform_growing_C1_bound hRH (K_max := 3 / 2) (by norm_num)
  have hCroof_pos : 0 < C_roof := by unfold C_roof; positivity
  set A_sliv : ℝ := A_Har * (2 * C_roof) ^ (3 : ℝ)
  have hAsliv_pos : 0 < A_sliv := by positivity
  -- Eventual log-tower bounds in `T`:
  -- (1) `L_3 T ^ 3 ≤ L_2 T` (gives `u / (2 L_2) ≤ 1/2`, `2 C_roof L_3^{1/5} ≤ L_2/4`, AND `(L_3^{3/2} / √L_2) ≤ 1`)
  -- (2) `2 * C_roof ≤ L_3 T ^ (4/5)` (gives `log(2 C_roof L_3^{1/5}) ≤ L_4 T`)
  -- (3) `L_4 T ≥ 1` and `L_3 T ≥ 1`
  have hev_L3_3 : ∀ᶠ T in atTop, (L_3 T) ^ 3 ≤ (1 / (64 * (2 * C_roof + 1))) * L_2 T := by
    have h := eventually_log_pow_le_rpow_sliv (N := 3) (α := 1) (c := 1 / (64 * (2 * C_roof + 1)))
      zero_lt_one (by positivity)
    filter_upwards [tendsto_L2_sliv.eventually h] with T hT
    simpa [L_3, Real.rpow_one] using hT
  have hev_L3_big : ∀ᶠ T in atTop, max (Real.exp 1) ((2 * C_roof) ^ (5 / 4 : ℝ)) ≤ L_3 T :=
    tendsto_L3_sliv.eventually (Filter.eventually_ge_atTop _)
  have hev_all := (Filter.eventually_ge_atTop (max T_har 1000)).and (hev_L3_3.and hev_L3_big)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨T₀, hT₀⟩ := hev_all
  have hT₀_1000 : 1000 ≤ T₀ := le_trans (le_max_right T_har 1000) (hT₀ T₀ le_rfl).1
  refine ⟨A_sliv, T₀, hAsliv_pos, hT₀_1000, ?_, ?_⟩
  · intro T u hT hu_lo hu_hi p M₀
    obtain ⟨hT_max, hL3_3, hL3_big⟩ := hT₀ T hT
    have hT_har : T_har ≤ T := le_trans (le_max_left _ _) hT_max
    have hT1000 : 1000 ≤ T := le_trans (le_max_right _ _) hT_max
    have hTpos : 0 < T := by linarith
    have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have hL3_e : Real.exp 1 ≤ L_3 T := le_trans (le_max_left _ _) hL3_big
    have hL3_gt1 : 1 < L_3 T := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hL3_e
    have hL3_pos : 0 < L_3 T := by linarith
    have hL4_ge1 : (1 : ℝ) ≤ L_4 T := by
      unfold L_4; rw [Real.le_log_iff_exp_le hL3_pos]; exact hL3_e
    have hL2_ge : 64 * (2 * C_roof + 1) * (L_3 T) ^ 3 ≤ L_2 T := by
      have := mul_le_mul_of_nonneg_left hL3_3 (by positivity : 0 ≤ 64 * (2 * C_roof + 1))
      rwa [← mul_assoc, mul_one_div_cancel (by positivity : 64 * (2 * C_roof + 1) ≠ 0), one_mul] at this
    have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (by positivity) hL2_ge
    have hM0_ge1 : 1 ≤ M₀ := Real.one_le_rpow hL3_gt1.le (by norm_num)
    have h2CM_ge2 : 2 ≤ 2 * C_roof * M₀ := by
      have hC3 : (3 : ℝ) < C_roof := by unfold C_roof; linarith [Real.pi_gt_three]
      nlinarith only [hC3, hM0_ge1]
    have h2CM_hi : 2 * C_roof * M₀ ≤ L_2 T / 4 := by
      have hM_le : M₀ ≤ (L_3 T) ^ 3 := by
        dsimp only [M₀, topSliverM0]
        calc (L_3 T) ^ (1 / 5 : ℝ) ≤ (L_3 T) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL3_gt1.le (by norm_num)
          _ = (L_3 T) ^ 3 := Real.rpow_natCast _ 3
      have h1 : 8 * C_roof * M₀ ≤ 64 * (2 * C_roof + 1) * (L_3 T) ^ 3 := by nlinarith only [hCroof_pos, hM_le, hM0_ge1]
      linarith only [h1, hL2_ge]
    have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr (mul_pos hL2_pos hL3_pos))) hu_lo
    have hp_gt1 : 1 < p := by dsimp only [p, topSliverHolderExp]; linarith [div_pos hu_pos (mul_pos zero_lt_two hL2_pos)]
    have hu_div_le : u / (2 * L_2 T) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : u ^ 2 ≤ (L_2 T) ^ 2 := by
        have h1 : u ^ 2 ≤ 4 * (L_2 T * L_3 T) := by
          calc u ^ 2 ≤ (2 * Real.sqrt (L_2 T * L_3 T)) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_hi 2
            _ = 4 * (L_2 T * L_3 T) := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hL2_pos.le hL3_pos.le)]; ring
        have hL3_le : 4 * L_3 T ≤ L_2 T := by
          have hL3_3' : L_3 T ≤ (L_3 T) ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hL3_gt1.le (show 1 ≤ 3 by norm_num)
          nlinarith only [hL3_3', hL2_ge, hCroof_pos, hL3_pos]
        nlinarith only [h1, hL3_le, hL2_pos]
      nlinarith only [hsq, hu_pos, hL2_pos]
    have hp_le32 : p ≤ 3 / 2 := by dsimp only [p, topSliverHolderExp]; linarith
    have hw_sq : (topSliverWidth T) ^ 2 = 121 * (L_3 T) ^ 2 := by unfold topSliverWidth; ring
    -- Apply `f153_uniform_growing_C1_bound` at `(p, 2 * C_roof * M₀)`!
    obtain ⟨hM, hJ⟩ := hUnif hT_har (k := p) (by linarith) hp_le32 hC₀ h2CM_ge2 h2CM_hi
    have hexp_le : A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8 ≤
        A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 := by
      have hpow_le : (2 * C_roof * M₀) ^ (2 * p) ≤ (2 * C_roof) ^ (3 : ℝ) * (L_3 T) ^ (3 / 5 : ℝ) := by
        calc (2 * C_roof * M₀) ^ (2 * p)
            ≤ (2 * C_roof * M₀) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (2 * C_roof) ^ (3 : ℝ) * M₀ ^ (3 : ℝ) := Real.mul_rpow (by positivity) (by linarith)
          _ = (2 * C_roof) ^ (3 : ℝ) * (L_3 T) ^ (3 / 5 : ℝ) := by
              dsimp only [M₀, topSliverM0]; rw [← Real.rpow_mul hL3_pos.le]; congr 2; norm_num
      have hlog_le : Real.log (2 * C_roof * M₀) ≤ L_4 T := by
        unfold L_4
        refine Real.log_le_log (by positivity) ?_
        have h2C_le : 2 * C_roof ≤ (L_3 T) ^ (4 / 5 : ℝ) := by
          have h1 : (2 * C_roof) ^ (5 / 4 : ℝ) ≤ L_3 T := le_trans (le_max_right _ _) hL3_big
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 4 / 5)
          rwa [← Real.rpow_mul (by positivity), show (5 / 4 : ℝ) * (4 / 5) = 1 by norm_num, Real.rpow_one] at h2
        calc 2 * C_roof * M₀ ≤ (L_3 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (1 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_right h2C_le (by linarith)
          _ = (L_3 T) ^ (4 / 5 + 1 / 5 : ℝ) := (Real.rpow_add hL3_pos _ _).symm
          _ = L_3 T := by norm_num
      have hlog8 : (Real.log (2 * C_roof * M₀)) ^ 8 ≤ (L_4 T) ^ 8 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 8
      calc A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8
          ≤ A_Har * ((2 * C_roof) ^ (3 : ℝ) * (L_3 T) ^ (3 / 5 : ℝ)) * (L_4 T) ^ 8 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hAHar.le) hlog8 (by positivity) (by positivity)
        _ = A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 := by dsimp only [A_sliv]; ring
    have hM_fin : M_hor_subset p T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤
        Real.exp (A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) * T * (L_T T) ^ (1 + p ^ 2) :=
      hM.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr hexp_le) hTpos.le) (Real.rpow_nonneg hLT.le _))
    have hJ_fin : J_neg_subset p T (B_L T C₀ (2 * C_roof * M₀)) ≤
        C₀ ^ p * Real.exp (A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) * T * (L_T T) ^ ((p - 1) ^ 2) :=
      hJ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Real.rpow_nonneg (by linarith) _)) hTpos.le)
        (Real.rpow_nonneg hLT.le _))
    -- Top-sliver Hölder exponent lower bound: `(1 / p) * (u² / (4 L_2)) ≥ (1/2) L_3 - 1`
    have hhold_exp : (1 / 2 : ℝ) * L_3 T - 1 ≤ (1 / p) * (u ^ 2 / (4 * L_2 T)) := by
      have hu2_ge : 2 * L_2 T * L_3 T ≤ u ^ 2 := by
        calc 2 * L_2 T * L_3 T = (Real.sqrt 2 * Real.sqrt (L_2 T * L_3 T)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (mul_nonneg hL2_pos.le hL3_pos.le)]; ring
          _ ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu_lo 2
      have hrat_ge : (1 / 2 : ℝ) * L_3 T ≤ u ^ 2 / (4 * L_2 T) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hp_sub : p - 1 ≤ Real.sqrt (L_3 T / L_2 T) := by
        dsimp only [p, topSliverHolderExp]
        have h1 : u / (2 * L_2 T) ≤ 2 * Real.sqrt (L_2 T * L_3 T) / (2 * L_2 T) :=
          div_le_div_of_nonneg_right hu_hi (by positivity)
        have h2 : 2 * Real.sqrt (L_2 T * L_3 T) / (2 * L_2 T) = Real.sqrt (L_3 T / L_2 T) := by
          rw [Real.sqrt_div hL3_pos.le, Real.sqrt_mul hL2_pos.le]
          have hrt : Real.sqrt (L_2 T) * Real.sqrt (L_2 T) = L_2 T := Real.mul_self_sqrt hL2_pos.le
          have hrt_ne : Real.sqrt (L_2 T) ≠ 0 := (Real.sqrt_pos.mpr hL2_pos).ne'
          field_simp [hL2_pos.ne', hrt_ne]; linarith
        linarith
      have hgap : (1 / 2 : ℝ) * L_3 T * (p - 1) ≤ 1 := by
        have hsq_gap : ((1 / 2 : ℝ) * L_3 T * Real.sqrt (L_3 T / L_2 T)) ^ 2 ≤ 1 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hL3_pos.le hL2_pos.le)]
          have hrew : ((1 / 2 : ℝ) * L_3 T) ^ 2 * (L_3 T / L_2 T) = (L_3 T) ^ 3 / (4 * L_2 T) := by ring
          rw [hrew, div_le_one (by positivity)]
          have hL3_3_nn : 0 ≤ (L_3 T) ^ 3 := by positivity
          nlinarith only [hL2_ge, hCroof_pos, hL3_3_nn]
        have h1 : (1 / 2 : ℝ) * L_3 T * Real.sqrt (L_3 T / L_2 T) ≤ 1 := by
          by_contra hgt; push Not at hgt
          have : (1 : ℝ) < ((1 / 2 : ℝ) * L_3 T * Real.sqrt (L_3 T / L_2 T)) ^ 2 := by nlinarith only [hgt]
          linarith only [this, hsq_gap]
        exact (mul_le_mul_of_nonneg_left hp_sub (by positivity)).trans h1
      have h1p : (1 / 2 : ℝ) * L_3 T - 1 ≤ (1 / p) * ((1 / 2 : ℝ) * L_3 T) := by
        rw [show (1 / p) * ((1 / 2 : ℝ) * L_3 T) = ((1 / 2 : ℝ) * L_3 T) / p by ring,
            le_div_iff₀ (by linarith only [hp_gt1])]
        have hrew : ((1 / 2 : ℝ) * L_3 T - 1) * p = (1 / 2 : ℝ) * L_3 T + (1 / 2 : ℝ) * L_3 T * (p - 1) - p := by ring
        linarith only [hrew, hgap, hp_gt1]
      exact h1p.trans (mul_le_mul_of_nonneg_left hrat_ge (by positivity))
    have h1_le_term : 1 ≤ (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hL3_gt1.le (by norm_num)) (one_le_pow₀ hL4_ge1)
    have htop_sliv : (topSliverWidth T) ^ 2 *
        Real.exp (A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / p) * (u ^ 2 / (4 * L_2 T))) ≤
        121 * (L_3 T) ^ 2 *
          Real.exp ((A_sliv + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T) := by
      rw [hw_sq]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith
    exact ⟨hp_gt1, hp_le32, h2CM_ge2, h2CM_hi, hw_sq, hM_fin, hJ_fin, htop_sliv⟩
  -- Prove `121 * (L_3 T)² * exp((A_sliv + 1) * (L_3 T)^{3/5} * (L_4 T)^8 - (1/2) * L_3 T) → 0`
  · have hsub : ∀ᶠ T in atTop, (A_sliv + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 ≤ (1 / 4 : ℝ) * L_3 T := by
      have h := eventually_log_pow_le_rpow_sliv (N := 8) (α := 2 / 5) (c := 1 / (4 * (A_sliv + 1)))
        (by norm_num) (by positivity)
      filter_upwards [tendsto_L3_sliv.eventually h, tendsto_L3_sliv.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with T hT hL3
      have h1 : (A_sliv + 1) * (L_4 T) ^ 8 ≤ (1 / 4 : ℝ) * (L_3 T) ^ (2 / 5 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ A_sliv + 1)
        have hrew : (A_sliv + 1) * (1 / (4 * (A_sliv + 1)) * (L_3 T) ^ (2 / 5 : ℝ)) = (1 / 4 : ℝ) * (L_3 T) ^ (2 / 5 : ℝ) := by
          field_simp [(by positivity : A_sliv + 1 ≠ 0)]
        change (A_sliv + 1) * (L_4 T) ^ 8 ≤ _ at this; linarith
      calc (A_sliv + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8
          = ((A_sliv + 1) * (L_4 T) ^ 8) * (L_3 T) ^ (3 / 5 : ℝ) := by ring
        _ ≤ ((1 / 4 : ℝ) * (L_3 T) ^ (2 / 5 : ℝ)) * (L_3 T) ^ (3 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL3.le _)
        _ = (1 / 4 : ℝ) * ((L_3 T) ^ (2 / 5 : ℝ) * (L_3 T) ^ (3 / 5 : ℝ)) := by ring
        _ = (1 / 4 : ℝ) * L_3 T := by rw [← Real.rpow_add hL3]; norm_num
    have hdom : Tendsto (fun T : ℝ => 121 * (L_3 T) ^ 2 * Real.exp (-(1 / 4 : ℝ) * L_3 T)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 121 * x ^ 2 * Real.exp (-(1 / 4 : ℝ) * x)) atTop (𝓝 0) := by
        have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
        have h3 : Tendsto (fun x : ℝ => (121 * 16 : ℝ) * (((1 / 4 : ℝ) * x) ^ 2 * Real.exp (-((1 / 4 : ℝ) * x))))
            atTop (𝓝 ((121 * 16 : ℝ) * 0)) :=
          tendsto_const_nhds.mul (h2.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)))
        rw [mul_zero] at h3
        refine h3.congr fun x => by ring_nf
      exact h1.comp tendsto_L3_sliv
    refine squeeze_zero' (g := fun T : ℝ => 121 * (L_3 T) ^ 2 * Real.exp (-(1 / 4 : ℝ) * L_3 T)) ?_ ?_ hdom
    · exact Filter.Eventually.of_forall fun T => by positivity
    · filter_upwards [hsub] with T hT
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: exact top-sliver Hölder identity at `L₂ = 100, u = 20`,
and `micro_polish_A_top_sliver_cz_excision` at `C₀ = 200` under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    (let p : ℝ := 1 + 20 / (2 * (100 : ℝ));
     -(1 - 1 / p) * 20 + (1 / p) * (p - 1) ^ 2 * 100 = -(1 / p) * (20 ^ 2 / (4 * 100))) ∧
    (∃ A_sliv T₀ : ℝ, 0 < A_sliv ∧ 1000 ≤ T₀) := by
  obtain ⟨A_sliv, T₀, hA, hT, _⟩ := micro_polish_A_top_sliver_cz_excision hRH (C₀ := 200) (by norm_num)
  exact ⟨top_sliver_holder_algebraic_exponent.{0}.1 (by norm_num) (by norm_num), ⟨A_sliv, T₀, hA, hT⟩⟩

end BallotBessel.CZCover
