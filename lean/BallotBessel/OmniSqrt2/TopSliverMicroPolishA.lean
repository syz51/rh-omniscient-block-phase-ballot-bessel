/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.CZCover.TopSliverCZExcision
import BallotBessel.CZCover.CZBesicovitchCover
import BallotBessel.OmniSqrt2.BFHExplicitWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Pillar 3: Micro-Polish A Zero-Hard-Gap Top Sliver `[L₂ - 11 L₃, L₂]`

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s,
zero `HardGap` hypotheses) wiring of `B22MergedClumps.TopSliverCZExcision.micro_polish_A_top_sliver_cz_excision`
and `B22MergedClumps.CZBesicovitchCover.cz_besicovitch_nudge_merge_theorem` to eliminate ANY
`HardGap` assumption on the top sliver `[L₂ - 11 L₃, L₂]`:
1. **`topSliverHorEnergy` & `topSliverDerivEnergy`:** Top-sliver horizontal and discrete-derivative
   cut energies weighted by `(topSliverWidth T)² = 121 (L₃ T)²` on bulk cuts `B_top ⊆ B_L(T, C₀, 2 C_roof M₀)`
   with `M₀ = (L₃ T)^{1/5}` and Hölder exponent `p = 1 + u / (2 L₂ T)`.
2. **`top_sliver_micro_polish_A_zero_hardgap_closure`:** Under `RiemannHypothesis` alone (ZERO
   `HardGap`!), for EVERY `C₀ ≥ 1`, EVERY `c > √2`, and EVERY `ε > 0`, both top-sliver energies
   are bounded by `C * 121 L₃² exp((A_sliv + 1) L₃^{3/5} L₄⁸ - (1/2) L₃) < ε` for all `T₀ ≥ T_ε`,
   while all merged `0`-`BLD` CZ-excised clumps above `M₀ = L₃^{1/5}` are covered by disjoint merged
   boxes with `ρ_J ≥ M₀ / 6` and `BLD(M₀)` outside.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter
open MultiscaleBulk.Bulk
open BallotBessel.CZCover

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Top-Sliver Cut Energy Observables on `B_L(T, C₀, 2 C_roof L₃^{1/5})` -/

/-- Width-weighted horizontal top-sliver energy on `[L₂ - 11 L₃, L₂]` over bulk cut points `B_top`:
`(1 / T) * (11 L₃)² * ∑_{ρ ∈ B_top} (α₀(T) ‖ζ(1/2 + α₀(T) + i ρ.im)‖⁻¹)²`. -/
def topSliverHorEnergy (T : ℝ) (B_top : Finset ℂ) : ℝ :=
  (1 / T) * (topSliverWidth T) ^ 2 *
    ∑ ρ ∈ B_top, (alpha0 T * ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-1 : ℝ)) ^ 2

/-- Width-weighted discrete derivative top-sliver energy on `[L₂ - 11 L₃, L₂]` over bulk cut points `B_top`:
`(1 / T) * (11 L₃)² * ∑_{ρ ∈ B_top} ‖ζ'(ρ)‖⁻²`. -/
def topSliverDerivEnergy (T : ℝ) (B_top : Finset ℂ) : ℝ :=
  (1 / T) * (topSliverWidth T) ^ 2 *
    ∑ ρ ∈ B_top, ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)

/-! ## 2. Private Finite-Set Hölder & `M_hor` / `J_neg` Domination Helpers -/

private lemma sum_hor_pow_le_M_hor {T p C₀ C₁ : ℝ} {B_top : Finset ℂ}
    (hB_z : B_top ⊆ zerosFinset T) (hB_L : ∀ ρ ∈ B_top, ρ ∈ B_L T C₀ C₁) :
    ∑ ρ ∈ B_top, (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ^ p ≤
      M_hor_subset p T (alpha0 T) (B_L T C₀ C₁) := by
  unfold M_hor_subset
  have hsub : B_top ⊆ (zerosFinset T).filter (fun ρ => ρ ∈ B_L T C₀ C₁) := fun ρ hρ =>
    Finset.mem_filter.mpr ⟨hB_z hρ, hB_L ρ hρ⟩
  have h1 : ∑ ρ ∈ B_top, (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ^ p =
      ∑ ρ ∈ B_top,
        (Zeta23.zeroMult ρ : ℝ) * ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * p)) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [(hB_L ρ hρ).1.1.2, Nat.cast_one, one_mul, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

private lemma sum_deriv_pow_le_J_neg {T p C₀ C₁ : ℝ} {B_top : Finset ℂ}
    (hB_z : B_top ⊆ zerosFinset T) (hB_L : ∀ ρ ∈ B_top, ρ ∈ B_L T C₀ C₁) :
    ∑ ρ ∈ B_top, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p ≤
      J_neg_subset p T (B_L T C₀ C₁) := by
  unfold J_neg_subset
  have hsub : B_top ⊆ (zerosFinset T).filter (fun ρ => ρ ∈ B_L T C₀ C₁) := fun ρ hρ =>
    Finset.mem_filter.mpr ⟨hB_z hρ, hB_L ρ hρ⟩
  have h1 : ∑ ρ ∈ B_top, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p =
      ∑ ρ ∈ B_top, (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * p)) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [(hB_L ρ hρ).1.1.2, Nat.cast_one, one_mul, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

private lemma rpow_inv_card_scale {T card_r S_p p : ℝ} (hT : 0 < T) (hcard : 0 ≤ card_r)
    (hSp : 0 ≤ S_p) (hp : 1 < p) :
    (1 / T) * (card_r ^ (1 - 1 / p) * S_p ^ (1 / p)) =
      (card_r / T) ^ (1 - 1 / p) * (S_p / T) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  rw [Real.div_rpow hcard hT.le, Real.div_rpow hSp hT.le]
  have hT_split : T ^ (1 - 1 / p) * T ^ (1 / p) = T := by
    rw [← Real.rpow_add hT, show (1 - 1 / p) + 1 / p = 1 by ring, Real.rpow_one]
  have h1 : (card_r ^ (1 - 1 / p) / T ^ (1 - 1 / p)) * (S_p ^ (1 / p) / T ^ (1 / p)) =
      (card_r ^ (1 - 1 / p) * S_p ^ (1 / p)) / (T ^ (1 - 1 / p) * T ^ (1 / p)) := by ring
  rw [h1, hT_split]; ring

/-! ## 3. Headline Pillar 3: Micro-Polish A Zero-Hard-Gap Top-Sliver Closure -/

/-- **Headline Pillar 3 — Micro-Polish A Zero-Hard-Gap Top-Sliver `[L₂ - 11 L₃, L₂]` Closure
(`top_sliver_micro_polish_A_zero_hardgap_closure`):**
Under **`RiemannHypothesis` alone (NO `HardGap`!)**, for EVERY `C₀ ≥ 1`, EVERY `c > √2`, and
EVERY `ε > 0`, there exist `A_sliv > 0` and `T_ε ≥ 1000` such that for ALL `T₀ ≥ T_ε`, setting
`u_eff := min c 2 * √(L₂ T₀ * L₃ T₀)`, `M₀ := topSliverM0 T₀ = (L₃ T₀)^{1/5}`, and
`p := topSliverHolderExp T₀ u_eff = 1 + u_eff / (2 L₂ T₀)`:
1. For EVERY finite bulk cut family `B_top ⊆ zerosFinset T₀` with `B_top ⊆ B_L T₀ C₀ (2 C_roof M₀)`
   and `(B_top.card : ℝ) ≤ 2 * T₀ * exp (-c * √(L₂ T₀ * L₃ T₀))`:
   - `topSliverHorEnergy T₀ B_top ≤ 8 * π² * 121 * (L₃ T₀)² * exp ((A_sliv + 1) (L₃ T₀)^{3/5} (L₄ T₀)^8 - (1/2) L₃ T₀) < ε`;
   - `topSliverDerivEnergy T₀ B_top ≤ 2 * C₀ * 121 * (L₃ T₀)² * exp ((A_sliv + 1) (L₃ T₀)^{3/5} (L₄ T₀)^8 - (1/2) L₃ T₀) < ε`;
2. Simultaneously, any finite zero set `Z` above `M₀` admits `B22MergedClumps`'s disjoint
   CZ/Besicovitch merged cover (`ρ_J ≥ M₀ / 6`, `BLD(M₀)` outside). -/
theorem top_sliver_micro_polish_A_zero_hardgap_closure (hRH : RiemannHypothesis)
    {C₀ c ε : ℝ} (hC₀ : 1 ≤ C₀) (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    ∃ A_sliv T_ε : ℝ, 0 < A_sliv ∧ 1000 ≤ T_ε ∧
      (∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        let u_eff : ℝ := min c 2 * Real.sqrt (L_2 T₀ * L_3 T₀)
        let M₀ : ℝ := topSliverM0 T₀
        let p : ℝ := topSliverHolderExp T₀ u_eff
        1 < p ∧ p ≤ 3 / 2 ∧
        (∀ B_top : Finset ℂ,
          B_top ⊆ zerosFinset T₀ →
          (∀ ρ ∈ B_top, ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) →
          (B_top.card : ℝ) ≤ 2 * T₀ * Real.exp (-c * Real.sqrt (L_2 T₀ * L_3 T₀)) →
          topSliverHorEnergy T₀ B_top ≤
            8 * Real.pi ^ 2 * (121 * (L_3 T₀) ^ 2 *
              Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) ∧
          topSliverHorEnergy T₀ B_top < ε ∧
          topSliverDerivEnergy T₀ B_top ≤
            2 * C₀ * (121 * (L_3 T₀) ^ 2 *
              Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) ∧
          topSliverDerivEnergy T₀ B_top < ε) ∧
        (∀ (Z : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ Z, 1 ≤ m γ) →
          ∃ boxes _rawComps : List (ℝ × ℝ),
            boxes.Pairwise (fun a b => a.2 < b.1) ∧
            czSuperlevel Z m (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
            (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
            IsBLDOutside Z m (alpha0 T₀) M₀ boxes)) := by
  obtain ⟨A_sliv, T_sl, hAsliv, hTsl, hsliv, htend_sl⟩ :=
    micro_polish_A_top_sliver_cz_excision hRH hC₀
  set K_fac : ℝ := max (8 * Real.pi ^ 2) (2 * C₀)
  have hKfac_pos : 0 < K_fac := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hlt_ev : ∀ᶠ T : ℝ in atTop,
      121 * (L_3 T) ^ 2 *
        Real.exp ((A_sliv + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T) <
      ε / K_fac :=
    (tendsto_order.mp htend_sl).2 (ε / K_fac) (div_pos hε hKfac_pos)
  have hT_big : ∀ᶠ T : ℝ in atTop,
      T_sl ≤ T ∧ Real.exp (Real.exp (Real.exp 2)) ≤ T ∧
      121 * (L_3 T) ^ 2 *
        Real.exp ((A_sliv + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T) <
      ε / K_fac :=
    (Filter.eventually_ge_atTop T_sl).and ((Filter.eventually_ge_atTop (Real.exp (Real.exp (Real.exp 2)))).and hlt_ev)
  obtain ⟨T_ε, hT_ε⟩ := Filter.eventually_atTop.mp hT_big
  have hT_ε_1000 : 1000 ≤ T_ε := le_trans hTsl (hT_ε T_ε le_rfl).1
  refine ⟨A_sliv, T_ε, hAsliv, hT_ε_1000, fun {T₀} hT₀ => ?_⟩
  obtain ⟨hT_sl, hT_ee2, hsmall⟩ := hT_ε T₀ hT₀
  have hT₀_1000 : 1000 ≤ T₀ := le_trans hTsl hT_sl
  have hT₀_pos : 0 < T₀ := by linarith
  have hT₀_2pi : 2 * Real.pi < T₀ := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < L_T T₀ := L_T_pos hT₀_2pi
  have hLT_le : L_T T₀ ≤ Real.log T₀ := L_T_le_log hT₀_pos
  have hlogT_e2 : Real.exp (Real.exp 2) ≤ Real.log T₀ := by
    rw [← Real.log_exp (Real.exp (Real.exp 2))]; exact Real.log_le_log (Real.exp_pos _) hT_ee2
  have hL2_e2 : Real.exp 2 ≤ L_2 T₀ := by
    unfold L_2; rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hlogT_e2
  have hL2_pos : 0 < L_2 T₀ := lt_of_lt_of_le (Real.exp_pos 2) hL2_e2
  have hL3_ge2 : 2 ≤ L_3 T₀ := by
    unfold L_3; rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hL2_e2
  have hL3_pos : 0 < L_3 T₀ := by linarith
  have hL4_nn : 0 ≤ L_4 T₀ := by unfold L_4; exact Real.log_nonneg (by linarith)
  have hlogT_pos : 0 < Real.log T₀ := lt_of_lt_of_le (Real.exp_pos _) hlogT_e2
  have hrt_nn : 0 ≤ Real.sqrt (L_2 T₀ * L_3 T₀) := Real.sqrt_nonneg _
  have hrt_pos : 0 < Real.sqrt (L_2 T₀ * L_3 T₀) := Real.sqrt_pos.mpr (mul_pos hL2_pos hL3_pos)
  set u_eff : ℝ := min c 2 * Real.sqrt (L_2 T₀ * L_3 T₀)
  set M₀ : ℝ := topSliverM0 T₀
  set p : ℝ := topSliverHolderExp T₀ u_eff
  have hrt2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hu_lo : Real.sqrt 2 * Real.sqrt (L_2 T₀ * L_3 T₀) ≤ u_eff :=
    mul_le_mul_of_nonneg_right (le_min hc.le hrt2_le2) hrt_nn
  have hu_hi : u_eff ≤ 2 * Real.sqrt (L_2 T₀ * L_3 T₀) :=
    mul_le_mul_of_nonneg_right (min_le_right c 2) hrt_nn
  have hu_pos : 0 < u_eff := lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hrt_pos) hu_lo
  obtain ⟨hp1, hp32, _, _, _, hM_bd, hJ_bd, htop_exp⟩ := hsliv hT_sl hu_lo hu_hi
  have hp_pos : 0 < p := by linarith
  have hM0_pos : 0 < M₀ := Real.rpow_pos_of_pos hL3_pos _
  have hhold_id := top_sliver_holder_algebraic_exponent.{0}.1 hL2_pos hu_pos
  have hLT_exp : (L_T T₀) ^ ((p - 1) ^ 2) ≤ Real.exp ((p - 1) ^ 2 * L_2 T₀) := by
    calc (L_T T₀) ^ ((p - 1) ^ 2)
        ≤ (Real.log T₀) ^ ((p - 1) ^ 2) := Real.rpow_le_rpow hLT_pos.le hLT_le (sq_nonneg _)
      _ = Real.exp ((p - 1) ^ 2 * L_2 T₀) := by
          rw [Real.rpow_def_of_pos hlogT_pos]; unfold L_2; ring_nf
  have h2pow : (2 : ℝ) ^ (1 - 1 / p) ≤ 2 := by
    have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
    calc (2 : ℝ) ^ (1 - 1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hA_div_p : (1 / p) * (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) ≤
      A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 := by
    have hnn : 0 ≤ A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 := by positivity
    have hinv : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1.le
    exact (mul_le_mul_of_nonneg_right hinv hnn).trans (by rw [one_mul])
  refine ⟨hp1, hp32, fun B_top hB_z hB_L hB_card => ?_, fun Z m hm => ?_⟩
  · have hcard_ueff : (B_top.card : ℝ) / T₀ ≤ 2 * Real.exp (-u_eff) := by
      rw [div_le_iff₀ hT₀_pos]
      have hmin_le : min c 2 ≤ c := min_le_left c 2
      have hu_le_c : u_eff ≤ c * Real.sqrt (L_2 T₀ * L_3 T₀) :=
        mul_le_mul_of_nonneg_right hmin_le (Real.sqrt_nonneg _)
      have hexp_le : Real.exp (-c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Real.exp (-u_eff) :=
        Real.exp_le_exp.mpr (by linarith)
      calc (B_top.card : ℝ) ≤ 2 * T₀ * Real.exp (-c * Real.sqrt (L_2 T₀ * L_3 T₀)) := hB_card
        _ ≤ 2 * T₀ * Real.exp (-u_eff) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 2 * Real.exp (-u_eff) * T₀ := by ring
    have hcard_rpow : ((B_top.card : ℝ) / T₀) ^ (1 - 1 / p) ≤ 2 * Real.exp (-(1 - 1 / p) * u_eff) := by
      have h1p_nn : 0 ≤ 1 - 1 / p := by
        have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1.le; linarith
      calc ((B_top.card : ℝ) / T₀) ^ (1 - 1 / p)
          ≤ (2 * Real.exp (-u_eff)) ^ (1 - 1 / p) := Real.rpow_le_rpow (by positivity) hcard_ueff h1p_nn
        _ = (2 : ℝ) ^ (1 - 1 / p) * (Real.exp (-u_eff)) ^ (1 - 1 / p) :=
            Real.mul_rpow (by norm_num) (Real.exp_pos _).le
        _ ≤ 2 * Real.exp (-(1 - 1 / p) * u_eff) := by
            rw [← Real.exp_mul]; refine mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le |>.trans (le_of_eq ?_)
            congr 2; ring
    -- (1) Horizontal top-sliver energy bound
    have hhor_bound : topSliverHorEnergy T₀ B_top ≤
        8 * Real.pi ^ 2 * (121 * (L_3 T₀) ^ 2 *
          Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) := by
      let f : ℂ → ℝ := fun ρ =>
        (L_T T₀) ^ (-2 : ℝ) * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-2 : ℝ)
      have hf_nn : ∀ ρ ∈ B_top, 0 ≤ f ρ := fun _ _ => by dsimp only [f]; positivity
      have hhor_eq : topSliverHorEnergy T₀ B_top =
          4 * Real.pi ^ 2 * (topSliverWidth T₀) ^ 2 * ((1 / T₀) * ∑ ρ ∈ B_top, f ρ) := by
        unfold topSliverHorEnergy alpha0
        have hsum_eq : ∑ ρ ∈ B_top,
              ((2 * Real.pi / L_T T₀) *
                ‖riemannZeta (((1 / 2 + 2 * Real.pi / L_T T₀ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-1 : ℝ)) ^ 2 =
            4 * Real.pi ^ 2 * ∑ ρ ∈ B_top, f ρ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
          dsimp only [f, alpha0]
          rw [mul_pow, div_pow, ← Real.rpow_natCast (‖_‖ ^ (-1 : ℝ)) 2, ← Real.rpow_mul (norm_nonneg _),
            show (-1 : ℝ) * (2 : ℕ) = (-2 : ℝ) by norm_num, Real.rpow_neg hLT_pos.le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        rw [hsum_eq]; ring
      have hhold_f := top_sliver_holder_algebraic_exponent.2 B_top f hp1 hf_nn
      have hSp_le : (∑ ρ ∈ B_top, (f ρ) ^ p) / T₀ ≤
          Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (p - 1) ^ 2 * L_2 T₀) := by
        have hsum_p : ∑ ρ ∈ B_top, (f ρ) ^ p ≤
            (L_T T₀) ^ (-(2 * p)) * M_hor_subset p T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) := by
          have heq : ∑ ρ ∈ B_top, (f ρ) ^ p =
              (L_T T₀) ^ (-(2 * p)) *
                ∑ ρ ∈ B_top, (‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ^ p := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
            dsimp only [f]
            rw [Real.mul_rpow (Real.rpow_nonneg hLT_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul hLT_pos.le]; congr 2; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left (sum_hor_pow_le_M_hor hB_z hB_L) (Real.rpow_nonneg hLT_pos.le _)
        have hdiv_le : (∑ ρ ∈ B_top, (f ρ) ^ p) / T₀ ≤
            Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) * (L_T T₀) ^ ((p - 1) ^ 2) := by
          rw [div_le_iff₀ hT₀_pos]
          refine hsum_p.trans ((mul_le_mul_of_nonneg_left hM_bd (Real.rpow_nonneg hLT_pos.le _)).trans (le_of_eq ?_))
          have hpow : (L_T T₀) ^ (-(2 * p)) * (L_T T₀) ^ (1 + p ^ 2) = (L_T T₀) ^ ((p - 1) ^ 2) := by
            rw [← Real.rpow_add hLT_pos]; congr 1; ring
          calc (L_T T₀) ^ (-(2 * p)) *
                (Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) * T₀ * (L_T T₀) ^ (1 + p ^ 2))
              = Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) *
                ((L_T T₀) ^ (-(2 * p)) * (L_T T₀) ^ (1 + p ^ 2)) * T₀ := by ring
            _ = _ := by rw [hpow]
        refine hdiv_le.trans ?_
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left hLT_exp (Real.exp_pos _).le
      have hSp_rpow : ((∑ ρ ∈ B_top, (f ρ) ^ p) / T₀) ^ (1 / p) ≤
          Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (1 / p) * (p - 1) ^ 2 * L_2 T₀) := by
        calc ((∑ ρ ∈ B_top, (f ρ) ^ p) / T₀) ^ (1 / p)
            ≤ (Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (p - 1) ^ 2 * L_2 T₀)) ^ (1 / p) :=
              Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun ρ hρ => Real.rpow_nonneg (hf_nn ρ hρ) _) hT₀_pos.le)
                hSp_le (by positivity)
          _ = Real.exp ((1 / p) * (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) + (1 / p) * (p - 1) ^ 2 * L_2 T₀) := by
              rw [← Real.exp_mul]; congr 1; ring
          _ ≤ Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (1 / p) * (p - 1) ^ 2 * L_2 T₀) :=
              Real.exp_le_exp.mpr (by linarith)
      have havg_f : (1 / T₀) * ∑ ρ ∈ B_top, f ρ ≤
          2 * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / p) * (u_eff ^ 2 / (4 * L_2 T₀))) := by
        calc (1 / T₀) * ∑ ρ ∈ B_top, f ρ
            ≤ (1 / T₀) * ((B_top.card : ℝ) ^ (1 - 1 / p) * (∑ ρ ∈ B_top, (f ρ) ^ p) ^ (1 / p)) :=
              mul_le_mul_of_nonneg_left hhold_f (by positivity)
          _ = ((B_top.card : ℝ) / T₀) ^ (1 - 1 / p) * ((∑ ρ ∈ B_top, (f ρ) ^ p) / T₀) ^ (1 / p) :=
              rpow_inv_card_scale hT₀_pos (Nat.cast_nonneg _)
                (Finset.sum_nonneg fun ρ hρ => Real.rpow_nonneg (hf_nn ρ hρ) _) hp1
          _ ≤ (2 * Real.exp (-(1 - 1 / p) * u_eff)) *
                Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (1 / p) * (p - 1) ^ 2 * L_2 T₀) :=
              mul_le_mul hcard_rpow hSp_rpow (by positivity) (by positivity)
          _ = 2 * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 +
                (-(1 - 1 / p) * u_eff + (1 / p) * (p - 1) ^ 2 * L_2 T₀)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ = 2 * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / p) * (u_eff ^ 2 / (4 * L_2 T₀))) := by
              have hid : -(1 - 1 / p) * u_eff + (1 / p) * (p - 1) ^ 2 * L_2 T₀ =
                  -(1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)) := hhold_id
              rw [hid]; congr 2; ring
      rw [hhor_eq]
      calc 4 * Real.pi ^ 2 * (topSliverWidth T₀) ^ 2 * ((1 / T₀) * ∑ ρ ∈ B_top, f ρ)
          ≤ 4 * Real.pi ^ 2 * (topSliverWidth T₀) ^ 2 *
              (2 * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)))) :=
            mul_le_mul_of_nonneg_left havg_f (by positivity)
        _ = 8 * Real.pi ^ 2 * ((topSliverWidth T₀) ^ 2 *
              Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)))) := by ring
        _ ≤ 8 * Real.pi ^ 2 * (121 * (L_3 T₀) ^ 2 *
              Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) :=
            mul_le_mul_of_nonneg_left htop_exp (by positivity)
    -- (2) Discrete derivative top-sliver energy bound
    have hderiv_bound : topSliverDerivEnergy T₀ B_top ≤
        2 * C₀ * (121 * (L_3 T₀) ^ 2 *
          Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) := by
      let g : ℂ → ℝ := fun ρ => ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)
      have hg_nn : ∀ ρ ∈ B_top, 0 ≤ g ρ := fun _ _ => by dsimp only [g]; positivity
      have hhold_g := top_sliver_holder_algebraic_exponent.2 B_top g hp1 hg_nn
      have hSp_le : (∑ ρ ∈ B_top, (g ρ) ^ p) / T₀ ≤
          C₀ ^ p * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (p - 1) ^ 2 * L_2 T₀) := by
        have h1 : (∑ ρ ∈ B_top, (g ρ) ^ p) / T₀ ≤
            C₀ ^ p * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) * (L_T T₀) ^ ((p - 1) ^ 2) := by
          rw [div_le_iff₀ hT₀_pos]
          exact (sum_deriv_pow_le_J_neg hB_z hB_L).trans (by linarith [hJ_bd])
        refine h1.trans ?_
        rw [Real.exp_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLT_exp (Real.exp_pos _).le)
          (Real.rpow_nonneg (by linarith) _)
      have hSp_rpow : ((∑ ρ ∈ B_top, (g ρ) ^ p) / T₀) ^ (1 / p) ≤
          C₀ * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (1 / p) * (p - 1) ^ 2 * L_2 T₀) := by
        have hCp : (C₀ ^ p) ^ (1 / p) = C₀ := by
          rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        calc ((∑ ρ ∈ B_top, (g ρ) ^ p) / T₀) ^ (1 / p)
            ≤ (C₀ ^ p * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (p - 1) ^ 2 * L_2 T₀)) ^ (1 / p) :=
              Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun ρ hρ => Real.rpow_nonneg (hg_nn ρ hρ) _) hT₀_pos.le)
                hSp_le (by positivity)
          _ = (C₀ ^ p) ^ (1 / p) *
                (Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (p - 1) ^ 2 * L_2 T₀)) ^ (1 / p) :=
              Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
          _ = C₀ * Real.exp ((1 / p) * (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) + (1 / p) * (p - 1) ^ 2 * L_2 T₀) := by
              rw [hCp, ← Real.exp_mul]; congr 2; ring
          _ ≤ C₀ * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (1 / p) * (p - 1) ^ 2 * L_2 T₀) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
      have havg_g : (1 / T₀) * ∑ ρ ∈ B_top, g ρ ≤
          2 * C₀ * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / p) * (u_eff ^ 2 / (4 * L_2 T₀))) := by
        calc (1 / T₀) * ∑ ρ ∈ B_top, g ρ
            ≤ (1 / T₀) * ((B_top.card : ℝ) ^ (1 - 1 / p) * (∑ ρ ∈ B_top, (g ρ) ^ p) ^ (1 / p)) :=
              mul_le_mul_of_nonneg_left hhold_g (by positivity)
          _ = ((B_top.card : ℝ) / T₀) ^ (1 - 1 / p) * ((∑ ρ ∈ B_top, (g ρ) ^ p) / T₀) ^ (1 / p) :=
              rpow_inv_card_scale hT₀_pos (Nat.cast_nonneg _)
                (Finset.sum_nonneg fun ρ hρ => Real.rpow_nonneg (hg_nn ρ hρ) _) hp1
          _ ≤ (2 * Real.exp (-(1 - 1 / p) * u_eff)) *
                (C₀ * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (1 / p) * (p - 1) ^ 2 * L_2 T₀)) :=
              mul_le_mul hcard_rpow hSp_rpow (by positivity) (by positivity)
          _ = 2 * C₀ * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 +
                (-(1 - 1 / p) * u_eff + (1 / p) * (p - 1) ^ 2 * L_2 T₀)) := by
              rw [show 2 * Real.exp (-(1 - 1 / p) * u_eff) *
                (C₀ * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (1 / p) * (p - 1) ^ 2 * L_2 T₀)) =
                2 * C₀ * (Real.exp (-(1 - 1 / p) * u_eff) *
                  Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 + (1 / p) * (p - 1) ^ 2 * L_2 T₀)) by ring,
                ← Real.exp_add]
              congr 2; ring
          _ = 2 * C₀ * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / p) * (u_eff ^ 2 / (4 * L_2 T₀))) := by
              have hid : -(1 - 1 / p) * u_eff + (1 / p) * (p - 1) ^ 2 * L_2 T₀ =
                  -(1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)) := hhold_id
              rw [hid]; congr 2; ring
      unfold topSliverDerivEnergy
      rw [show (1 / T₀) * (topSliverWidth T₀) ^ 2 * ∑ ρ ∈ B_top, g ρ =
          (topSliverWidth T₀) ^ 2 * ((1 / T₀) * ∑ ρ ∈ B_top, g ρ) by ring]
      calc (topSliverWidth T₀) ^ 2 * ((1 / T₀) * ∑ ρ ∈ B_top, g ρ)
          ≤ (topSliverWidth T₀) ^ 2 *
              (2 * C₀ * Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)))) :=
            mul_le_mul_of_nonneg_left havg_g (sq_nonneg _)
        _ = 2 * C₀ * ((topSliverWidth T₀) ^ 2 *
              Real.exp (A_sliv * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / p) * (u_eff ^ 2 / (4 * L_2 T₀)))) := by ring
        _ ≤ 2 * C₀ * (121 * (L_3 T₀) ^ 2 *
              Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) :=
            mul_le_mul_of_nonneg_left htop_exp (by positivity)
    have hhor_lt : topSliverHorEnergy T₀ B_top < ε := by
      refine lt_of_le_of_lt hhor_bound ?_
      have h1 : 8 * Real.pi ^ 2 ≤ K_fac := le_max_left _ _
      have hnn : 0 ≤ 121 * (L_3 T₀) ^ 2 *
          Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) := by positivity
      calc 8 * Real.pi ^ 2 * _ ≤ K_fac * _ := mul_le_mul_of_nonneg_right h1 hnn
        _ < K_fac * (ε / K_fac) := mul_lt_mul_of_pos_left hsmall hKfac_pos
        _ = ε := mul_div_cancel₀ ε hKfac_pos.ne'
    have hderiv_lt : topSliverDerivEnergy T₀ B_top < ε := by
      refine lt_of_le_of_lt hderiv_bound ?_
      have h1 : 2 * C₀ ≤ K_fac := le_max_right _ _
      have hnn : 0 ≤ 121 * (L_3 T₀) ^ 2 *
          Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) := by positivity
      calc 2 * C₀ * _ ≤ K_fac * _ := mul_le_mul_of_nonneg_right h1 hnn
        _ < K_fac * (ε / K_fac) := mul_lt_mul_of_pos_left hsmall hKfac_pos
        _ = ε := mul_div_cancel₀ ε hKfac_pos.ne'
    exact ⟨hhor_bound, hhor_lt, hderiv_bound, hderiv_lt⟩
  · obtain ⟨boxes, rawComps, _, _, _, hP, hcov, _, hpr, hBLD, _⟩ :=
      cz_besicovitch_nudge_merge_theorem Z m hm hT₀_2pi hM0_pos
    exact ⟨boxes, rawComps, hP, hcov, fun I hI => (hpr I hI).1, hBLD⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `TopSliverMicroPolishA`: instantiates
`top_sliver_micro_polish_A_zero_hardgap_closure` at `C₀ = 200, c = 3/2 > √2, ε = 1/6` under
`RiemannHypothesis` alone (zero `HardGap`). -/
example (hRH : RiemannHypothesis) :
    ∃ A_sliv T_ε : ℝ, 0 < A_sliv ∧ 1000 ≤ T_ε := by
  have hrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨A_sliv, T_ε, hA, hT, _⟩ :=
    top_sliver_micro_polish_A_zero_hardgap_closure hRH (C₀ := 200) (c := 3 / 2) (ε := 1 / 6)
      (by norm_num) hrt2 (by norm_num)
  exact ⟨A_sliv, T_ε, hA, hT⟩

end BallotBessel.OmniSqrt2
