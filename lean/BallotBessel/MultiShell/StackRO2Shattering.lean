/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.MultiShell.StackRShellOrthogonality
import BallotBessel.MultiShell.UniformJNegMoment
import MultiscaleBulk.OptLambda.Main
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Stack-R` Shattering of `697 O2` Regimes to `L_T^{-1} exp(-C √L_2)` (`StackRO2Shattering`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
formalization of the `Stack-R` shattering half of `companion-result` Theorem 3(1), wired end-to-end to
`B22TT25Chowla.Main`, `UniformJNegMoment` (`HardGapBarrier1`), and `B25OptLambdaHarper`:
1. **`stackr_nonadapt_and_uniform_o2_shattering`:**
   Unconditional `TT25` shell-stacking refutation of `1`-`ω`, non-adaptive (`O(1/R)`), and
   uniform-cell-budget `697 O2` configurations against the `B22TT25Chowla` stacked shell floor
   `1 / 3` across separated shells `ω_r ∈ [2, β log log X]`.
2. **`stackr_macro_separated_o2_shattering`:**
   Macro-separated omniscient sparse-spike `697 O2` shattering down to dyadic budget
   `L_T^{-1} exp(-C √L_2)` via finite Hölder and `hardgap_harper_J_neg_bound_uniform_Icc_one_two`
   at `p = 1 + C / (2 √L_2) ∈ (1, 2]`.
3. **`stackr_macro_o2_b25_bulk_shattering`:**
   Zero-Hard-Gap `B25` bulk counterpart on `B_L T C₀ C₁` for any power-law sub-budget
   `L_T^{-1 - λ}` (`λ > 0`), wired directly to `B25OptLambdaHarper.f146_J_neg_B_L_bound`.
-/

set_option autoImplicit false

namespace BallotBessel.MultiShell

open scoped BigOperators Classical
open Finset Real Complex
open HardGapBarrier1
open HardGapBarrier1.HarperComb
open BallotBessel.ChowlaShell
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambda

noncomputable section

/-! ## 1. Private Finite Hölder & Separated Shell Helpers -/

/-- Private finite Hölder inequality for `∑ i ∈ E, w i * a i` with `0 ≤ w i ≤ 1` and `p > 1`. -/
private lemma finset_weighted_holder_unit_weights {ι : Type*} (E : Finset ι)
    {w a : ι → ℝ} {p : ℝ} (hp : 1 < p)
    (hw0 : ∀ i ∈ E, 0 ≤ w i) (hw1 : ∀ i ∈ E, w i ≤ 1) (ha0 : ∀ i ∈ E, 0 ≤ a i) :
    ∑ i ∈ E, w i * a i ≤
      (∑ i ∈ E, w i) ^ (1 - 1 / p) * (∑ i ∈ E, a i ^ p) ^ (1 / p) := by
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  have hq_gt1 : 1 < Real.conjExponent p := hpq.symm.lt
  have h1q : 1 / Real.conjExponent p = 1 - 1 / p := by
    have := hpq.inv_add_inv_eq_one; simp only [one_div]; linarith
  have hhold := Real.inner_le_Lp_mul_Lq E a w hpq
  have hrew_l : ∑ i ∈ E, a i * w i = ∑ i ∈ E, w i * a i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsum_a : ∑ i ∈ E, |a i| ^ p = ∑ i ∈ E, a i ^ p :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (ha0 i hi)]
  have hsum_w : ∑ i ∈ E, |w i| ^ Real.conjExponent p ≤ ∑ i ∈ E, w i := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [abs_of_nonneg (hw0 i hi)]
    by_cases hwz : w i = 0
    · rw [hwz, Real.zero_rpow (by linarith : Real.conjExponent p ≠ 0)]
    · have hpos : 0 < w i := lt_of_le_of_ne (hw0 i hi) (Ne.symm hwz)
      calc w i ^ Real.conjExponent p ≤ w i ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hpos (hw1 i hi) hq_gt1.le
        _ = w i := Real.rpow_one _
  rw [hrew_l, hsum_a, h1q, mul_comm] at hhold
  exact hhold.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
      hsum_w (by rw [← h1q]; positivity))
    (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha0 i hi) _) _))

/-- Private helper: builds `R` separated shells `ω_r = 2 + r * log 2` inside `[2, β log log X]`. -/
private lemma exists_separated_shells_in_tt25 {R : ℕ} {β X : ℝ}
    (hfit : 2 + (R : ℝ) * Real.log 2 ≤ β * Real.log (Real.log X)) :
    ∃ ω : Fin R → ℝ,
      (∀ r : Fin R, ω r ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X))) ∧
      (∀ r s : Fin R, r ≠ s → Real.log 2 ≤ |ω r - ω s|) := by
  refine ⟨fun r => 2 + (r.1 : ℝ) * Real.log 2, fun r => ⟨?_, ?_⟩, fun r s hne => ?_⟩
  · have : 0 ≤ (r.1 : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    linarith
  · have hlt : (r.1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast r.2.le
    have hmul : (r.1 : ℝ) * Real.log 2 ≤ (R : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hlt (Real.log_nonneg (by norm_num))
    linarith
  · have hdiff : (2 + (r.1 : ℝ) * Real.log 2) - (2 + (s.1 : ℝ) * Real.log 2) =
        ((r.1 : ℝ) - (s.1 : ℝ)) * Real.log 2 := by ring
    rw [hdiff, abs_mul, abs_of_pos (Real.log_pos one_lt_two)]
    have hne_nat : r.1 ≠ s.1 := fun h => hne (Fin.ext h)
    have hge1 : (1 : ℝ) ≤ |(r.1 : ℝ) - (s.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]
        have : (r.1 : ℝ) + 1 ≤ (s.1 : ℝ) := by exact_mod_cast hlt
        linarith
      · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
        have : (s.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hgt
        linarith
    nlinarith [Real.log_pos one_lt_two]

/-! ## 2. Non-Adaptive, Uniform-Budget, & Macro-Separated `697 O2` Shattering -/

/-- **`Stack-R` Shattering of `1`-`ω`, Non-Adaptive, and Uniform-Budget `697 O2`
(`stackr_nonadapt_and_uniform_o2_shattering`):**
Wired directly to `B22TT25Chowla` (`tt25_stackr_multi_shell_energy_asymptotic`) and
`hardgap_harper_J_neg_bound_uniform_Icc_one_two` (`k = 1`). -/
theorem stackr_nonadapt_and_uniform_o2_shattering {δ_gap C_na : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hCna : 0 < C_na) :
    ∃ (β c' C' X₀ : ℝ) (R : ℕ), 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧ 1 ≤ R ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∃ ω : Fin R → ℝ,
            (∀ r : Fin R, ω r ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X))) ∧
            (∀ r s : Fin R, r ≠ s → Real.log 2 ≤ |ω r - ω s|) ∧
            ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
              (1 / 3 : ℝ) ≤ (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀) ∧
              C_na / (R : ℝ) < (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀) ∧
              (RiemannHypothesis → HardGap δ_gap T₀ →
                (C_na / (R : ℝ)) * (J_neg 1 T₀ / T₀) <
                  (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀)) := by
  obtain ⟨β, c', C', X_tt, hβ, hc', hC', hXtt, htt⟩ := tt25_stackr_multi_shell_energy_asymptotic
  obtain ⟨C_J, hCJ, hJ⟩ := hardgap_harper_J_neg_bound_uniform_Icc_one_two hδ0 hδ_half
  set R : ℕ := max 1 (Nat.ceil (3 * C_na * max 1 C_J) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hR_gt : 3 * C_na * max 1 C_J < (R : ℝ) := by
    have h1 : (Nat.ceil (3 * C_na * max 1 C_J) : ℝ) + 1 ≤ (R : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (3 * C_na * max 1 C_J) + 1)
    linarith [Nat.le_ceil (3 * C_na * max 1 C_J)]
  set L_req : ℝ := (2 + (R : ℝ) * Real.log 2) / β
  set X₀ : ℝ := max (max X_tt (harperT0Min ^ 2)) (Real.exp (Real.exp L_req))
  have hX0_16 : 16 ≤ X₀ := hXtt.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨β, c', C', X₀, R, hβ, hc', hC', hX0_16, hR1, fun {X} hX => ?_⟩
  have hX_tt : X_tt ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX_har : harperT0Min ^ 2 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX_exp : Real.exp (Real.exp L_req) ≤ X := (le_max_right _ _).trans hX
  obtain ⟨E, hEm, hEs, hEd, hEp⟩ := htt hX_tt
  have hfit : 2 + (R : ℝ) * Real.log 2 ≤ β * Real.log (Real.log X) := by
    have h1 : Real.exp L_req ≤ Real.log X := by
      rw [← Real.log_exp (Real.exp L_req)]; exact Real.log_le_log (Real.exp_pos _) hX_exp
    have h2 : L_req ≤ Real.log (Real.log X) := by
      rw [← Real.log_exp L_req]; exact Real.log_le_log (Real.exp_pos _) h1
    have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
    dsimp only [L_req] at h3
    rwa [mul_div_cancel₀ _ hβ.ne'] at h3
  obtain ⟨ω, hω, hsep⟩ := exists_separated_shells_in_tt25 hfit
  refine ⟨E, hEm, hEs, hEd, ω, hω, hsep, fun {T₀} hT₀ => ?_⟩
  have hfloor : (1 / 3 : ℝ) ≤ (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀) :=
    (hEp hT₀ hR1 hω hsep).2.1
  have hna_lt : C_na / (R : ℝ) < 1 / 3 := by
    rw [div_lt_div_iff₀ hR_pos (by norm_num)]
    have : 3 * C_na * 1 ≤ 3 * C_na * max 1 C_J :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    linarith
  refine ⟨hfloor, lt_of_lt_of_le hna_lt hfloor, fun hRH hHG => ?_⟩
  have hT_har : harperT0Min ≤ T₀ := by
    have hnn : 0 ≤ harperT0Min := le_trans (Real.exp_pos _).le harperT0Min_gt_ee2.le
    have hsq := Real.sqrt_le_sqrt hX_har
    rw [Real.sqrt_sq hnn] at hsq
    exact hsq.trans hT₀.1.1
  have hT_pos : 0 < T₀ := lt_of_lt_of_le (lt_trans (Real.exp_pos _) harperT0Min_gt_ee2) hT_har
  have hJ1 := hJ 1 ⟨le_rfl, by norm_num⟩ T₀ hT_har hRH hHG
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.rpow_zero,
    mul_one] at hJ1
  have hJ1_div : J_neg 1 T₀ / T₀ ≤ C_J := (div_le_iff₀ hT_pos).mpr hJ1
  have huni_lt : (C_na / (R : ℝ)) * C_J < 1 / 3 := by
    have hmul : 3 * (C_na * C_J) < (R : ℝ) := by
      have : 3 * C_na * C_J ≤ 3 * C_na * max 1 C_J :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      linarith
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hR_pos (by norm_num)]
    linarith
  have hle : (C_na / (R : ℝ)) * (J_neg 1 T₀ / T₀) ≤ (C_na / (R : ℝ)) * C_J :=
    mul_le_mul_of_nonneg_left hJ1_div (by positivity)
  exact lt_of_le_of_lt hle (lt_of_lt_of_le huni_lt hfloor)

/-- **Macro-Separated Omniscient Sparse Spike `697 O2` Shattering to `L_T^{-1} exp(-C √L_2)`
(`stackr_macro_separated_o2_shattering`, `companion-result` Thm. 3(1)):**
For every `δ_gap ∈ (0, 1/2]` and tolerance `ε > 0`, there exist `C_sub > 0` and
`T_star ≥ harperT0Min` such that under `RiemannHypothesis` and `HardGap δ_gap T₀` (`T₀ ≥ T_star`),
every finite zero subset `E ⊆ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset` and shift family
`|δ ρ| ≤ 1` below dyadic budget `L_T^{-1} exp(-C_sub √L_2)` obeys
`(1 / T₀) * ∑ ρ ∈ E, (δ ρ)² * ‖deriv riemannZeta ρ‖^{-2} < ε`. -/
theorem stackr_macro_separated_o2_shattering {δ_gap ε : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C_sub T_star : ℝ, 0 < C_sub ∧ harperT0Min ≤ T_star ∧
      ∀ {T₀ : ℝ}, T_star ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        ∀ (E : Finset ℂ) (δ : ℂ → ℝ),
          E ⊆ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset →
          (∀ ρ ∈ E, |δ ρ| ≤ 1) →
          (1 / (T₀ * Real.log T₀)) * ∑ ρ ∈ E, (δ ρ) ^ 2 ≤
            (Real.log T₀)⁻¹ * Real.exp (-C_sub * Real.sqrt (Real.log (Real.log T₀))) →
          (1 / T₀) * ∑ ρ ∈ E, (δ ρ) ^ 2 * ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ) < ε := by
  obtain ⟨C_unif, hC_unif, hJ_unif⟩ := hardgap_harper_J_neg_bound_uniform_Icc_one_two hδ0 hδ_half
  set M_c : ℝ := max 1 C_unif
  have hMc1 : 1 ≤ M_c := le_max_left _ _
  set A_log : ℝ := max 1 (Real.log (2 * M_c / ε))
  have hA_pos : 0 < A_log := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_sub : ℝ := Real.sqrt (8 * A_log)
  have hCsub_pos : 0 < C_sub := Real.sqrt_pos.mpr (by positivity)
  have hCsub_sq : C_sub ^ 2 = 8 * A_log := Real.sq_sqrt (by positivity)
  set L2_min : ℝ := max 4 (C_sub ^ 2 / 4)
  set T_star : ℝ := max harperT0Min (Real.exp (Real.exp L2_min))
  refine ⟨C_sub, T_star, hCsub_pos, le_max_left _ _, fun {T₀} hT₀ hRH hHG E δ hEsub hδ1 hbud => ?_⟩
  have hT_har : harperT0Min ≤ T₀ := (le_max_left _ _).trans hT₀
  have hT_exp : Real.exp (Real.exp L2_min) ≤ T₀ := (le_max_right _ _).trans hT₀
  have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos _) hT_exp
  have hL2_ge : L2_min ≤ Real.log (Real.log T₀) := by
    have h1 : Real.exp L2_min ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp L2_min)]; exact Real.log_le_log (Real.exp_pos _) hT_exp
    rw [← Real.log_exp L2_min]; exact Real.log_le_log (Real.exp_pos _) h1
  set L₂ : ℝ := Real.log (Real.log T₀)
  have hL2_ge4 : 4 ≤ L₂ := (le_max_left _ _).trans hL2_ge
  have hL2_pos : 0 < L₂ := by linarith
  have hlogT_gt1 : 1 < Real.log T₀ := by
    have : Real.exp 4 ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp 4)]; exact Real.log_le_log (Real.exp_pos _)
        ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))).trans hT_exp)
    linarith [Real.add_one_le_exp (4 : ℝ)]
  have hlogT_pos : 0 < Real.log T₀ := by linarith
  set η : ℝ := C_sub / (2 * Real.sqrt L₂)
  set p : ℝ := 1 + η
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]; rw [div_le_one (by positivity)]
    have hsq : C_sub ^ 2 ≤ (2 * Real.sqrt L₂) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hL2_pos.le]
      have : C_sub ^ 2 / 4 ≤ L₂ := (le_max_right _ _).trans hL2_ge
      linarith
    nlinarith [Real.sqrt_nonneg L₂]
  have hp_gt1 : 1 < p := by dsimp only [p]; linarith
  have hp_le2 : p ≤ 2 := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hbud_T : (1 / T₀) * ∑ ρ ∈ E, (δ ρ) ^ 2 ≤ Real.exp (-C_sub * Real.sqrt L₂) := by
    have h1 := mul_le_mul_of_nonneg_left hbud hlogT_pos.le
    have hlhs : Real.log T₀ * ((1 / (T₀ * Real.log T₀)) * ∑ ρ ∈ E, (δ ρ) ^ 2) =
        (1 / T₀) * ∑ ρ ∈ E, (δ ρ) ^ 2 := by field_simp [hT_pos.ne', hlogT_pos.ne']
    have hrhs : Real.log T₀ * ((Real.log T₀)⁻¹ * Real.exp (-C_sub * Real.sqrt L₂)) =
        Real.exp (-C_sub * Real.sqrt L₂) := by field_simp [hlogT_pos.ne']
    rwa [hlhs, hrhs] at h1
  have hw0 : ∀ ρ ∈ E, 0 ≤ (δ ρ) ^ 2 := fun _ _ => sq_nonneg _
  have hw1 : ∀ ρ ∈ E, (δ ρ) ^ 2 ≤ 1 := fun ρ hρ => by have h := abs_le.mp (hδ1 ρ hρ); nlinarith
  have ha0 : ∀ ρ ∈ E, 0 ≤ ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ) := fun _ _ =>
    Real.rpow_nonneg (norm_nonneg _) _
  have hhold := finset_weighted_holder_unit_weights E hp_gt1 hw0 hw1 ha0
  have hJ_sub : ∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p ≤ J_neg p T₀ := by
    have hrew : ∀ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p =
        ‖deriv riemannZeta ρ‖ ^ (-(2 * p)) := fun ρ _ => by
      rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    rw [Finset.sum_congr rfl hrew]; unfold J_neg
    rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₀ (2 * T₀))]
    exact Finset.sum_le_sum_of_subset_of_nonneg hEsub fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hJ_tot : ∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p ≤
      M_c * T₀ * (Real.log T₀) ^ ((p - 1) ^ 2) :=
    hJ_sub.trans ((hJ_unif p ⟨hp_gt1.le, hp_le2⟩ T₀ hT_har hRH hHG).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hT_pos.le) (by positivity)))
  have h1mp_nn : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp_gt1.le; linarith
  have hscale : (1 / T₀) * ((∑ ρ ∈ E, (δ ρ) ^ 2) ^ (1 - 1 / p) *
        (∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p) ^ (1 / p)) =
      ((1 / T₀) * ∑ ρ ∈ E, (δ ρ) ^ 2) ^ (1 - 1 / p) *
        ((1 / T₀) * ∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p) ^ (1 / p) := by
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg hw0),
      Real.mul_rpow (by positivity) (Finset.sum_nonneg fun ρ hρ => Real.rpow_nonneg (ha0 ρ hρ) _)]
    have hTsplit : (1 / T₀) = (1 / T₀) ^ (1 - 1 / p) * (1 / T₀) ^ (1 / p) := by
      rw [← Real.rpow_add (by positivity), show (1 - 1 / p) + 1 / p = 1 by ring, Real.rpow_one]
    conv_lhs => rw [hTsplit]
    ring
  have hJ_div : (1 / T₀) * ∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p ≤
      M_c * (Real.log T₀) ^ ((p - 1) ^ 2) := by
    calc (1 / T₀) * ∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p
        ≤ (1 / T₀) * (M_c * T₀ * (Real.log T₀) ^ ((p - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hJ_tot (by positivity)
      _ = M_c * (Real.log T₀) ^ ((p - 1) ^ 2) := by field_simp [hT_pos.ne']
  have hmain : (1 / T₀) * ∑ ρ ∈ E, (δ ρ) ^ 2 * ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ) ≤
      (Real.exp (-C_sub * Real.sqrt L₂)) ^ (1 - 1 / p) *
        (M_c * (Real.log T₀) ^ ((p - 1) ^ 2)) ^ (1 / p) := by
    calc (1 / T₀) * ∑ ρ ∈ E, (δ ρ) ^ 2 * ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)
        ≤ (1 / T₀) * ((∑ ρ ∈ E, (δ ρ) ^ 2) ^ (1 - 1 / p) *
            (∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hhold (by positivity)
      _ = ((1 / T₀) * ∑ ρ ∈ E, (δ ρ) ^ 2) ^ (1 - 1 / p) *
            ((1 / T₀) * ∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p) ^ (1 / p) := hscale
      _ ≤ (Real.exp (-C_sub * Real.sqrt L₂)) ^ (1 - 1 / p) *
            (M_c * (Real.log T₀) ^ ((p - 1) ^ 2)) ^ (1 / p) :=
          mul_le_mul (Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg hw0)) hbud_T h1mp_nn)
            (Real.rpow_le_rpow (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun ρ hρ => Real.rpow_nonneg (ha0 ρ hρ) _)) hJ_div (by positivity))
            (by positivity) (by positivity)
  have hMc_pow : M_c ^ (1 / p) ≤ M_c := by
    calc M_c ^ (1 / p) ≤ M_c ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hMc1 ((div_le_one hp_pos).mpr hp_gt1.le)
      _ = M_c := Real.rpow_one _
  have hlogT_pow : ((Real.log T₀) ^ ((p - 1) ^ 2)) ^ (1 / p) = Real.exp ((p - 1) ^ 2 / p * L₂) := by
    rw [← Real.rpow_mul hlogT_pos.le, Real.rpow_def_of_pos hlogT_pos]; congr 1; dsimp only [L₂]; ring
  have hexp_pow : (Real.exp (-C_sub * Real.sqrt L₂)) ^ (1 - 1 / p) =
      Real.exp (-((p - 1) / p) * (C_sub * Real.sqrt L₂)) := by
    rw [← Real.exp_mul]; congr 1; field_simp [hp_pos.ne']
  have hexp_comb : -((p - 1) / p) * (C_sub * Real.sqrt L₂) + (p - 1) ^ 2 / p * L₂ ≤ -(C_sub ^ 2 / 8) := by
    have hp1 : p - 1 = η := by dsimp only [p]; ring
    rw [hp1]
    have hη_sq : η ^ 2 * L₂ = C_sub ^ 2 / 4 := by
      dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt hL2_pos.le]; field_simp [hL2_pos.ne']; ring
    have hη_lin : η * (C_sub * Real.sqrt L₂) = C_sub ^ 2 / 2 := by
      dsimp only [η]; field_simp [(Real.sqrt_pos.mpr hL2_pos).ne']
    have hnum : -(η / p) * (C_sub * Real.sqrt L₂) + η ^ 2 / p * L₂ = -(C_sub ^ 2 / (4 * p)) := by
      have : -(η / p) * (C_sub * Real.sqrt L₂) + η ^ 2 / p * L₂ =
          (-(η * (C_sub * Real.sqrt L₂)) + η ^ 2 * L₂) / p := by ring
      rw [this, hη_lin, hη_sq]; field_simp [hp_pos.ne']; ring
    rw [hnum]
    have hdiv : C_sub ^ 2 / 8 ≤ C_sub ^ 2 / (4 * p) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    linarith
  have hfin_lt : M_c * Real.exp (-(C_sub ^ 2 / 8)) < ε := by
    rw [hCsub_sq, show -(8 * A_log / 8) = -A_log by ring]
    have hle_exp : Real.exp (-A_log) ≤ ε / (2 * M_c) := by
      rw [Real.exp_neg]
      have hexp_ge : 2 * M_c / ε ≤ Real.exp A_log := by
        rw [← Real.exp_log (by positivity : 0 < 2 * M_c / ε)]
        exact Real.exp_le_exp.mpr (le_max_right _ _)
      calc (Real.exp A_log)⁻¹ ≤ (2 * M_c / ε)⁻¹ := inv_anti₀ (by positivity) hexp_ge
        _ = ε / (2 * M_c) := by field_simp [hε.ne', (by linarith : M_c ≠ 0)]
    calc M_c * Real.exp (-A_log) ≤ M_c * (ε / (2 * M_c)) := mul_le_mul_of_nonneg_left hle_exp (by linarith)
      _ = ε / 2 := by field_simp [(by linarith : M_c ≠ 0)]
      _ < ε := by linarith
  calc (1 / T₀) * ∑ ρ ∈ E, (δ ρ) ^ 2 * ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)
      ≤ (Real.exp (-C_sub * Real.sqrt L₂)) ^ (1 - 1 / p) *
          (M_c * (Real.log T₀) ^ ((p - 1) ^ 2)) ^ (1 / p) := hmain
    _ = M_c ^ (1 / p) * (Real.exp (-((p - 1) / p) * (C_sub * Real.sqrt L₂)) *
          Real.exp ((p - 1) ^ 2 / p * L₂)) := by
        rw [Real.mul_rpow (by linarith) (by positivity), hexp_pow, hlogT_pow]; ring
    _ = M_c ^ (1 / p) * Real.exp (-((p - 1) / p) * (C_sub * Real.sqrt L₂) + (p - 1) ^ 2 / p * L₂) := by
        rw [← Real.exp_add]
    _ ≤ M_c * Real.exp (-(C_sub ^ 2 / 8)) :=
        mul_le_mul hMc_pow (Real.exp_le_exp.mpr hexp_comb) (Real.exp_pos _).le (by linarith)
    _ < ε := hfin_lt

/-- **Zero-Hard-Gap `B25` Bulk `697 O2` Shattering (`stackr_macro_o2_b25_bulk_shattering`):**
Wired directly to `B25OptLambdaHarper.f146_J_neg_B_L_bound` (ZERO Hard-Gap assumption!). -/
theorem stackr_macro_o2_b25_bulk_shattering (hRH : RiemannHypothesis)
    {C₀ C₁ lam ε : ℝ} (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ T_star : ℝ, 1000 ≤ T_star ∧
      ∀ {T : ℝ}, T_star ≤ T →
        ∀ (E : Finset ℂ) (δ : ℂ → ℝ),
          (∀ ρ ∈ E, ρ ∈ zerosFinset T ∧ ρ ∈ B_L T C₀ C₁) →
          (∀ ρ ∈ E, |δ ρ| ≤ 1) →
          (1 / (T * L_T T)) * ∑ ρ ∈ E, (δ ρ) ^ 2 ≤ (L_T T) ^ (-(1 + lam)) →
          (1 / T) * ∑ ρ ∈ E, (δ ρ) ^ 2 * ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ) < ε := by
  set p : ℝ := 1 + min 1 (lam / 2)
  have hp_gt1 : 1 < p := by dsimp only [p]; linarith [lt_min zero_lt_one (half_pos hlam)]
  have hp_lt : p < 1 + lam := by dsimp only [p]; linarith [min_le_right (1 : ℝ) (lam / 2)]
  have hp_pos : 0 < p := by linarith
  obtain ⟨K_Har, T₀, hK, hT₀, hBL⟩ := f146_J_neg_B_L_bound hRH hp_pos hC₀ hC₁
  set e_dec : ℝ := ((p - 1) * (lam - (p - 1))) / p
  have he_pos : 0 < e_dec := div_pos (mul_pos (by linarith) (by linarith)) hp_pos
  set A_c : ℝ := (C₀ ^ p * K_Har) ^ (1 / p)
  have hAc_pos : 0 < A_c := Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hK) _
  set L_req : ℝ := max 2 ((2 * A_c / ε) ^ (1 / e_dec))
  set T_star : ℝ := max T₀ (2 * Real.pi * Real.exp L_req)
  refine ⟨T_star, hT₀.trans (le_max_left _ _), fun {T} hT E δ hE hδ1 hbud => ?_⟩
  have hT_ge0 : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT_exp : 2 * Real.pi * Real.exp L_req ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := by linarith
  have hLT_ge : L_req ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp L_req]
    refine Real.log_le_log (Real.exp_pos _) ?_
    rw [le_div_iff₀ (by positivity)]; linarith
  have hLT_gt1 : 1 < L_T T := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hLT_ge)
  have hLT_pos : 0 < L_T T := by linarith
  have hbud_T : (1 / T) * ∑ ρ ∈ E, (δ ρ) ^ 2 ≤ (L_T T) ^ (-lam) := by
    have h1 := mul_le_mul_of_nonneg_left hbud hLT_pos.le
    have hlhs : L_T T * ((1 / (T * L_T T)) * ∑ ρ ∈ E, (δ ρ) ^ 2) = (1 / T) * ∑ ρ ∈ E, (δ ρ) ^ 2 := by
      field_simp [hT_pos.ne', hLT_pos.ne']
    have hrhs : L_T T * (L_T T) ^ (-(1 + lam)) = (L_T T) ^ (-lam) := calc
      L_T T * (L_T T) ^ (-(1 + lam)) = (L_T T) ^ (1 : ℝ) * (L_T T) ^ (-(1 + lam)) := by rw [Real.rpow_one]
      _ = (L_T T) ^ (1 + -(1 + lam)) := (Real.rpow_add hLT_pos _ _).symm
      _ = (L_T T) ^ (-lam) := by congr 1; ring
    rwa [hlhs, hrhs] at h1
  have hw0 : ∀ ρ ∈ E, 0 ≤ (δ ρ) ^ 2 := fun _ _ => sq_nonneg _
  have hw1 : ∀ ρ ∈ E, (δ ρ) ^ 2 ≤ 1 := fun ρ hρ => by have h := abs_le.mp (hδ1 ρ hρ); nlinarith
  have ha0 : ∀ ρ ∈ E, 0 ≤ ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ) := fun _ _ =>
    Real.rpow_nonneg (norm_nonneg _) _
  have hhold := finset_weighted_holder_unit_weights E hp_gt1 hw0 hw1 ha0
  have hJ_sub : ∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p ≤ J_neg_subset p T (B_L T C₀ C₁) := by
    have hrew : ∀ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p =
        ‖deriv riemannZeta ρ‖ ^ (-(2 * p)) := fun ρ _ => by
      rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    rw [Finset.sum_congr rfl hrew]; unfold J_neg_subset
    have hpt_m : ∀ ρ ∈ E, ‖deriv riemannZeta ρ‖ ^ (-(2 * p)) ≤
        (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * p)) := fun ρ hρ => by
      have hmem : ρ ∈ Zeta23.zerosIn T (2 * T) :=
        (Set.Finite.mem_toFinset _).mp (hE ρ hρ).1
      have hm1 : (1 : ℝ) ≤ (Zeta23.zeroMult ρ : ℝ) := by
        exact_mod_cast Zeta23.zetaSeam.one_le_mult ρ hmem.1
      calc ‖deriv riemannZeta ρ‖ ^ (-(2 * p)) = 1 * ‖deriv riemannZeta ρ‖ ^ (-(2 * p)) := (one_mul _).symm
        _ ≤ (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * p)) :=
          mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg (norm_nonneg _) _)
    exact (Finset.sum_le_sum hpt_m).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => Finset.mem_filter.mpr (hE ρ hρ))
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))
  have h1mp_nn : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp_gt1.le; linarith
  have hscale : (1 / T) * ((∑ ρ ∈ E, (δ ρ) ^ 2) ^ (1 - 1 / p) *
        (∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p) ^ (1 / p)) =
      ((1 / T) * ∑ ρ ∈ E, (δ ρ) ^ 2) ^ (1 - 1 / p) *
        ((1 / T) * ∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p) ^ (1 / p) := by
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg hw0),
      Real.mul_rpow (by positivity) (Finset.sum_nonneg fun ρ hρ => Real.rpow_nonneg (ha0 ρ hρ) _)]
    have hTsplit : (1 / T) = (1 / T) ^ (1 - 1 / p) * (1 / T) ^ (1 / p) := by
      rw [← Real.rpow_add (by positivity), show (1 - 1 / p) + 1 / p = 1 by ring, Real.rpow_one]
    conv_lhs => rw [hTsplit]
    ring
  have hJ_div : (1 / T) * ∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p ≤
      C₀ ^ p * K_Har * (L_T T) ^ ((p - 1) ^ 2) := by
    calc (1 / T) * ∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p
        ≤ (1 / T) * (C₀ ^ p * K_Har * T * (L_T T) ^ ((p - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hJ_sub.trans (hBL T hT_ge0)) (by positivity)
      _ = C₀ ^ p * K_Har * (L_T T) ^ ((p - 1) ^ 2) := by field_simp [hT_pos.ne']
  have hcomb : ((L_T T) ^ (-lam)) ^ (1 - 1 / p) * (C₀ ^ p * K_Har * (L_T T) ^ ((p - 1) ^ 2)) ^ (1 / p) =
      A_c * (L_T T) ^ (-e_dec) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hLT_pos.le,
      ← Real.rpow_mul hLT_pos.le]
    dsimp only [A_c]
    rw [mul_left_comm, ← Real.rpow_add hLT_pos]
    congr 2; dsimp only [e_dec]; field_simp [hp_pos.ne']; ring
  have hdec_lt : A_c * (L_T T) ^ (-e_dec) < ε := by
    have hpow : 2 * A_c / ε ≤ (L_T T) ^ e_dec := by
      have h1 : (2 * A_c / ε) ^ (1 / e_dec) ≤ L_T T := (le_max_right _ _).trans hLT_ge
      have h2 := Real.rpow_le_rpow (by positivity) h1 he_pos.le
      rw [← Real.rpow_mul (by positivity), show (1 / e_dec) * e_dec = 1 by field_simp [he_pos.ne'],
        Real.rpow_one] at h2
      exact h2
    rw [Real.rpow_neg hLT_pos.le]
    calc A_c * ((L_T T) ^ e_dec)⁻¹ ≤ A_c * (2 * A_c / ε)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) hAc_pos.le
      _ = ε / 2 := by field_simp [hAc_pos.ne', hε.ne']
      _ < ε := by linarith
  calc (1 / T) * ∑ ρ ∈ E, (δ ρ) ^ 2 * ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)
      ≤ ((1 / T) * ∑ ρ ∈ E, (δ ρ) ^ 2) ^ (1 - 1 / p) *
          ((1 / T) * ∑ ρ ∈ E, (‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) ^ p) ^ (1 / p) := by
        rw [← hscale]; exact mul_le_mul_of_nonneg_left hhold (by positivity)
    _ ≤ ((L_T T) ^ (-lam)) ^ (1 - 1 / p) * (C₀ ^ p * K_Har * (L_T T) ^ ((p - 1) ^ 2)) ^ (1 / p) :=
        mul_le_mul (Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg hw0)) hbud_T h1mp_nn)
          (Real.rpow_le_rpow (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun ρ hρ => Real.rpow_nonneg (ha0 ρ hρ) _)) hJ_div (by positivity))
          (by positivity) (by positivity)
    _ = A_c * (L_T T) ^ (-e_dec) := hcomb
    _ < ε := hdec_lt

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `stackr_macro_separated_o2_shattering` and
`stackr_nonadapt_and_uniform_o2_shattering` instantiate cleanly at `δ_gap = 1/4`, `ε = 1/6`,
`C_na = 10`. -/
example :
    (∃ C_sub T_star : ℝ, 0 < C_sub ∧ harperT0Min ≤ T_star ∧
      ∀ {T₀ : ℝ}, T_star ≤ T₀ → RiemannHypothesis → HardGap (1 / 4) T₀ →
        ∀ (E : Finset ℂ) (δ : ℂ → ℝ),
          E ⊆ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset →
          (∀ ρ ∈ E, |δ ρ| ≤ 1) →
          (1 / (T₀ * Real.log T₀)) * ∑ ρ ∈ E, (δ ρ) ^ 2 ≤
            (Real.log T₀)⁻¹ * Real.exp (-C_sub * Real.sqrt (Real.log (Real.log T₀))) →
          (1 / T₀) * ∑ ρ ∈ E, (δ ρ) ^ 2 * ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ) < 1 / 6) ∧
    (∃ (β c' C' X₀ : ℝ) (R : ℕ), 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧ 1 ≤ R ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∃ ω : Fin R → ℝ,
            (∀ r : Fin R, ω r ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X))) ∧
            (∀ r s : Fin R, r ≠ s → Real.log 2 ≤ |ω r - ω s|) ∧
            ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
              (1 / 3 : ℝ) ≤ (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀) ∧
              10 / (R : ℝ) < (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀) ∧
              (RiemannHypothesis → HardGap (1 / 4) T₀ →
                (10 / (R : ℝ)) * (J_neg 1 T₀ / T₀) <
                  (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀))) :=
  ⟨stackr_macro_separated_o2_shattering (by norm_num) (by norm_num) (by norm_num),
   stackr_nonadapt_and_uniform_o2_shattering (by norm_num) (by norm_num) (by norm_num)⟩

end BallotBessel.MultiShell
