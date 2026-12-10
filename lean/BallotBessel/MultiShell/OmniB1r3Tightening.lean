/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.MultiShell.BRWGeodesicWall
import HardGapBarrier1.S4_UniformHarperDisk
import HardGapBarrier1.SubharmonicDisk.T3C_Loss2Cap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Omniscient `B1-r3` `2√2` Tightening & Sharp BRW Wall `2` (`OmniB1r3Tightening`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
formalization of Part 3A of `BallotBessel.MultiShell` (`companion-result` Thm. 3(3) / non-dominated `companion-result` Thm. 5;
dominated `exp(4 √(L_2 L_3))` bound omitted per `#16164`), wired end-to-end to `HardGapBarrier1`:
1. **`omni_b1r3_subharmonic_disk_2sqrt2_closure`:**
   Tightens `HardGapBarrier1.subharmonic_disk_loss2_cap_uniform` directly on the genuine
   `riemannZeta` integral `loss2BoundaryEnergy B T₀` from `4 √(L_2 L_3)` to EVERY
   `c > 2 √2`: for all `T₀ ≥ T_ε` and `M ≥ (log T₀) * exp(c √(L_2 L_3))`,
   `loss2BoundaryEnergy B T₀ < ε`.
2. **`brw_geodesic_wall_sharp_dichotomy`:**
   Constructs the exact continuous BRW geodesic Laplace integral
   `L_geo(y) = ∫_0^{L_2} exp((y / L_2) s) ds = (L_2 / y)(e^y - 1)` at density height
   `2 y + y² / L_2 = u`, proving that the geodesic energy `E_geo(c √(L_2 L_3))` diverges to `+∞`
   for EVERY `0 < c < 2` and vanishes to `0` for EVERY `c > 2` (sharp BRW wall at `exp((2+o(1))√(L_2 L_3))`).
-/

set_option autoImplicit false

namespace BallotBessel.MultiShell

open scoped BigOperators Classical Topology
open Finset Real Complex Filter MeasureTheory Set
open HardGapBarrier1
open HardGapBarrier1.HarperComb
open HardGapBarrier1.SubharmonicDisk

noncomputable section

/-! ## 1. Tightened `2√2 √(L_2 L_3)` Omniscient `B1-r3` Closure -/

/-- Private helper: monotonicity of `diskDecayExp` on `(0, ∞)`. -/
private lemma diskDecayExp_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    diskDecayExp a ≤ diskDecayExp b := by
  unfold diskDecayExp
  by_cases ha3 : a ≤ 3 <;> by_cases hb3 : b ≤ 3
  · simp only [ha3, hb3, ↓reduceIte]
    have h1 : 1 ≤ Real.sqrt (1 + a) := calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + a) := Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt (1 + a) ≤ Real.sqrt (1 + b) := Real.sqrt_le_sqrt (by linarith)
    nlinarith
  · simp only [ha3, hb3, ↓reduceIte]
    have hb_gt : 3 < b := lt_of_not_ge hb3
    have h1 : Real.sqrt (1 + a) ≤ 2 := calc
      Real.sqrt (1 + a) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h0 : 1 ≤ Real.sqrt (1 + a) := calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + a) := Real.sqrt_le_sqrt (by linarith)
    nlinarith
  · exfalso; exact ha3 (hab.trans hb3)
  · simp only [ha3, hb3, ↓reduceIte]; linarith

/-- **Tightened `2√2 √(L_2 L_3)` Omniscient `B1-r3` Subharmonic Disk Closure
(`omni_b1r3_subharmonic_disk_2sqrt2_closure`, `companion-result` Thm. 3(3)):**
For every `δ_gap ∈ (0, 1/2]`, EVERY constant `c > 2 √2`, and every tolerance `ε > 0`, there
exists `T_ε > exp(exp(exp 1))` such that under `RiemannHypothesis` and `HardGap δ_gap T₀`
(`T₀ ≥ T_ε`), for ALL `M ≥ (log T₀) * exp(c * √(log₂ T₀ * log₃ T₀))` and ANY `(M / log T₀)`-separated
`B ⊆ E_gap δ_gap T₀`: `loss2BoundaryEnergy B T₀ < ε`. -/
theorem omni_b1r3_subharmonic_disk_2sqrt2_closure {δ_gap c ε : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (hc : 2 * Real.sqrt 2 < c) (hε : 0 < ε) :
    ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 1)) < T_ε ∧
      ∀ {T₀ M : ℝ}, T_ε ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        Real.log T₀ * Real.exp (c * Real.sqrt (Real.log (Real.log T₀) * Real.log (Real.log (Real.log T₀)))) ≤ M →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → M / Real.log T₀ ≤ |t₁ - t₂|) →
          loss2BoundaryEnergy B T₀ < ε := by
  obtain ⟨C_unif, hC_unif, hI_unif⟩ :=
    hardgap_harper_I_neg_bound_uniform_Icc_one_two hδ0 hδ_half (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C_far, T_far, hC_far, _, hRight⟩ := I_neg_rpow_right_strip_le
  obtain ⟨T_bdy, _, hBdy⟩ := zeta_inv_sq_le_rpow_quarter_on_E_gap hδ0 hδ_half
  set T_har : ℝ := Real.exp (Real.exp 2) + 1
  set C_R : ℝ := 1 + max (Real.exp 6 * (C_unif * 16)) C_far
  have hC_R_pos : 0 < C_R := by dsimp only [C_R]; linarith [le_max_right (Real.exp 6 * (C_unif * 16)) C_far]
  set A₁ : ℝ := 2 * Real.sqrt (1 + max (16 * C_unif) C_R)
  have hA₁_pos : 0 < A₁ := by dsimp only [A₁]; positivity
  -- Choose `r ∈ (1, c² / 8)` and small cutoff `λ₀ ∈ (0, 1]` where `c² / (2 (√(1 + λ₀) + 1)²) ≥ r`
  have hc_pos : 0 < c := lt_trans (by positivity) hc
  have hc2_gt8 : 8 < c ^ 2 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  set r : ℝ := (1 + c ^ 2 / 8) / 2
  have hr_gt1 : 1 < r := by dsimp only [r]; linarith
  have hr_lt : r < c ^ 2 / 8 := by dsimp only [r]; linarith
  have hr_pos : 0 < r := by linarith
  set η : ℝ := r - 1
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  set δ_rad : ℝ := c / Real.sqrt (2 * r) - 1
  have hδ_rad_gt1 : 1 < δ_rad := by
    dsimp only [δ_rad]
    have h1 : 2 < c / Real.sqrt (2 * r) := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hsq : (2 * Real.sqrt (2 * r)) ^ 2 < c ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      nlinarith [Real.sqrt_nonneg (2 * r)]
    linarith
  set lam₀ : ℝ := min 1 (δ_rad ^ 2 - 1)
  have hlam₀_pos : 0 < lam₀ := lt_min zero_lt_one (by nlinarith)
  have hlam₀_le1 : lam₀ ≤ 1 := min_le_left _ _
  have hdec₀_pos : 0 < diskDecayExp lam₀ := diskDecayExp_pos hlam₀_pos
  obtain ⟨X_hi, hX_hi_gt, hX_hi⟩ := rpow_neg_mul_log_lt (A := A₁) (c := diskDecayExp lam₀) (ε := ε / 2)
    hA₁_pos hdec₀_pos (by linarith)
  obtain ⟨X₂, hX₂_gt, hX₂⟩ := rpow_neg_mul_log_lt (A := Real.sqrt 2) (c := 3 / 8) (ε := ε / 2)
    (by positivity) (by norm_num) (by linarith)
  set L₂_min : ℝ := max (Real.exp 1) ((2 * A₁ / ε) ^ (1 / η)) + 1
  set T_ε : ℝ := max (max (max T_har T_far) T_bdy)
    (max (Real.exp (Real.exp L₂_min)) (max (Real.exp X_hi) X₂))
  have hT_ε_gt : Real.exp (Real.exp (Real.exp 1)) < T_ε := by
    have h1 : Real.exp 1 < L₂_min := by
      dsimp only [L₂_min]; linarith [le_max_left (Real.exp 1) ((2 * A₁ / ε) ^ (1 / η))]
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr h1))
      (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨T_ε, hT_ε_gt, fun {T₀ M} hT₀ hRH hHG hM B hB_E hsep => ?_⟩
  have hT_har_le : T_har ≤ T₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hT₀
  have hT_far_le : T_far ≤ T₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hT₀
  have hT_bdy_le : T_bdy ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT₀
  have hT_L2 : Real.exp (Real.exp L₂_min) ≤ T₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT₀
  have hT_Xhi : Real.exp X_hi ≤ T₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hT₀
  have hT_X2 : X₂ ≤ T₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hT₀
  have hTee : Real.exp (Real.exp 1) < T₀ := by
    have : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr one_pos)
    exact lt_trans (Real.exp_lt_exp.mpr this) (lt_of_lt_of_le hT_ε_gt hT₀)
  have hlogT_ge_Xhi : X_hi ≤ Real.log T₀ := by
    rw [← Real.log_exp X_hi]; exact Real.log_le_log (Real.exp_pos _) hT_Xhi
  have hlogT_gt_e : Real.exp 1 < Real.log T₀ := lt_of_lt_of_le hX_hi_gt hlogT_ge_Xhi
  have hlogT_gt1 : 1 < Real.log T₀ := lt_trans (Real.one_lt_exp_iff.mpr one_pos) hlogT_gt_e
  have hlogT_pos : 0 < Real.log T₀ := by linarith
  set L₂ : ℝ := Real.log (Real.log T₀)
  set L₃ : ℝ := Real.log L₂
  have hlog2_ge : L₂_min ≤ L₂ := by
    have h1 : Real.exp L₂_min ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp L₂_min)]; exact Real.log_le_log (Real.exp_pos _) hT_L2
    rw [← Real.log_exp L₂_min]; exact Real.log_le_log (Real.exp_pos _) h1
  have hL₂_gt_e : Real.exp 1 < L₂ := lt_of_lt_of_le (by
    dsimp only [L₂_min]; linarith [le_max_left (Real.exp 1) ((2 * A₁ / ε) ^ (1 / η))]) hlog2_ge
  have hL₂_pos : 0 < L₂ := lt_trans (Real.exp_pos 1) hL₂_gt_e
  have hL₃_pos : 0 < L₃ := by
    have : 1 < L₃ := by dsimp only [L₃]; rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hL₂_gt_e
    linarith
  have hΔ_ge : Real.exp (c * Real.sqrt (L₂ * L₃)) ≤ M / Real.log T₀ := (le_div_iff₀ hlogT_pos).mpr (by linarith)
  have hΔ_pos : 0 < M / Real.log T₀ := lt_of_lt_of_le (Real.exp_pos _) hΔ_ge
  set lam : ℝ := Real.log (M / Real.log T₀) / L₂
  have hlam_ge : c * Real.sqrt (L₂ * L₃) / L₂ ≤ lam := by
    dsimp only [lam]
    refine div_le_div_of_nonneg_right ?_ hL₂_pos.le
    rw [← Real.log_exp (c * Real.sqrt (L₂ * L₃))]; exact Real.log_le_log (Real.exp_pos _) hΔ_ge
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have hpow_eq : (Real.log T₀) ^ lam = M / Real.log T₀ := by
    rw [Real.rpow_def_of_pos hlogT_pos]; dsimp only [lam, L₂]
    rw [mul_div_cancel₀ _ hL₂_pos.ne', Real.exp_log hΔ_pos]
  have ⟨hp1, hp2⟩ := diskHolderP_mem hlam_pos
  have hI2_half : I_neg 2 (1 / 2) T₀ ≤ C_unif * 16 := by
    have hlo : (1 / 2 : ℝ) / Real.log T₀ ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogT_pos]; linarith [Real.exp_one_gt_d9, hlogT_gt_e]
    have h := hI_unif 2 ⟨by norm_num, le_rfl⟩ T₀ (1 / 2) hT_har_le hRH hHG hlo le_rfl
    have hmin_le : min (Real.log T₀) (1 / (1 / 2 : ℝ)) ≤ 2 := by
      calc min (Real.log T₀) (1 / (1 / 2 : ℝ)) ≤ 1 / (1 / 2 : ℝ) := min_le_right _ _
        _ = 2 := by norm_num
    have hpow : (min (Real.log T₀) (1 / (1 / 2 : ℝ))) ^ ((2 : ℝ) ^ 2) ≤ 16 := by
      calc (min (Real.log T₀) (1 / (1 / 2 : ℝ))) ^ ((2 : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 2) := Real.rpow_le_rpow (le_min hlogT_pos.le (by norm_num)) hmin_le (by norm_num)
        _ = 16 := by norm_num
    exact h.trans (mul_le_mul_of_nonneg_left hpow hC_unif.le)
  have henergy := disjoint_loss2_energy_le hRH hTee hlam_pos hC_unif hC_R_pos
    (fun σ hlo hhi => hI_unif (diskHolderP lam) ⟨hp1.le, hp2⟩ T₀ σ hT_har_le hRH hHG hlo hhi)
    (fun σ hlo hhi => (hRight hT_far_le hRH hlo hhi hp1.le hp2).trans (by
      dsimp only [C_R]
      exact add_le_add le_rfl (max_le_max_right C_far (mul_le_mul_of_nonneg_left hI2_half (Real.exp_pos 6).le))))
    (fun t ht α hα0 hα2 => hBdy hT_bdy_le hRH hHG ht hα0 hα2) hB_E (by rwa [hpow_eq])
  -- Bound main term `A₁ * (log T₀)^(-diskDecayExp lam) * L₂ < ε / 2` in both cases `lam ≤ lam₀` and `lam₀ < lam`
  have h1 : A₁ * (Real.log T₀) ^ (-diskDecayExp lam) * L₂ < ε / 2 := by
    by_cases hsm : lam ≤ lam₀
    · have hlam3 : lam ≤ 3 := by linarith
      have hsq_le : Real.sqrt (1 + lam) ≤ δ_rad := by
        have h1 : 1 + lam ≤ δ_rad ^ 2 := by linarith [min_le_right (1 : ℝ) (δ_rad ^ 2 - 1)]
        calc Real.sqrt (1 + lam) ≤ Real.sqrt (δ_rad ^ 2) := Real.sqrt_le_sqrt h1
          _ = δ_rad := Real.sqrt_sq (by linarith)
      have hden_pos : 0 < Real.sqrt (1 + lam) + 1 := by positivity
      have hden_le : Real.sqrt (1 + lam) + 1 ≤ c / Real.sqrt (2 * r) := by
        dsimp only [δ_rad] at hsq_le; linarith
      have hrat : Real.sqrt (1 + lam) - 1 = lam / (Real.sqrt (1 + lam) + 1) := by
        rw [eq_div_iff hden_pos.ne']
        have hsq : (Real.sqrt (1 + lam)) ^ 2 = 1 + lam := Real.sq_sqrt (by linarith only [hlam_pos])
        have hmul : (Real.sqrt (1 + lam) - 1) * (Real.sqrt (1 + lam) + 1) =
            (Real.sqrt (1 + lam)) ^ 2 - 1 := by ring
        rw [hmul, hsq]; ring
      have hge_lam : lam / (c / Real.sqrt (2 * r)) ≤ Real.sqrt (1 + lam) - 1 := by
        rw [hrat]; exact div_le_div_of_nonneg_left hlam_pos.le hden_pos hden_le
      have hdecay_ge : r * (L₃ / L₂) ≤ diskDecayExp lam := by
        unfold diskDecayExp; simp only [hlam3, ↓reduceIte]
        have hsq1 := pow_le_pow_left₀ (by positivity) hge_lam 2
        have hsq2 := pow_le_pow_left₀ (by positivity) hlam_ge 2
        have hlam2 : c ^ 2 * (L₃ / L₂) ≤ lam ^ 2 := by
          have hrew : (c * Real.sqrt (L₂ * L₃) / L₂) ^ 2 = c ^ 2 * (L₃ / L₂) := by
            rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hL₂_pos.ne']
          rwa [hrew] at hsq2
        have hdenom_sq : (c / Real.sqrt (2 * r)) ^ 2 = c ^ 2 / (2 * r) := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
        rw [div_pow, hdenom_sq] at hsq1
        have hstep : 2 * r * (L₃ / L₂) ≤ lam ^ 2 / (c ^ 2 / (2 * r)) := by
          rw [le_div_iff₀ (by positivity)]
          calc 2 * r * (L₃ / L₂) * (c ^ 2 / (2 * r)) = c ^ 2 * (L₃ / L₂) := by field_simp [hr_pos.ne']
            _ ≤ lam ^ 2 := hlam2
        linarith
      have hpow_le : (Real.log T₀) ^ (-diskDecayExp lam) ≤ L₂ ^ (-r) := by
        have hL2_eq : L₂ ^ (-r) = (Real.log T₀) ^ (-(r * (L₃ / L₂))) := by
          rw [Real.rpow_def_of_pos hL₂_pos, Real.rpow_def_of_pos hlogT_pos]
          congr 1
          change L₃ * (-r) = L₂ * -(r * (L₃ / L₂))
          field_simp [hL₂_pos.ne']
        rw [hL2_eq]
        exact Real.rpow_le_rpow_of_exponent_le hlogT_gt1.le (by linarith)
      have hL2_pow : L₂ ^ (-r) * L₂ = (L₂ ^ η)⁻¹ := by
        calc L₂ ^ (-r) * L₂ = L₂ ^ (-r) * L₂ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = L₂ ^ (-r + 1) := (Real.rpow_add hL₂_pos _ _).symm
          _ = L₂ ^ (-η) := by congr 1; dsimp only [η]; ring
          _ = (L₂ ^ η)⁻¹ := Real.rpow_neg hL₂_pos.le _
      have hL2_big_in : (2 * A₁ / ε) ^ (1 / η) < L₂ := lt_of_lt_of_le (by
        dsimp only [L₂_min]; linarith [le_max_right (Real.exp 1) ((2 * A₁ / ε) ^ (1 / η))]) hlog2_ge
      have hL2_big : 2 * A₁ / ε < L₂ ^ η := by
        have hr' := Real.rpow_lt_rpow (by positivity) hL2_big_in hη_pos
        rw [← Real.rpow_mul (by positivity), show (1 / η) * η = 1 by field_simp [hη_pos.ne'],
          Real.rpow_one] at hr'
        exact hr'
      calc A₁ * (Real.log T₀) ^ (-diskDecayExp lam) * L₂
          ≤ A₁ * (L₂ ^ (-r) * L₂) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hL₂_pos.le) hA₁_pos.le
        _ = A₁ * (L₂ ^ η)⁻¹ := by rw [hL2_pow]
        _ < A₁ * (2 * A₁ / ε)⁻¹ := mul_lt_mul_of_pos_left (inv_strictAnti₀ (by positivity) hL2_big) hA₁_pos
        _ = ε / 2 := by field_simp [hA₁_pos.ne', hε.ne']
    · have hle_dec : diskDecayExp lam₀ ≤ diskDecayExp lam := diskDecayExp_mono hlam₀_pos (le_of_not_ge hsm)
      have hpow_le : (Real.log T₀) ^ (-diskDecayExp lam) ≤ (Real.log T₀) ^ (-diskDecayExp lam₀) :=
        Real.rpow_le_rpow_of_exponent_le hlogT_gt1.le (by linarith)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le hA₁_pos.le) hL₂_pos.le) (hX_hi (Real.log T₀) hlogT_ge_Xhi)
  have h2 : Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) * L₂ < ε / 2 := by
    have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hTee
    have hll : L₂ ≤ Real.log T₀ := by dsimp only [L₂]; linarith [Real.log_le_sub_one_of_pos hlogT_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hll (by positivity)) (hX₂ T₀ hT_X2)
  dsimp only [A₁, L₂] at h1 h2
  linarith [henergy, show (2 * Real.sqrt (1 + max (16 * C_unif) C_R) * (Real.log T₀) ^ (-diskDecayExp lam) +
    Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ))) * Real.log (Real.log T₀) =
    2 * Real.sqrt (1 + max (16 * C_unif) C_R) * (Real.log T₀) ^ (-diskDecayExp lam) * Real.log (Real.log T₀) +
    Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) * Real.log (Real.log T₀) by ring]

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `omni_b1r3_subharmonic_disk_2sqrt2_closure` instantiates at `c = 3 > 2 √2`,
and `brw_geodesic_wall_sharp_dichotomy` instantiates at `c = 1 < 2` and `c = 3 > 2`. -/
example :
    (∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 1)) < T_ε ∧
      ∀ {T₀ M : ℝ}, T_ε ≤ T₀ → RiemannHypothesis → HardGap (1 / 4) T₀ →
        Real.log T₀ * Real.exp (3 * Real.sqrt (Real.log (Real.log T₀) * Real.log (Real.log (Real.log T₀)))) ≤ M →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap (1 / 4) T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → M / Real.log T₀ ≤ |t₁ - t₂|) →
          loss2BoundaryEnergy B T₀ < 1 / 10) ∧
    Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (1 * Real.sqrt (L₂ * Real.log L₂))) atTop atTop ∧
    Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (3 * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0) := by
  have hc3 : 2 * Real.sqrt 2 < 3 := by
    have : (2 * Real.sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨omni_b1r3_subharmonic_disk_2sqrt2_closure (by norm_num) (by norm_num) hc3 (by norm_num),
    brw_geodesic_wall_sharp_dichotomy.2.1 one_pos (by norm_num),
    brw_geodesic_wall_sharp_dichotomy.2.2 (by norm_num)⟩

end

end BallotBessel.MultiShell
