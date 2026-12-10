/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.SubharmonicDisk.T3C_Loss2CapCore

/-!
# Track 3C — Subharmonic Disk Adversarial Bound & Loss-`#2` Cap (`T3C_Loss2Cap`)

100% pure-Mathlib closure of Bucket B6 and Theorem 4.1 (`companion-result` / `S01` §4.1) from
`RiemannHypothesis`, `HardGap δ_gap T₀`, and the Track-3B `I_neg` moment bound (`0` `sorry`,
standard axioms only, zero analytic-bridge structures):
1. `subharmonic_disk_adversarial_bound_of_I_neg`: proves the adversarial-boundary disk sum bound
   for `‖riemannZeta (((1/2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)` over any
   `Δ_M`-separated `B ⊆ E_gap δ_gap T₀`.
2. `subharmonic_disk_loss2_cap_of_I_neg`: proves `loss2BoundaryEnergy B T₀ = o(1)` as `T₀ → ∞`
   for any fixed `λ > 0` (`Δ_M = (log T₀)^λ`) directly from the Track-3B `I_neg` bound.
3. `subharmonic_disk_loss2_cap_uniform_of_I_neg`: proves `loss2BoundaryEnergy B T₀ = o(1)` as
   `T₀ → ∞` down to the full Theorem-4.1 threshold `M ≥ (log T₀) exp(4 √(log₂ T₀ log₃ T₀))`
   (i.e. `λ ≥ 4 √(log₂ T₀ log₃ T₀) / log₂ T₀`) from the `[1, 2]`-uniform Harper bound.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set

namespace HardGapBarrier1.SubharmonicDisk

noncomputable section

/-! ## 1. Subharmonic Disk Adversarial-Boundary Inequality -/

/-- **Full Pure-Mathlib Subharmonic Disk Adversarial-Boundary Bound (Bucket B6):**
Given the Track-3B `I_neg` moment bound, proves the adversarial-boundary disk sum inequality
for `‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)` over any
`Δ_M`-separated `B ⊆ E_gap δ_gap T₀`. -/
theorem subharmonic_disk_adversarial_bound_of_I_neg {δ_gap T_har : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (hT_har : Real.exp (Real.exp 1) < T_har)
    (hI_neg : ∀ k c : ℝ, 0 < k → 0 < c →
      ∃ C_k : ℝ, 0 < C_k ∧
        ∀ T₀ α : ℝ, T_har ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
          c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
          I_neg k α T₀ ≤ C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) :
    ∃ C_disk T_disk : ℝ, 0 < C_disk ∧ Real.exp (Real.exp 1) < T_disk ∧
      ∀ T₀ Δ_M α : ℝ, T_disk ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        0 < Δ_M → 1 / Real.log T₀ ≤ α → α ≤ 1 / 2 →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (1 / T₀) * (∑ t ∈ B,
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
            C_disk * max (1 / α ^ 2) (2 / (α * Δ_M)) := by
  have h1 := hI_neg 1 (1 / 2) one_pos (by norm_num)
  have h2 := hI_neg 2 (1 / 2) (by norm_num) (by norm_num)
  have hR := I_neg_rpow_right_strip_le
  have hBdy := zeta_inv_sq_le_rpow_quarter_on_E_gap hδ0 hδ_half
  let C₁ : ℝ := Classical.choose h1
  have hC₁_spec := Classical.choose_spec h1
  let C₂ : ℝ := Classical.choose h2
  have hC₂_spec := Classical.choose_spec h2
  let C_far : ℝ := Classical.choose hR
  have hR1 := Classical.choose_spec hR
  let T_far : ℝ := Classical.choose hR1
  have hR2 := Classical.choose_spec hR1
  let T_bdy : ℝ := Classical.choose hBdy
  have hBdy_spec := Classical.choose_spec hBdy
  let C_R : ℝ := 1 + max (Real.exp 6 * (C₂ * 16)) C_far
  let M₁ : ℝ := max (2 * C₁) C_R
  let C_disk : ℝ := 4 * M₁ / Real.pi + 3
  let T_disk : ℝ := max (max T_har T_far) T_bdy
  have hC_R_pos : 0 < C_R := by dsimp only [C_R]; linarith [le_max_right (Real.exp 6 * (C₂ * 16)) C_far, hR2.1]
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hC_R_pos (le_max_right _ _)
  have hC_disk_pos : 0 < C_disk := by dsimp only [C_disk]; positivity
  have hT_disk_gt : Real.exp (Real.exp 1) < T_disk :=
    lt_of_lt_of_le hT_har (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_disk, T_disk, hC_disk_pos, hT_disk_gt, ?_⟩
  intro T₀ Δ_M α hT₀ hRH hHG hΔ hα_lo hα_hi B hB_E hsep
  have hT_har_le : T_har ≤ T₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT₀
  have hT_far_le : T_far ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT₀
  have hT_bdy_le : T_bdy ≤ T₀ := le_trans (le_max_right _ _) hT₀
  have hT_ee : Real.exp (Real.exp 1) < T₀ := lt_of_lt_of_le hT_disk_gt hT₀
  have hT₀_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT_ee
  have hT₀_ge2 : 2 ≤ T₀ := by
    have : (2 : ℝ) < Real.exp (Real.exp 1) := by
      have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      linarith [Real.add_one_le_exp (Real.exp 1)]
    linarith
  have hlogT_gt_e : Real.exp 1 < Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT_ee
  have hlogT_pos : 0 < Real.log T₀ := lt_trans (Real.exp_pos 1) hlogT_gt_e
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  set B_int := B.filter (fun t => T₀ + α / 2 ≤ t ∧ t ≤ 2 * T₀ - α / 2)
  set B_bdy := B.filter (fun t => ¬(T₀ + α / 2 ≤ t ∧ t ≤ 2 * T₀ - α / 2))
  have hsplit : ∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) =
      (∑ t ∈ B_int, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) +
      (∑ t ∈ B_bdy, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not B _ _).symm
  have hI2_half : I_neg 2 (1 / 2) T₀ ≤ C₂ * 16 := by
    have hlo : (1 / 2 : ℝ) / Real.log T₀ ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogT_pos]; linarith [Real.exp_one_gt_d9]
    have h := hC₂_spec.2 T₀ (1 / 2) hT_har_le hRH hHG hlo le_rfl
    have hmin_le : min (Real.log T₀) (1 / (1 / 2 : ℝ)) ≤ 2 := by
      calc min (Real.log T₀) (1 / (1 / 2 : ℝ)) ≤ 1 / (1 / 2 : ℝ) := min_le_right _ _
        _ = 2 := by norm_num
    have hmin_nn : 0 ≤ min (Real.log T₀) (1 / (1 / 2 : ℝ)) := le_min hlogT_pos.le (by norm_num)
    have hpow : (min (Real.log T₀) (1 / (1 / 2 : ℝ))) ^ ((2 : ℝ) ^ 2) ≤ 16 := by
      calc (min (Real.log T₀) (1 / (1 / 2 : ℝ))) ^ ((2 : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 2) := Real.rpow_le_rpow hmin_nn hmin_le (by norm_num)
        _ = 16 := by norm_num
    exact h.trans (mul_le_mul_of_nonneg_left hpow hC₂_spec.1.le)
  have hI1_pt : ∀ σ ∈ Set.Icc (α / 2) (3 * α / 2), I_neg 1 σ T₀ ≤ M₁ / α := by
    intro σ hσ
    by_cases hσ_half : σ ≤ 1 / 2
    · have hlo : (1 / 2 : ℝ) / Real.log T₀ ≤ σ := by
        have : (1 / 2 : ℝ) / Real.log T₀ = (1 / Real.log T₀) / 2 := by ring
        linarith [hσ.1, hα_lo]
      have h := hC₁_spec.2 T₀ σ hT_har_le hRH hHG hlo hσ_half
      have hmin_le : min (Real.log T₀) (1 / σ) ≤ 2 / α := by
        calc min (Real.log T₀) (1 / σ) ≤ 1 / σ := min_le_right _ _
          _ ≤ 1 / (α / 2) := one_div_le_one_div_of_le (by positivity) hσ.1
          _ = 2 / α := by ring
      have h1 : C₁ * (min (Real.log T₀) (1 / σ)) ^ ((1 : ℝ) ^ 2) ≤ (2 * C₁) / α := by
        rw [one_pow, Real.rpow_one]
        calc C₁ * min (Real.log T₀) (1 / σ) ≤ C₁ * (2 / α) := mul_le_mul_of_nonneg_left hmin_le hC₁_spec.1.le
          _ = (2 * C₁) / α := by ring
      exact (h.trans h1).trans (div_le_div_of_nonneg_right (le_max_left _ _) hα_pos.le)
    · have hσ_ge : 1 / 2 ≤ σ := le_of_not_ge hσ_half
      have hσ_hi : σ ≤ 3 / 4 := by linarith [hσ.2, hα_hi]
      have h := hR2.2.2 hT_far_le hRH hσ_ge hσ_hi le_rfl (by norm_num)
      have hCR : 1 + max (Real.exp 6 * I_neg 2 (1 / 2) T₀) C_far ≤ C_R := by
        dsimp only [C_R]
        have := mul_le_mul_of_nonneg_left hI2_half (Real.exp_pos 6).le
        exact add_le_add le_rfl (max_le_max_right C_far this)
      have h1le : C_R ≤ C_R / α := by
        rw [le_div_iff₀ hα_pos]; nlinarith
      exact (h.trans (hCR.trans h1le)).trans (div_le_div_of_nonneg_right (le_max_right _ _) hα_pos.le)
  have hint_I1 : ∫ σ in (α / 2)..(3 * α / 2), I_neg 1 σ T₀ ≤ M₁ := by
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_I_neg hRH hT₀_ge2 hα_pos) (intervalIntegrable_const (μ := volume)) hI1_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have heq : (3 * α / 2 - α / 2) * (M₁ / α) = M₁ := by field_simp [hα_pos.ne']; ring
    rwa [heq] at hmono
  have hint_sum : (1 / T₀) * ∑ t ∈ B_int,
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
      (4 * M₁ / Real.pi) * max (1 / α ^ 2) (2 / (α * Δ_M)) := by
    have hd := disk_sum_bound_interior_I_neg hRH hT₀_ge2 hΔ hα_pos
      (fun t ht => (Finset.mem_filter.mp ht).2)
      (fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
    have hfac : (4 / (Real.pi * α ^ 2)) * max 1 (2 * α / Δ_M) =
        (4 / Real.pi) * max (1 / α ^ 2) (2 / (α * Δ_M)) := by
      have h1 : (4 / (Real.pi * α ^ 2)) = (4 / Real.pi) * (1 / α ^ 2) := by ring
      rw [h1, mul_assoc, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 1 / α ^ 2)]
      congr 2
      · ring
      · field_simp [hα_pos.ne', hΔ.ne']
    have hstep := hd.trans (mul_le_mul_of_nonneg_left hint_I1 (by positivity))
    rw [hfac] at hstep
    linarith [show (4 / Real.pi) * max (1 / α ^ 2) (2 / (α * Δ_M)) * M₁ =
      (4 * M₁ / Real.pi) * max (1 / α ^ 2) (2 / (α * Δ_M)) by ring]
  have hbdy_sum : (1 / T₀) * ∑ t ∈ B_bdy,
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
      3 * max (1 / α ^ 2) (2 / (α * Δ_M)) := by
    have hpt_bdy : ∀ t ∈ B_bdy,
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤ T₀ ^ (1 / 4 : ℝ) :=
      fun t ht => hBdy_spec.2 hT_bdy_le hRH hHG (hB_E t (Finset.mem_filter.mp ht).1) hα_pos.le hα_hi
    have hcard := boundary_card_le hΔ hα_pos (fun t ht => ⟨(hB_E t ht).1, (hB_E t ht).2.1⟩) hsep
    have h3max : α / Δ_M + 2 ≤ 3 * max (1 / α ^ 2) (2 / (α * Δ_M)) := by
      have h1 : (1 : ℝ) ≤ 1 / α ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
      have h2 : α / Δ_M ≤ 2 / (α * Δ_M) := by
        rw [div_le_div_iff₀ hΔ (by positivity)]
        have hα2 : α * α ≤ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hα2 hΔ.le]
      linarith [le_max_left (1 / α ^ 2) (2 / (α * Δ_M)), le_max_right (1 / α ^ 2) (2 / (α * Δ_M))]
    have hT_pow : (1 / T₀) * T₀ ^ (1 / 4 : ℝ) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hT₀_pos, mul_one]
      calc T₀ ^ (1 / 4 : ℝ) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = T₀ := Real.rpow_one T₀
    calc (1 / T₀) * ∑ t ∈ B_bdy, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)
        ≤ (1 / T₀) * ((B_bdy.card : ℝ) * T₀ ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum hpt_bdy).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      _ = (B_bdy.card : ℝ) * ((1 / T₀) * T₀ ^ (1 / 4 : ℝ)) := by ring
      _ ≤ (B_bdy.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hT_pow (Nat.cast_nonneg _)
      _ = (B_bdy.card : ℝ) := mul_one _
      _ ≤ 3 * max (1 / α ^ 2) (2 / (α * Δ_M)) := hcard.trans h3max
  rw [hsplit, mul_add]
  dsimp only [C_disk]
  linarith

/-! ## 2. Loss-`#2` Cap Theorems (`o(1)` Decay as `T₀ → ∞`) -/

/-- **Loss-`#2` Cap for Fixed `λ > 0` (`Δ_M = (log T₀)^λ`, from Track-3B `I_neg` Moment Bound):**
Directly from the Track-3B `I_neg` bound (`hardgap_harper_I_neg_bound`), for every
fixed `λ > 0` and `ε > 0`, the integrated adversarial Loss-`#2` boundary energy is `< ε` for all
sufficiently large `T₀`. -/
theorem subharmonic_disk_loss2_cap_of_I_neg {δ_gap T_har lam ε : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hT_har : Real.exp (Real.exp 1) < T_har)
    (hlam : 0 < lam) (hε : 0 < ε)
    (hI_neg : ∀ k c : ℝ, 0 < k → 0 < c →
      ∃ C_k : ℝ, 0 < C_k ∧
        ∀ T₀ α : ℝ, T_har ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
          c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
          I_neg k α T₀ ≤ C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) :
    ∃ T_ε : ℝ, Real.exp (Real.exp 1) < T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → (Real.log T₀) ^ lam ≤ |t₁ - t₂|) →
          loss2BoundaryEnergy B T₀ < ε := by
  have ⟨hp1, hp2⟩ := diskHolderP_mem hlam
  obtain ⟨C_p, hC_p, hIp⟩ := hI_neg (diskHolderP lam) (1 / 2) (by linarith) (by norm_num)
  obtain ⟨C_2, hC_2, hI2⟩ := hI_neg 2 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C_far, T_far, hC_far, _, hRight⟩ := I_neg_rpow_right_strip_le
  obtain ⟨T_bdy, _, hBdy⟩ := zeta_inv_sq_le_rpow_quarter_on_E_gap hδ0 hδ_half
  set C_R : ℝ := 1 + max (Real.exp 6 * (C_2 * 16)) C_far
  have hC_R_pos : 0 < C_R := by dsimp only [C_R]; linarith [le_max_right (Real.exp 6 * (C_2 * 16)) C_far]
  set A₁ : ℝ := 2 * Real.sqrt (1 + max (16 * C_p) C_R)
  obtain ⟨X₁, hX₁_gt, hX₁⟩ := rpow_neg_mul_log_lt (A := A₁) (c := diskDecayExp lam) (ε := ε / 2)
    (by dsimp only [A₁]; positivity) (diskDecayExp_pos hlam) (by linarith)
  obtain ⟨X₂, hX₂_gt, hX₂⟩ := rpow_neg_mul_log_lt (A := Real.sqrt 2) (c := 3 / 8) (ε := ε / 2)
    (by positivity) (by norm_num) (by linarith)
  set T_ε : ℝ := max (max (max T_har T_far) T_bdy) (max (Real.exp X₁) X₂)
  have hT_ε_gt : Real.exp (Real.exp 1) < T_ε :=
    lt_of_lt_of_le hT_har (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨T_ε, hT_ε_gt, fun {T₀} hT₀ hRH hHG B hB_E hsep => ?_⟩
  have hT_har_le : T_har ≤ T₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hT₀
  have hT_far_le : T_far ≤ T₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hT₀
  have hT_bdy_le : T_bdy ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT₀
  have hT_X1 : Real.exp X₁ ≤ T₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT₀
  have hT_X2 : X₂ ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT₀
  have hTee : Real.exp (Real.exp 1) < T₀ := lt_of_lt_of_le hT_ε_gt hT₀
  have hlogT_ge_X1 : X₁ ≤ Real.log T₀ := by
    rw [← Real.log_exp X₁]; exact Real.log_le_log (Real.exp_pos _) hT_X1
  have hlogT_pos : 0 < Real.log T₀ := lt_of_lt_of_le (lt_trans (Real.exp_pos 1) hX₁_gt) hlogT_ge_X1
  have hI2_half : I_neg 2 (1 / 2) T₀ ≤ C_2 * 16 := by
    have hlo : (1 / 2 : ℝ) / Real.log T₀ ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogT_pos]; linarith [Real.exp_one_gt_d9, hX₁_gt, hlogT_ge_X1]
    have h := hI2 T₀ (1 / 2) hT_har_le hRH hHG hlo le_rfl
    have hmin_le : min (Real.log T₀) (1 / (1 / 2 : ℝ)) ≤ 2 := by
      calc min (Real.log T₀) (1 / (1 / 2 : ℝ)) ≤ 1 / (1 / 2 : ℝ) := min_le_right _ _
        _ = 2 := by norm_num
    have hpow : (min (Real.log T₀) (1 / (1 / 2 : ℝ))) ^ ((2 : ℝ) ^ 2) ≤ 16 := by
      calc (min (Real.log T₀) (1 / (1 / 2 : ℝ))) ^ ((2 : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 2) := Real.rpow_le_rpow (le_min hlogT_pos.le (by norm_num)) hmin_le (by norm_num)
        _ = 16 := by norm_num
    exact h.trans (mul_le_mul_of_nonneg_left hpow hC_2.le)
  have hT₀_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hTee
  have henergy := disjoint_loss2_energy_le hRH hTee hlam hC_p hC_R_pos
    (fun σ hlo hhi => hIp T₀ σ hT_har_le hRH hHG hlo hhi)
    (fun σ hlo hhi => (hRight hT_far_le hRH hlo hhi hp1.le hp2).trans (by
      dsimp only [C_R]
      exact add_le_add le_rfl (max_le_max_right C_far (mul_le_mul_of_nonneg_left hI2_half (Real.exp_pos 6).le))))
    (fun t ht α hα0 hα2 => hBdy hT_bdy_le hRH hHG ht hα0 hα2) hB_E hsep
  have h1 : A₁ * (Real.log T₀) ^ (-diskDecayExp lam) * Real.log (Real.log T₀) < ε / 2 :=
    hX₁ (Real.log T₀) hlogT_ge_X1
  have h2 : Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) * Real.log (Real.log T₀) < ε / 2 := by
    have hll : Real.log (Real.log T₀) ≤ Real.log T₀ := by linarith [Real.log_le_sub_one_of_pos hlogT_pos]
    have hstep : Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) * Real.log (Real.log T₀) ≤
        Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) * Real.log T₀ :=
      mul_le_mul_of_nonneg_left hll (by positivity)
    exact lt_of_le_of_lt hstep (hX₂ T₀ hT_X2)
  dsimp only [A₁] at h1
  linarith [henergy, show (2 * Real.sqrt (1 + max (16 * C_p) C_R) * (Real.log T₀) ^ (-diskDecayExp lam) +
    Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ))) * Real.log (Real.log T₀) =
    2 * Real.sqrt (1 + max (16 * C_p) C_R) * (Real.log T₀) ^ (-diskDecayExp lam) * Real.log (Real.log T₀) +
    Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) * Real.log (Real.log T₀) by ring]

/-- Helper for the uniform Theorem-4.1 main-term bound `A₁ * (log T₀)^(-diskDecayExp lam) * L₂ < ε/2`. -/
private lemma uniform_main_term_lt {T₀ A₁ ε lam : ℝ}
    (hA₁_pos : 0 < A₁) (hε : 0 < ε) (hlogT_gt_e : Real.exp 1 < Real.log T₀)
    (hL2_gt_e : Real.exp 1 < Real.log (Real.log T₀))
    (hL2_big_in : (2 * A₁ / ε) ^ (25 / 7 : ℝ) < Real.log (Real.log T₀))
    (hhi : A₁ * (Real.log T₀) ^ (-(1 / 12 : ℝ)) * Real.log (Real.log T₀) < ε / 2)
    (hlam_ge : 4 * Real.sqrt (Real.log (Real.log T₀) * Real.log (Real.log (Real.log T₀))) /
      Real.log (Real.log T₀) ≤ lam) :
    A₁ * (Real.log T₀) ^ (-diskDecayExp lam) * Real.log (Real.log T₀) < ε / 2 := by
  set L₂ : ℝ := Real.log (Real.log T₀)
  set L₃ : ℝ := Real.log L₂
  have hlogT_pos : 0 < Real.log T₀ := lt_trans (Real.exp_pos 1) hlogT_gt_e
  have hlogT_gt1 : 1 < Real.log T₀ := lt_trans (Real.one_lt_exp_iff.mpr one_pos) hlogT_gt_e
  have hL₂_pos : 0 < L₂ := lt_trans (Real.exp_pos 1) hL2_gt_e
  have hL₃_pos : 0 < L₃ := by
    have : 1 < L₃ := by dsimp only [L₃]; rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hL2_gt_e
    linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  by_cases hlam1 : lam ≤ 1
  · have hsqrt_le : Real.sqrt (1 + lam) ≤ 3 / 2 := by
      have h94 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h94]; exact Real.sqrt_le_sqrt (by linarith)
    have hden_pos : 0 < Real.sqrt (1 + lam) + 1 := by positivity
    have hrat : Real.sqrt (1 + lam) - 1 = lam / (Real.sqrt (1 + lam) + 1) := by
      rw [eq_div_iff hden_pos.ne']
      have hsq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + lam)
      nlinarith
    have hge_lam : lam / (5 / 2 : ℝ) ≤ Real.sqrt (1 + lam) - 1 := by
      rw [hrat]; exact div_le_div_of_nonneg_left hlam_pos.le hden_pos (by linarith)
    have hdecay_ge : (32 / 25 : ℝ) * (L₃ / L₂) ≤ diskDecayExp lam := by
      unfold diskDecayExp
      have hlam3 : lam ≤ 3 := by linarith
      simp only [hlam3, ↓reduceIte]
      have hsq1 := pow_le_pow_left₀ (by positivity) hge_lam 2
      have hsq2 := pow_le_pow_left₀ (by positivity) hlam_ge 2
      have hlam2 : 16 * (L₃ / L₂) ≤ lam ^ 2 := by
        have hrew : (4 * Real.sqrt (L₂ * L₃) / L₂) ^ 2 = 16 * (L₃ / L₂) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hL₂_pos.ne']; ring
        rwa [hrew] at hsq2
      rw [div_pow] at hsq1
      nlinarith
    have hpow_le : (Real.log T₀) ^ (-diskDecayExp lam) ≤ L₂ ^ (-(32 / 25 : ℝ)) := by
      have hL2_eq : L₂ ^ (-(32 / 25 : ℝ)) = (Real.log T₀) ^ (-((32 / 25 : ℝ) * (L₃ / L₂))) := by
        rw [Real.rpow_def_of_pos hL₂_pos, Real.rpow_def_of_pos hlogT_pos]
        congr 1
        have hL2_ne : Real.log (Real.log T₀) ≠ 0 := hL₂_pos.ne'
        dsimp only [L₂, L₃]; field_simp [hL2_ne]
      rw [hL2_eq]
      exact Real.rpow_le_rpow_of_exponent_le hlogT_gt1.le (by linarith)
    have hL2_pow : L₂ ^ (-(32 / 25 : ℝ)) * L₂ = (L₂ ^ (7 / 25 : ℝ))⁻¹ := by
      calc L₂ ^ (-(32 / 25 : ℝ)) * L₂
          = L₂ ^ (-(32 / 25 : ℝ)) * L₂ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L₂ ^ (-(32 / 25 : ℝ) + 1) := (Real.rpow_add hL₂_pos _ _).symm
        _ = L₂ ^ (-(7 / 25 : ℝ)) := by norm_num
        _ = (L₂ ^ (7 / 25 : ℝ))⁻¹ := Real.rpow_neg hL₂_pos.le _
    have hL2_big : 2 * A₁ / ε < L₂ ^ (7 / 25 : ℝ) := by
      have hr := Real.rpow_lt_rpow (by positivity) hL2_big_in (by norm_num : (0 : ℝ) < 7 / 25)
      rw [← Real.rpow_mul (by positivity), show (25 / 7 : ℝ) * (7 / 25 : ℝ) = 1 by norm_num,
          Real.rpow_one] at hr
      exact hr
    calc A₁ * (Real.log T₀) ^ (-diskDecayExp lam) * L₂
        ≤ A₁ * (L₂ ^ (-(32 / 25 : ℝ)) * L₂) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hL₂_pos.le) hA₁_pos.le
      _ = A₁ * (L₂ ^ (7 / 25 : ℝ))⁻¹ := by rw [hL2_pow]
      _ < A₁ * (2 * A₁ / ε)⁻¹ := mul_lt_mul_of_pos_left (inv_strictAnti₀ (by positivity) hL2_big) hA₁_pos
      _ = ε / 2 := by field_simp [hA₁_pos.ne', hε.ne']
  · have hlam_gt1 : 1 < lam := lt_of_not_ge hlam1
    have hdecay_ge : (1 / 12 : ℝ) ≤ diskDecayExp lam := by
      unfold diskDecayExp
      split_ifs with h3
      · have h2 : (141 / 100 : ℝ) ≤ Real.sqrt (1 + lam) := by
          have h1 : (141 / 100 : ℝ) = Real.sqrt (19881 / 10000 : ℝ) := by
            rw [show (19881 / 10000 : ℝ) = (141 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h1]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
      · linarith [not_le.mp h3]
    have hpow_le : (Real.log T₀) ^ (-diskDecayExp lam) ≤ (Real.log T₀) ^ (-(1 / 12 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hlogT_gt1.le (by linarith)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le hA₁_pos.le) hL₂_pos.le) hhi

/-- **Full Theorem-4.1 Loss-`#2` Cap down to `M ≥ (log T₀) exp(4 √(log₂ T₀ log₃ T₀))`:**
Given the `[1, 2]`-uniform Harper bound (`K(p, δ_gap) = O_{δ_gap}(1)` on `p ∈ [1, 2]`, matching
`S01` §4.1), for every `ε > 0` there exists `T_ε > exp(exp(exp 1))` such that for ALL `T₀ ≥ T_ε`,
ALL `M ≥ (log T₀) * exp(4 * √(log₂ T₀ * log₃ T₀))` (so `Δ_M = M / log T₀ = (log T₀)^λ` with
`λ ≥ 4 √(log₂ T₀ log₃ T₀) / log₂ T₀`), and ANY `Δ_M`-separated `B ⊆ E_gap δ_gap T₀`:
`loss2BoundaryEnergy B T₀ < ε`. -/
theorem subharmonic_disk_loss2_cap_uniform_of_I_neg {δ_gap T_har C_unif ε : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (_hT_har : Real.exp (Real.exp 1) < T_har) (hC_unif : 0 < C_unif) (hε : 0 < ε)
    (hI_unif : ∀ k ∈ Set.Icc (1 : ℝ) 2, ∀ T₀ α : ℝ, T_har ≤ T₀ →
      RiemannHypothesis → HardGap δ_gap T₀ → (1 / 2 : ℝ) / Real.log T₀ ≤ α → α ≤ 1 / 2 →
      I_neg k α T₀ ≤ C_unif * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) :
    ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 1)) < T_ε ∧
      ∀ {T₀ M : ℝ}, T_ε ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        Real.log T₀ * Real.exp (4 * Real.sqrt (Real.log (Real.log T₀) * Real.log (Real.log (Real.log T₀)))) ≤ M →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → M / Real.log T₀ ≤ |t₁ - t₂|) →
          loss2BoundaryEnergy B T₀ < ε := by
  obtain ⟨C_far, T_far, hC_far, _, hRight⟩ := I_neg_rpow_right_strip_le
  obtain ⟨T_bdy, _, hBdy⟩ := zeta_inv_sq_le_rpow_quarter_on_E_gap hδ0 hδ_half
  set C_R : ℝ := 1 + max (Real.exp 6 * (C_unif * 16)) C_far
  have hC_R_pos : 0 < C_R := by dsimp only [C_R]; linarith [le_max_right (Real.exp 6 * (C_unif * 16)) C_far]
  set A₁ : ℝ := 2 * Real.sqrt (1 + max (16 * C_unif) C_R)
  have hA₁_pos : 0 < A₁ := by dsimp only [A₁]; positivity
  obtain ⟨X_hi, hX_hi_gt, hX_hi⟩ := rpow_neg_mul_log_lt (A := A₁) (c := 1 / 12) (ε := ε / 2)
    hA₁_pos (by norm_num) (by linarith)
  obtain ⟨X₂, hX₂_gt, hX₂⟩ := rpow_neg_mul_log_lt (A := Real.sqrt 2) (c := 3 / 8) (ε := ε / 2)
    (by positivity) (by norm_num) (by linarith)
  set L₂_min : ℝ := max (Real.exp 1) ((2 * A₁ / ε) ^ (25 / 7 : ℝ)) + 1
  set T_ε : ℝ := max (max (max T_har T_far) T_bdy)
    (max (Real.exp (Real.exp L₂_min)) (max (Real.exp X_hi) X₂))
  have hT_ε_gt : Real.exp (Real.exp (Real.exp 1)) < T_ε := by
    have h1 : Real.exp 1 < L₂_min := by
      dsimp only [L₂_min]; linarith [le_max_left (Real.exp 1) ((2 * A₁ / ε) ^ (25 / 7 : ℝ))]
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
  have hT₀_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hTee
  have hlogT_ge_Xhi : X_hi ≤ Real.log T₀ := by
    rw [← Real.log_exp X_hi]; exact Real.log_le_log (Real.exp_pos _) hT_Xhi
  have hlogT_gt_e : Real.exp 1 < Real.log T₀ := lt_of_lt_of_le hX_hi_gt hlogT_ge_Xhi
  have hlogT_pos : 0 < Real.log T₀ := lt_trans (Real.exp_pos 1) hlogT_gt_e
  have hlog2_ge : L₂_min ≤ Real.log (Real.log T₀) := by
    have h1 : Real.exp L₂_min ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp L₂_min)]; exact Real.log_le_log (Real.exp_pos _) hT_L2
    rw [← Real.log_exp L₂_min]; exact Real.log_le_log (Real.exp_pos _) h1
  set L₂ : ℝ := Real.log (Real.log T₀)
  set L₃ : ℝ := Real.log L₂
  have hL₂_gt_e : Real.exp 1 < L₂ := lt_of_lt_of_le (by
    dsimp only [L₂_min]; linarith [le_max_left (Real.exp 1) ((2 * A₁ / ε) ^ (25 / 7 : ℝ))]) hlog2_ge
  have hL₂_pos : 0 < L₂ := lt_trans (Real.exp_pos 1) hL₂_gt_e
  have hL₃_pos : 0 < L₃ := by
    have : 1 < L₃ := by dsimp only [L₃]; rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hL₂_gt_e
    linarith
  have hΔ_ge : Real.exp (4 * Real.sqrt (L₂ * L₃)) ≤ M / Real.log T₀ := (le_div_iff₀ hlogT_pos).mpr (by linarith)
  have hΔ_pos : 0 < M / Real.log T₀ := lt_of_lt_of_le (Real.exp_pos _) hΔ_ge
  set lam : ℝ := Real.log (M / Real.log T₀) / L₂
  have hlam_ge : 4 * Real.sqrt (L₂ * L₃) / L₂ ≤ lam := by
    dsimp only [lam]
    refine div_le_div_of_nonneg_right ?_ hL₂_pos.le
    rw [← Real.log_exp (4 * Real.sqrt (L₂ * L₃))]
    exact Real.log_le_log (Real.exp_pos _) hΔ_ge
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have hpow_eq : (Real.log T₀) ^ lam = M / Real.log T₀ := by
    rw [Real.rpow_def_of_pos hlogT_pos]
    dsimp only [lam, L₂]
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
  have hL2_big_in : (2 * A₁ / ε) ^ (25 / 7 : ℝ) < L₂ := lt_of_lt_of_le (by
    dsimp only [L₂_min]; linarith [le_max_right (Real.exp 1) ((2 * A₁ / ε) ^ (25 / 7 : ℝ))]) hlog2_ge
  have h1 := uniform_main_term_lt hA₁_pos hε hlogT_gt_e hL₂_gt_e hL2_big_in
    (hX_hi (Real.log T₀) hlogT_ge_Xhi) hlam_ge
  have h2 : Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) * L₂ < ε / 2 := by
    have hll : L₂ ≤ Real.log T₀ := by dsimp only [L₂]; linarith [Real.log_le_sub_one_of_pos hlogT_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hll (by positivity)) (hX₂ T₀ hT_X2)
  dsimp only [A₁, L₂] at h1 h2
  linarith [henergy, show (2 * Real.sqrt (1 + max (16 * C_unif) C_R) * (Real.log T₀) ^ (-diskDecayExp lam) +
    Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ))) * Real.log (Real.log T₀) =
    2 * Real.sqrt (1 + max (16 * C_unif) C_R) * (Real.log T₀) ^ (-diskDecayExp lam) * Real.log (Real.log T₀) +
    Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) * Real.log (Real.log T₀) by ring]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `subharmonic_disk_adversarial_bound_of_I_neg` instantiates cleanly
at `δ_gap = 1 / 2`. -/
example {T_har : ℝ} (hT_har : Real.exp (Real.exp 1) < T_har)
    (hI_neg : ∀ k c : ℝ, 0 < k → 0 < c →
      ∃ C_k : ℝ, 0 < C_k ∧
        ∀ T₀ α : ℝ, T_har ≤ T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
          c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
          I_neg k α T₀ ≤ C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) :
    ∃ C_disk T_disk : ℝ, 0 < C_disk ∧ Real.exp (Real.exp 1) < T_disk ∧
      ∀ T₀ Δ_M α : ℝ, T_disk ≤ T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
        0 < Δ_M → 1 / Real.log T₀ ≤ α → α ≤ 1 / 2 →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap (1 / 2) T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (1 / T₀) * (∑ t ∈ B,
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
            C_disk * max (1 / α ^ 2) (2 / (α * Δ_M)) :=
  subharmonic_disk_adversarial_bound_of_I_neg (by norm_num) le_rfl hT_har hI_neg

end HardGapBarrier1.SubharmonicDisk
