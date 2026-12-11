/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Last

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 Domination Helpers (`T3D_MR_Prop1Dom`)

Pure real domination inequalities proving that `u₀` and the gap chain `mrU` dominate:
- `first_dom_of_K0`: the `j = 0` prefactor in `first_interval_decay`
- `step_dom_of_K0`: the `j → j + 1` gap and prefactor in `step_decay_of_exp_dom`
- `interior_interval_err_bound`: the interior interval error sum
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real

/-- Helper: `mrG α_max (j + 1) / 2 ≤ mrG α_max j`. -/
lemma mrG_ge_half_succ {α_max : ℝ} (hα : 0 < α_max) (j : ℕ) :
    mrG α_max (j + 1) / 2 ≤ mrG α_max j := by
  unfold mrG
  rw [div_div, div_le_div_iff₀ (by positivity) hα]
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hcast1 : ((j + 1 + 3 : ℕ) : ℝ) = (j : ℝ) + 4 := by push_cast; ring
  have hcast2 : ((j + 3 : ℕ) : ℝ) = (j : ℝ) + 3 := by push_cast; ring
  rw [hcast1, hcast2]
  have hsq : ((j : ℝ) + 4) ^ 2 ≤ 2 * ((j : ℝ) + 3) ^ 2 := by nlinarith
  nlinarith

/-- Helper: `((j + 3 : ℕ) : ℝ) ^ 2 / α_max = mrG α_max j / 100`. -/
lemma sq_div_alpha_eq_mrG_div {α_max : ℝ} (j : ℕ) :
    ((j + 3 : ℕ) : ℝ) ^ 2 / α_max = mrG α_max j / 100 := by
  unfold mrG; ring

/-- Opaque scale constant `K₀` dominating all fixed parameters in Proposition 1. -/
noncomputable def mrK0 (C_step C₁ C₁₂ C_sub B_last α_max ε₀ : ℝ) (Δ_last : ℕ) : ℝ :=
  (1000000000000 : ℝ) * (C_step + C₁ + C₁₂ + C_sub + 1) ^ 4 * (B_last + 1) ^ 8 *
    ((Δ_last : ℝ) + 1) ^ 4 * (1 / α_max + 1) ^ 8 * (1 / ε₀ + 1) ^ 4

/-- Abstract algebraic helper (true variables `A B D E F` prevent `ring` from expanding sums). -/
private lemma thirty_six_alg {C₁₂ ε₀ A B D E F : ℝ}
    (hC₁₂ : 0 < C₁₂) (hε₀ : 0 < ε₀) (hCA : C₁₂ ≤ A) (hEF : 1 / ε₀ ≤ F)
    (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (hD1 : 1 ≤ D) (hE1 : 1 ≤ E) (hF1 : 1 ≤ F) :
    36 * C₁₂ / ε₀ ≤ (1000000000000 : ℝ) * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 := by
  have hC4 : C₁₂ ≤ A ^ 4 := hCA.trans (le_self_pow₀ hA1 (by norm_num))
  have hF4 : 1 / ε₀ ≤ F ^ 4 := hEF.trans (le_self_pow₀ hF1 (by norm_num))
  have hpB : (1 : ℝ) ≤ B ^ 8 := one_le_pow₀ hB1
  have hpD : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ hD1
  have hpE : (1 : ℝ) ≤ E ^ 8 := one_le_pow₀ hE1
  rw [show 36 * C₁₂ / ε₀ = 36 * C₁₂ * 1 * 1 * 1 * (1 / ε₀) by ring]
  have h36 : (36 : ℝ) ≤ 1000000000000 := by norm_num
  gcongr

/-- Helper: `K₀` dominates `36 * C₁₂ / ε₀`. -/
lemma thirty_six_C_div_eps_le_K0 {C_step C₁ C₁₂ C_sub B_last α_max ε₀ : ℝ} {Δ_last : ℕ}
    (hCstep : 0 < C_step) (hC₁ : 0 < C₁) (hC₁₂ : 0 < C₁₂) (hCsub : 0 < C_sub)
    (hBlast : 1 ≤ B_last) (hα : 0 < α_max) (hε₀ : 0 < ε₀) :
    36 * C₁₂ / ε₀ ≤ mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last := by
  exact thirty_six_alg hC₁₂ hε₀
    (by linarith only [hCstep, hC₁, hC₁₂, hCsub]) (by linarith only [one_div_pos.mpr hε₀])
    (by linarith only [hCstep, hC₁, hC₁₂, hCsub]) (by linarith only [hBlast])
    (by linarith only [Nat.cast_nonneg (α := ℝ) Δ_last]) (by linarith only [one_div_pos.mpr hα])
    (by linarith only [one_div_pos.mpr hε₀])

/-- Abstract algebraic helper for `first_dom_of_K0` (with opaque `A B D E F`). -/
private lemma first_dom_alg {C₁ B_last α_max ε₀ u₀ Δ₀ A B D E F : ℝ}
    (hC₁ : 0 < C₁) (hBlast : 1 ≤ B_last) (hα : 0 < α_max) (hε₀ : 0 < ε₀) (hΔ₀_nn : 0 ≤ Δ₀)
    (hCA : C₁ ≤ A) (hBB : B_last ≤ B) (hαE : 1 / α_max ≤ E) (hεF : 1 / ε₀ ≤ F)
    (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (hD1 : 1 ≤ D) (hE1 : 1 ≤ E) (hF1 : 1 ≤ F)
    (hΔ₀ : Δ₀ ≤ 200 * A * D * F)
    (hu₀ : (1000000000000 : ℝ) * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 ≤ u₀) :
    48 * C₁ * Δ₀ ^ 2 * B_last ^ 2 * (4 / (α_max / 2)) ^ 2 + 1 / ε₀ ≤
      (5 / 4 : ℝ) * (α_max / 2) * u₀ := by
  have hE3 : (1 / α_max) ^ 3 ≤ E ^ 8 :=
    (pow_le_pow_left₀ (by positivity) hαE 3).trans (pow_le_pow_right₀ hE1 (by norm_num))
  have hE1_8 : 1 / α_max ≤ E ^ 8 := hαE.trans (le_self_pow₀ hE1 (by norm_num))
  have hA3 : C₁ * A ^ 2 ≤ A ^ 4 := by
    calc C₁ * A ^ 2 ≤ A * A ^ 2 := mul_le_mul_of_nonneg_right hCA (sq_nonneg A)
      _ = A ^ 3 := by ring
      _ ≤ A ^ 4 := pow_le_pow_right₀ hA1 (by norm_num)
  have hD2 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD1 (by norm_num)
  have hB2 : B_last ^ 2 ≤ B ^ 8 :=
    (pow_le_pow_left₀ (by linarith) hBB 2).trans (pow_le_pow_right₀ hB1 (by norm_num))
  have hF2 : F ^ 2 ≤ F ^ 4 := pow_le_pow_right₀ hF1 (by norm_num)
  have hF1_4 : 1 / ε₀ ≤ F ^ 4 := hεF.trans (le_self_pow₀ hF1 (by norm_num))
  have hΔsq : Δ₀ ^ 2 ≤ 40000 * A ^ 2 * D ^ 2 * F ^ 2 := by
    calc Δ₀ ^ 2 ≤ (200 * A * D * F) ^ 2 := pow_le_pow_left₀ hΔ₀_nn hΔ₀ 2
      _ = 40000 * A ^ 2 * D ^ 2 * F ^ 2 := by ring
  have hS_nn : 0 ≤ A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 := by positivity
  have hPartA : 48 * C₁ * Δ₀ ^ 2 * B_last ^ 2 * (4 / (α_max / 2)) ^ 2 / ((5 / 4 : ℝ) * (α_max / 2)) ≤
      ((1000000000000 : ℝ) * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4) / 2 := by
    have hrew : 48 * C₁ * Δ₀ ^ 2 * B_last ^ 2 * (4 / (α_max / 2)) ^ 2 / ((5 / 4 : ℝ) * (α_max / 2)) =
        (48 * (512 / 5 : ℝ)) * C₁ * Δ₀ ^ 2 * B_last ^ 2 * (1 / α_max) ^ 3 := by
      field_simp [hα.ne']; ring
    rw [hrew]
    calc (48 * (512 / 5 : ℝ)) * C₁ * Δ₀ ^ 2 * B_last ^ 2 * (1 / α_max) ^ 3
        ≤ 5000 * C₁ * (40000 * A ^ 2 * D ^ 2 * F ^ 2) * B ^ 8 * E ^ 8 := by
          have h5000 : 48 * (512 / 5 : ℝ) ≤ 5000 := by norm_num
          gcongr
      _ = (200000000 : ℝ) * (C₁ * A ^ 2) * B ^ 8 * D ^ 2 * E ^ 8 * F ^ 2 := by ring
      _ ≤ (200000000 : ℝ) * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 := by gcongr
      _ = (200000000 : ℝ) * (A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4) := by ring
      _ ≤ ((1000000000000 : ℝ) / 2) * (A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4) :=
          mul_le_mul_of_nonneg_right (by norm_num) hS_nn
      _ = _ := by ring
  have hPartB : (1 / ε₀) / ((5 / 4 : ℝ) * (α_max / 2)) ≤
      ((1000000000000 : ℝ) * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4) / 2 := by
    have hrew : (1 / ε₀) / ((5 / 4 : ℝ) * (α_max / 2)) = (8 / 5 : ℝ) * 1 * 1 * 1 * (1 / α_max) * (1 / ε₀) := by
      field_simp [hα.ne', hε₀.ne']; ring
    rw [hrew]
    have hpA : (1 : ℝ) ≤ A ^ 4 := one_le_pow₀ hA1
    have hpB : (1 : ℝ) ≤ B ^ 8 := one_le_pow₀ hB1
    have hpD : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ hD1
    calc (8 / 5 : ℝ) * 1 * 1 * 1 * (1 / α_max) * (1 / ε₀)
        ≤ 2 * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 := by
          have h2 : (8 / 5 : ℝ) ≤ 2 := by norm_num
          gcongr
      _ = 2 * (A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4) := by ring
      _ ≤ ((1000000000000 : ℝ) / 2) * (A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4) :=
          mul_le_mul_of_nonneg_right (by norm_num) hS_nn
      _ = _ := by ring
  have hdiv : (48 * C₁ * Δ₀ ^ 2 * B_last ^ 2 * (4 / (α_max / 2)) ^ 2 + 1 / ε₀) /
      ((5 / 4 : ℝ) * (α_max / 2)) ≤ u₀ := by
    rw [add_div]; linarith only [hPartA, hPartB, hu₀]
  exact (div_le_iff₀' (by positivity)).mp hdiv

/-- First-interval domination: `48 C₁ Δ₀² B_last² (4 / (α_max/2))² + 1/ε₀ ≤ (5/4) (α_max/2) u₀`. -/
lemma first_dom_of_K0 {C_step C₁ C₁₂ C_sub B_last α_max ε₀ u₀ : ℝ} {Δ_last Δ₀ : ℕ}
    (hCstep : 0 < C_step) (hC₁ : 0 < C₁) (hC₁₂ : 0 < C₁₂) (hCsub : 0 < C_sub)
    (hBlast : 1 ≤ B_last) (hα : 0 < α_max) (hε₀ : 0 < ε₀)
    (hΔ₀ : (Δ₀ : ℝ) ≤ 200 * (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1))
    (hu₀ : mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last ≤ u₀) :
    48 * C₁ * ((Δ₀ : ℝ) ^ 2) * B_last ^ 2 * (4 / (α_max / 2)) ^ 2 + 1 / ε₀ ≤
      (5 / 4 : ℝ) * (α_max / 2) * u₀ := by
  exact first_dom_alg (A := C_step + C₁ + C₁₂ + C_sub + 1) (B := B_last + 1)
    (D := (Δ_last : ℝ) + 1) (E := 1 / α_max + 1) (F := 1 / ε₀ + 1)
    hC₁ hBlast hα hε₀ (Nat.cast_nonneg Δ₀)
    (by linarith only [hCstep, hC₁, hC₁₂, hCsub]) (by linarith only [hBlast])
    (by linarith only [one_div_pos.mpr hα]) (by linarith only [one_div_pos.mpr hε₀])
    (by linarith only [hCstep, hC₁, hC₁₂, hCsub]) (by linarith only [hBlast])
    (by linarith only [Nat.cast_nonneg (α := ℝ) Δ_last]) (by linarith only [one_div_pos.mpr hα])
    (by linarith only [one_div_pos.mpr hε₀]) hΔ₀ (by unfold mrK0 at hu₀; exact hu₀)

/-- Helper: the two gap inequalities `2 * v₁ ≤ (δ_α / 4) * u₂` and `3 * ⌊exp v₁⌋₊ ≤ ⌊exp u₂⌋₊`. -/
lemma step_dom_gaps {M₀ α_max u₀ u₁ v₁ u₂ δ_α : ℝ} {j : ℕ}
    (hM₀ : 60 ≤ M₀) (hα : 0 < α_max) (hα1 : α_max ≤ 1)
    (hu₁_eq : u₁ = mrU M₀ α_max u₀ j) (hv₁_eq : v₁ = mrV M₀ α_max u₀ j)
    (hu₂_lo : mrU M₀ α_max u₀ (j + 1) ≤ u₂)
    (hδ_lo : α_max / ((j + 3 : ℕ) : ℝ) ^ 2 ≤ δ_α)
    (hu₁_ge10 : 10 ≤ u₁) :
    2 * v₁ ≤ (δ_α / 4) * u₂ ∧ 3 * ⌊Real.exp v₁⌋₊ ≤ ⌊Real.exp u₂⌋₊ := by
  have hBj_ge1 : 1 ≤ mrB M₀ j := by linarith [mrB_ge_exp_sixty hM₀ j, Real.add_one_le_exp (60 : ℝ)]
  have hGj_ge1 : 1 ≤ mrG α_max j := by linarith only [mrG_ge_one hα hα1 j]
  have hδ_pos : 0 < δ_α := lt_of_lt_of_le (by positivity) hδ_lo
  have hu₁_ge : 10 ≤ mrU M₀ α_max u₀ j := hu₁_eq ▸ hu₁_ge10
  have hv₁_ge10 : 10 ≤ v₁ := by
    rw [hv₁_eq]; unfold mrV
    have hmul := mul_le_mul hBj_ge1 hu₁_ge (by norm_num) (by linarith)
    linarith only [hmul]
  have hv₁_pos : 0 < v₁ := by linarith only [hv₁_ge10]
  have hu₂_ge_Gv : mrG α_max j * v₁ ≤ u₂ := by
    refine le_trans ?_ hu₂_lo
    rw [hv₁_eq]; simp only [mrV, mrU]; ring_nf; exact le_rfl
  have hgap_v : 2 * v₁ ≤ (δ_α / 4) * u₂ := by
    have hprod : (25 : ℝ) ≤ (δ_α / 4) * mrG α_max j := by
      have h1 : (α_max / ((j + 3 : ℕ) : ℝ) ^ 2 / 4) * (100 * ((j + 3 : ℕ) : ℝ) ^ 2 / α_max) = 25 := by
        field_simp [hα.ne', (by positivity : ((j + 3 : ℕ) : ℝ) ≠ 0)]; ring
      calc (25 : ℝ) = (α_max / ((j + 3 : ℕ) : ℝ) ^ 2 / 4) * mrG α_max j := by unfold mrG; linarith
        _ ≤ (δ_α / 4) * mrG α_max j := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc 2 * v₁ ≤ 25 * v₁ := by linarith
      _ ≤ ((δ_α / 4) * mrG α_max j) * v₁ := mul_le_mul_of_nonneg_right hprod hv₁_pos.le
      _ = (δ_α / 4) * (mrG α_max j * v₁) := by ring
      _ ≤ (δ_α / 4) * u₂ := mul_le_mul_of_nonneg_left hu₂_ge_Gv (by linarith)
  have hgap_nat : 3 * ⌊Real.exp v₁⌋₊ ≤ ⌊Real.exp u₂⌋₊ := by
    have hG100 : 100 ≤ mrG α_max j := by
      unfold mrG; rw [le_div_iff₀ hα]
      have h3 : (3 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ j + 3)
      have h9 : (9 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) ^ 2 := by nlinarith only [h3]
      nlinarith only [hα, hα1, h9]
    have hu₂_ge : v₁ + 4 ≤ u₂ := by
      have hmul := mul_le_mul_of_nonneg_right hG100 hv₁_pos.le
      linarith only [hu₂_ge_Gv, hmul, hv₁_ge10]
    have hreal : (3 : ℝ) * (⌊Real.exp v₁⌋₊ : ℝ) ≤ (⌊Real.exp u₂⌋₊ : ℝ) := by
      have h1 : (⌊Real.exp v₁⌋₊ : ℝ) ≤ Real.exp v₁ := Nat.floor_le (Real.exp_pos _).le
      have h2 : (1 / 2 : ℝ) * Real.exp u₂ ≤ (⌊Real.exp u₂⌋₊ : ℝ) := by
        have : 2 ≤ Real.exp u₂ := by linarith [Real.add_one_le_exp u₂]
        linarith [Nat.lt_floor_add_one (Real.exp u₂)]
      have h3 : (6 : ℝ) ≤ Real.exp 4 := by
        have h1e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he4]
        have hp := pow_le_pow_left₀ (by norm_num) h1e 4
        linarith only [hp, show (2 : ℝ) ^ 4 = 16 by norm_num]
      calc (3 : ℝ) * (⌊Real.exp v₁⌋₊ : ℝ) ≤ 3 * Real.exp v₁ := by linarith only [h1]
        _ ≤ (1 / 2 : ℝ) * (Real.exp 4 * Real.exp v₁) := by
            have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos v₁).le; linarith only [this]
        _ = (1 / 2 : ℝ) * Real.exp (v₁ + 4) := by rw [← Real.exp_add]; ring_nf
        _ ≤ (1 / 2 : ℝ) * Real.exp u₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu₂_ge) (by norm_num)
        _ ≤ (⌊Real.exp u₂⌋₊ : ℝ) := h2
    have hcast : ((3 * ⌊Real.exp v₁⌋₊ : ℕ) : ℝ) ≤ (⌊Real.exp u₂⌋₊ : ℝ) := by push_cast; exact hreal
    exact Nat.cast_le.mp hcast
  exact ⟨hgap_v, hgap_nat⟩

/-- Abstract algebraic helper for `step_dom_of_K0` (with opaque variables `A B D E F B₁ G₁`). -/
private lemma step_dom_alg {C_step u₁ u₂ v₂ δ_α η Δ₁ Δ₂ A B D E F B₁ G₁ : ℝ}
    (hCstep : 0 < C_step) (hδ_pos : 0 < δ_α) (hη_pos : 0 < η)
    (hΔ₁_nn : 0 ≤ Δ₁) (hΔ₂_nn : 0 ≤ Δ₂) (hu₁_pos : 0 < u₁) (hu₂_pos : 0 < u₂) (hv₂_nn : 0 ≤ v₂)
    (hCA : C_step ≤ A)
    (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (hD1 : 1 ≤ D) (hE1 : 1 ≤ E) (hF1 : 1 ≤ F)
    (hB₁_ge1 : 1 ≤ B₁) (hG₁_ge1 : 1 ≤ G₁)
    (hB₂_le : v₂ / u₂ ≤ B₁) (hv₂_u₁ : v₂ / u₁ ≤ B * B₁ ^ 2 * G₁ ^ 2)
    (hinv_δ : 1 / δ_α ≤ G₁ / 100) (hinv_η : 1 / η ≤ (G₁ / 100) * F ^ 4)
    (hΔ₁ : Δ₁ ≤ 200 * A * D * F * (G₁ / 100)) (hΔ₂ : Δ₂ ≤ 200 * A * D * F * (G₁ / 100))
    (hu₂_big : (1 / 2 : ℝ) * B₁ ^ 12 * G₁ ^ 13 *
      ((1000000000000 : ℝ) * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4) ≤ u₂) :
    9600 * C_step * Δ₂ ^ 2 * Δ₁ * (4 * v₂ / u₁ + 2) ^ 2 *
      (v₂ / u₂) ^ 5 * (4 / δ_α) ^ 5 + 20 * (4 * v₂ / u₁ + 2) ^ 2 + 1 / η ≤ (δ_α / 2) * u₂ := by
  have hLub_le : 4 * v₂ / u₁ + 2 ≤ 6 * B * B₁ ^ 2 * G₁ ^ 2 := by
    have hB2 : (1 : ℝ) ≤ B₁ ^ 2 := one_le_pow₀ hB₁_ge1
    have hG2 : (1 : ℝ) ≤ G₁ ^ 2 := one_le_pow₀ hG₁_ge1
    have h1 : (1 : ℝ) ≤ B * B₁ ^ 2 * G₁ ^ 2 := by
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ B * B₁ ^ 2 * G₁ ^ 2 := by gcongr
    have heq : 4 * v₂ / u₁ = 4 * (v₂ / u₁) := by ring
    linarith only [h1, hv₂_u₁, heq]
  have hLub_sq : (4 * v₂ / u₁ + 2) ^ 2 ≤ 36 * B ^ 2 * B₁ ^ 4 * G₁ ^ 4 := by
    have h1 := pow_le_pow_left₀ (by positivity) hLub_le 2
    have heq : (6 * B * B₁ ^ 2 * G₁ ^ 2) ^ 2 = 36 * B ^ 2 * B₁ ^ 4 * G₁ ^ 4 := by ring
    linarith only [h1, heq]
  have hS_nn : 0 ≤ A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 * B₁ ^ 12 * G₁ ^ 13 := by positivity
  have hpA : (1 : ℝ) ≤ A ^ 4 := one_le_pow₀ hA1
  have hpB : (1 : ℝ) ≤ B ^ 8 := one_le_pow₀ hB1
  have hpD : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ hD1
  have hpE : (1 : ℝ) ≤ E ^ 8 := one_le_pow₀ hE1
  have hpF : (1 : ℝ) ≤ F ^ 4 := one_le_pow₀ hF1
  have hB2_8 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
  have hD3_4 : D ^ 3 ≤ D ^ 4 := pow_le_pow_right₀ hD1 (by norm_num)
  have hF3_4 : F ^ 3 ≤ F ^ 4 := pow_le_pow_right₀ hF1 (by norm_num)
  have hT1 : (9600 * C_step * Δ₂ ^ 2 * Δ₁ * (4 * v₂ / u₁ + 2) ^ 2 *
      (v₂ / u₂) ^ 5 * (4 / δ_α) ^ 5) / (δ_α / 2) ≤
      (1 / 6 : ℝ) * B₁ ^ 12 * G₁ ^ 13 * ((1000000000000 : ℝ) * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4) := by
    have hrew : (9600 * C_step * Δ₂ ^ 2 * Δ₁ * (4 * v₂ / u₁ + 2) ^ 2 *
        (v₂ / u₂) ^ 5 * (4 / δ_α) ^ 5) / (δ_α / 2) =
      19660800 * C_step * (Δ₂ ^ 2 * Δ₁) * (4 * v₂ / u₁ + 2) ^ 2 *
        (v₂ / u₂) ^ 5 * (1 / δ_α) ^ 6 := by field_simp [hδ_pos.ne']; ring
    rw [hrew]
    have hΔ_pow : Δ₂ ^ 2 * Δ₁ ≤ (200 * A * D * F) ^ 3 * (G₁ / 100) ^ 3 := by
      have hsq := pow_le_pow_left₀ hΔ₂_nn hΔ₂ 2
      have hmul := mul_le_mul hsq hΔ₁ hΔ₁_nn (by positivity)
      have heq : (200 * A * D * F * (G₁ / 100)) ^ 2 * (200 * A * D * F * (G₁ / 100)) =
          (200 * A * D * F) ^ 3 * (G₁ / 100) ^ 3 := by ring
      linarith only [hmul, heq]
    have hB5 : (v₂ / u₂) ^ 5 ≤ B₁ ^ 5 := pow_le_pow_left₀ (by positivity) hB₂_le 5
    have hδ6 : (1 / δ_α) ^ 6 ≤ (G₁ / 100) ^ 6 := pow_le_pow_left₀ (by positivity) hinv_δ 6
    have hB9 : B₁ ^ 9 ≤ B₁ ^ 12 := pow_le_pow_right₀ hB₁_ge1 (by norm_num)
    have hCs : C_step * A ^ 3 ≤ A ^ 4 := by
      calc C_step * A ^ 3 ≤ A * A ^ 3 := mul_le_mul_of_nonneg_right hCA (by positivity)
        _ = A ^ 4 := by ring
    calc 19660800 * C_step * (Δ₂ ^ 2 * Δ₁) * (4 * v₂ / u₁ + 2) ^ 2 * (v₂ / u₂) ^ 5 * (1 / δ_α) ^ 6
        ≤ 19660800 * C_step * ((200 * A * D * F) ^ 3 * (G₁ / 100) ^ 3) *
            (36 * B ^ 2 * B₁ ^ 4 * G₁ ^ 4) * B₁ ^ 5 * (G₁ / 100) ^ 6 := by gcongr
      _ = (19660800 * 36 * 200 ^ 3 / 100 ^ 9 : ℝ) * (C_step * A ^ 3) * B ^ 2 * D ^ 3 * 1 * F ^ 3 * B₁ ^ 9 * G₁ ^ 13 := by ring
      _ ≤ 1 * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 * B₁ ^ 12 * G₁ ^ 13 := by
          have hnum : (19660800 * 36 * 200 ^ 3 / 100 ^ 9 : ℝ) ≤ 1 := by norm_num
          gcongr
      _ = 1 * (A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 * B₁ ^ 12 * G₁ ^ 13) := by ring
      _ ≤ ((1 / 6 : ℝ) * 1000000000000) * (A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 * B₁ ^ 12 * G₁ ^ 13) :=
          mul_le_mul_of_nonneg_right (by norm_num) hS_nn
      _ = _ := by ring
  have hT2 : (20 * (4 * v₂ / u₁ + 2) ^ 2) / (δ_α / 2) ≤
      (1 / 6 : ℝ) * B₁ ^ 12 * G₁ ^ 13 * ((1000000000000 : ℝ) * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4) := by
    have hrew : (20 * (4 * v₂ / u₁ + 2) ^ 2) / (δ_α / 2) = 40 * (4 * v₂ / u₁ + 2) ^ 2 * (1 / δ_α) := by
      field_simp [hδ_pos.ne']; ring
    rw [hrew]
    have hB4 : B₁ ^ 4 ≤ B₁ ^ 12 := pow_le_pow_right₀ hB₁_ge1 (by norm_num)
    have hG5 : G₁ ^ 5 ≤ G₁ ^ 13 := pow_le_pow_right₀ hG₁_ge1 (by norm_num)
    calc 40 * (4 * v₂ / u₁ + 2) ^ 2 * (1 / δ_α)
        ≤ 40 * (36 * B ^ 2 * B₁ ^ 4 * G₁ ^ 4) * (G₁ / 100) := by gcongr
      _ = (1440 / 100 : ℝ) * 1 * B ^ 2 * 1 * 1 * 1 * B₁ ^ 4 * G₁ ^ 5 := by ring
      _ ≤ 20 * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 * B₁ ^ 12 * G₁ ^ 13 := by
          have h20 : (1440 / 100 : ℝ) ≤ 20 := by norm_num
          gcongr
      _ = 20 * (A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 * B₁ ^ 12 * G₁ ^ 13) := by ring
      _ ≤ ((1 / 6 : ℝ) * 1000000000000) * (A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 * B₁ ^ 12 * G₁ ^ 13) :=
          mul_le_mul_of_nonneg_right (by norm_num) hS_nn
      _ = _ := by ring
  have hT3 : (1 / η) / (δ_α / 2) ≤
      (1 / 6 : ℝ) * B₁ ^ 12 * G₁ ^ 13 * ((1000000000000 : ℝ) * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4) := by
    have hrew : (1 / η) / (δ_α / 2) = 2 * (1 / η) * (1 / δ_α) := by field_simp [hδ_pos.ne', hη_pos.ne']
    rw [hrew]
    have hB0 : (1 : ℝ) ≤ B₁ ^ 12 := one_le_pow₀ hB₁_ge1
    have hG2 : G₁ ^ 2 ≤ G₁ ^ 13 := pow_le_pow_right₀ hG₁_ge1 (by norm_num)
    calc 2 * (1 / η) * (1 / δ_α)
        ≤ 2 * ((G₁ / 100) * F ^ 4) * (G₁ / 100) := by gcongr
      _ = (2 / 10000 : ℝ) * 1 * 1 * 1 * 1 * F ^ 4 * 1 * G₁ ^ 2 := by ring
      _ ≤ 1 * A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 * B₁ ^ 12 * G₁ ^ 13 := by
          have h1 : (2 / 10000 : ℝ) ≤ 1 := by norm_num
          gcongr
      _ = 1 * (A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 * B₁ ^ 12 * G₁ ^ 13) := by ring
      _ ≤ ((1 / 6 : ℝ) * 1000000000000) * (A ^ 4 * B ^ 8 * D ^ 4 * E ^ 8 * F ^ 4 * B₁ ^ 12 * G₁ ^ 13) :=
          mul_le_mul_of_nonneg_right (by norm_num) hS_nn
      _ = _ := by ring
  have hdiv : (9600 * C_step * Δ₂ ^ 2 * Δ₁ * (4 * v₂ / u₁ + 2) ^ 2 *
      (v₂ / u₂) ^ 5 * (4 / δ_α) ^ 5 + 20 * (4 * v₂ / u₁ + 2) ^ 2 + 1 / η) / (δ_α / 2) ≤ u₂ := by
    rw [add_div, add_div]; linarith only [hT1, hT2, hT3, hu₂_big]
  exact (div_le_iff₀' (by positivity)).mp hdiv

/-- Step-`j` domination: proves the gap `2 * v₁ ≤ (δ_α / 4) * u₂`, `3 * ⌊exp v₁⌋₊ ≤ ⌊exp u₂⌋₊`,
and the full `hdom` hypothesis of `step_decay_of_exp_dom` for any step `j → j + 1`. -/
lemma step_dom_of_K0 {C_step C₁ C₁₂ C_sub M₀ B_last α_max ε₀ u₀ u₁ v₁ u₂ v₂ δ_α η : ℝ}
    {Δ_last Δ₁ Δ₂ j : ℕ}
    (hCstep : 0 < C_step) (hC₁ : 0 < C₁) (hC₁₂ : 0 < C₁₂) (hCsub : 0 < C_sub)
    (hM₀ : 60 ≤ M₀) (hBlast : 1 ≤ B_last) (hα : 0 < α_max) (hα1 : α_max ≤ 1) (hε₀ : 0 < ε₀)
    (hu₁_eq : u₁ = mrU M₀ α_max u₀ j) (hv₁_eq : v₁ = mrV M₀ α_max u₀ j)
    (hu₂_lo : mrU M₀ α_max u₀ (j + 1) ≤ u₂) (_hu₂_hi : u₂ ≤ mrU M₀ α_max u₀ (j + 2))
    (hB₂_le : v₂ / u₂ ≤ mrB M₀ (j + 1))
    (hv₂_u₁ : v₂ / u₁ ≤ (B_last + 1) * (mrB M₀ (j + 1)) ^ 2 * (mrG α_max (j + 1)) ^ 2)
    (hδ_lo : α_max / ((j + 3 : ℕ) : ℝ) ^ 2 ≤ δ_α)
    (hη_lo : ε₀ / ((j + 2 : ℕ) : ℝ) ^ 2 ≤ η)
    (hΔ₁ : (Δ₁ : ℝ) ≤ 200 * (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * ((j + 1 : ℕ) : ℝ) ^ 2)
    (hΔ₂ : (Δ₂ : ℝ) ≤ 200 * (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * ((j + 2 : ℕ) : ℝ) ^ 2)
    (hdom_j : (mrB M₀ (j + 1)) ^ 12 * (mrG α_max (j + 1)) ^ 12 *
      mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last ≤ mrU M₀ α_max u₀ j)
    (hu₁_ge10 : 10 ≤ u₁) (hv₂_ge : u₂ ≤ v₂) :
    2 * v₁ ≤ (δ_α / 4) * u₂ ∧
    3 * ⌊Real.exp v₁⌋₊ ≤ ⌊Real.exp u₂⌋₊ ∧
    9600 * C_step * ((Δ₂ : ℝ) ^ 2) * (Δ₁ : ℝ) * (4 * v₂ / u₁ + 2) ^ 2 *
      (v₂ / u₂) ^ 5 * (4 / δ_α) ^ 5 + 20 * (4 * v₂ / u₁ + 2) ^ 2 + 1 / η ≤ (δ_α / 2) * u₂ := by
  obtain ⟨hgap_v, hgap_nat⟩ := step_dom_gaps hM₀ hα hα1 hu₁_eq hv₁_eq hu₂_lo hδ_lo hu₁_ge10
  have hB₁_ge1 : 1 ≤ mrB M₀ (j + 1) := by linarith [mrB_ge_exp_sixty hM₀ (j + 1), Real.add_one_le_exp (60 : ℝ)]
  have hG₁_ge1 : 1 ≤ mrG α_max (j + 1) := by linarith only [mrG_ge_one hα hα1 (j + 1)]
  have hBj_ge1 : 1 ≤ mrB M₀ j := by linarith [mrB_ge_exp_sixty hM₀ j, Real.add_one_le_exp (60 : ℝ)]
  have hGj_ge1 : 1 ≤ mrG α_max j := by linarith only [mrG_ge_one hα hα1 j]
  have hδ_pos : 0 < δ_α := lt_of_lt_of_le (by positivity) hδ_lo
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_lo
  have hK₀_pos : 0 < mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last := by unfold mrK0; positivity
  have hu₂_big : (1 / 2 : ℝ) * (mrB M₀ (j + 1)) ^ 12 * (mrG α_max (j + 1)) ^ 13 *
      mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last ≤ u₂ := by
    have hGj_half : mrG α_max (j + 1) / 2 ≤ mrG α_max j := mrG_ge_half_succ hα j
    have hmrU_step : mrU M₀ α_max u₀ (j + 1) = mrG α_max j * mrB M₀ j * mrU M₀ α_max u₀ j := by
      simp only [mrU]
    have h1 : (mrG α_max (j + 1) / 2) * 1 ≤ mrG α_max j * mrB M₀ j :=
      mul_le_mul hGj_half hBj_ge1 zero_le_one (by linarith only [hGj_ge1])
    have hprod : (mrG α_max (j + 1) / 2) * 1 *
        ((mrB M₀ (j + 1)) ^ 12 * (mrG α_max (j + 1)) ^ 12 * mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last) ≤
        mrU M₀ α_max u₀ (j + 1) := by
      rw [hmrU_step]
      have hnn1 : 0 ≤ (mrB M₀ (j + 1)) ^ 12 * (mrG α_max (j + 1)) ^ 12 * mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last := by
        have : 0 ≤ mrB M₀ (j + 1) := by linarith only [hB₁_ge1]
        have : 0 ≤ mrG α_max (j + 1) := by linarith only [hG₁_ge1]
        positivity
      exact mul_le_mul h1 hdom_j hnn1 (by nlinarith only [hGj_ge1, hBj_ge1])
    have heq : (mrG α_max (j + 1) / 2) * 1 *
        ((mrB M₀ (j + 1)) ^ 12 * (mrG α_max (j + 1)) ^ 12 * mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last) =
        (1 / 2 : ℝ) * (mrB M₀ (j + 1)) ^ 12 * (mrG α_max (j + 1)) ^ 13 *
          mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last := by ring
    linarith only [hprod, hu₂_lo, heq]
  have hu₂_pos : 0 < u₂ := by
    have : 0 < mrB M₀ (j + 1) := by linarith only [hB₁_ge1]
    have : 0 < mrG α_max (j + 1) := by linarith only [hG₁_ge1]
    exact lt_of_lt_of_le (by positivity) hu₂_big
  have hinv_δ : 1 / δ_α ≤ mrG α_max (j + 1) / 100 := by
    have h1 : 1 / δ_α ≤ ((j + 3 : ℕ) : ℝ) ^ 2 / α_max := by
      rw [one_div_le hδ_pos (by positivity), one_div_div]; exact hδ_lo
    have h2 : mrG α_max j ≤ mrG α_max (j + 1) := by unfold mrG; gcongr; omega
    linarith only [h1, h2, sq_div_alpha_eq_mrG_div (α_max := α_max) j]
  have hj2_le : ((j + 2 : ℕ) : ℝ) ^ 2 ≤ mrG α_max (j + 1) / 100 := by
    have h1 : ((j + 2 : ℕ) : ℝ) ^ 2 ≤ ((j + 3 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : j + 2 ≤ j + 3)) 2
    have h2 : ((j + 3 : ℕ) : ℝ) ^ 2 ≤ ((j + 3 : ℕ) : ℝ) ^ 2 / α_max := le_div_self (by positivity) hα hα1
    have h3 : mrG α_max j ≤ mrG α_max (j + 1) := by unfold mrG; gcongr; omega
    linarith only [h1, h2, h3, sq_div_alpha_eq_mrG_div (α_max := α_max) j]
  have hj1_le : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ mrG α_max (j + 1) / 100 := by
    have h1 : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((j + 2 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : j + 1 ≤ j + 2)) 2
    linarith only [h1, hj2_le]
  have hinv_η : 1 / η ≤ (mrG α_max (j + 1) / 100) * (1 / ε₀ + 1) ^ 4 := by
    have h1 : 1 / η ≤ ((j + 2 : ℕ) : ℝ) ^ 2 / ε₀ := by
      rw [one_div_le hη_pos (by positivity), one_div_div]; exact hη_lo
    have hF1 : (1 : ℝ) ≤ 1 / ε₀ + 1 := by linarith [one_div_pos.mpr hε₀]
    have hF4 : 1 / ε₀ ≤ (1 / ε₀ + 1) ^ 4 :=
      (by linarith : 1 / ε₀ ≤ 1 / ε₀ + 1).trans (by
        calc 1 / ε₀ + 1 = (1 / ε₀ + 1) ^ 1 := (pow_one _).symm
          _ ≤ (1 / ε₀ + 1) ^ 4 := pow_le_pow_right₀ hF1 (by norm_num))
    calc 1 / η ≤ ((j + 2 : ℕ) : ℝ) ^ 2 * (1 / ε₀) := by rw [← div_eq_mul_one_div]; exact h1
      _ ≤ (mrG α_max (j + 1) / 100) * (1 / ε₀ + 1) ^ 4 := mul_le_mul hj2_le hF4 (by positivity) (by linarith only [hG₁_ge1])
  have hΔ₁' : (Δ₁ : ℝ) ≤ 200 * (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * (mrG α_max (j + 1) / 100) :=
    hΔ₁.trans (mul_le_mul_of_nonneg_left hj1_le (by positivity))
  have hΔ₂' : (Δ₂ : ℝ) ≤ 200 * (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * (mrG α_max (j + 1) / 100) :=
    hΔ₂.trans (mul_le_mul_of_nonneg_left hj2_le (by positivity))
  refine ⟨hgap_v, hgap_nat, step_dom_alg (A := C_step + C₁ + C₁₂ + C_sub + 1) (B := B_last + 1)
    (D := (Δ_last : ℝ) + 1) (E := 1 / α_max + 1) (F := 1 / ε₀ + 1)
    hCstep hδ_pos hη_pos (Nat.cast_nonneg Δ₁) (Nat.cast_nonneg Δ₂)
    (by linarith only [hu₁_ge10]) hu₂_pos (by linarith only [hu₂_pos, hv₂_ge])
    (by linarith only [hCstep, hC₁, hC₁₂, hCsub]) (by linarith only [hCstep, hC₁, hC₁₂, hCsub])
    (by linarith only [hBlast])
    (by linarith only [Nat.cast_nonneg (α := ℝ) Δ_last]) (by linarith only [one_div_pos.mpr hα])
    (by linarith only [one_div_pos.mpr hε₀]) hB₁_ge1 hG₁_ge1 hB₂_le hv₂_u₁ hinv_δ hinv_η hΔ₁' hΔ₂'
    (by unfold mrK0 at hu₂_big; exact hu₂_big)⟩

/-- Error bound for an interior interval `j ≤ J` (`P = ⌊exp u⌋₊`, `Q = ⌊exp (B * u)⌋₊`). -/
lemma interior_interval_err_bound {C₁₂ C_sub M₀ ε₀ T X u : ℝ} {P Q D Δ j : ℕ}
    (hC₁₂ : 0 < C₁₂) (hCsub : 0 < C_sub) (hε₀ : 0 < ε₀) (hX : 16 ≤ X) (hTX : T ≤ X)
    (hu : 10 ≤ u) (hM₀ : 62 + 200 * C_sub / ε₀ ≤ M₀)
    (hP_eq : P = ⌊Real.exp u⌋₊) (hQ_eq : Q = ⌊Real.exp (mrB M₀ j * u)⌋₊)
    (hP_big : 36 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ ≤ u)
    (hΔ_ge : 100 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ ≤ (Δ : ℝ))
    (hD_ge : 10 * (M₀ * ((j + 1 : ℕ) : ℝ) ^ 2 + 46) ≤ (D : ℝ))
    (hD_pos : 1 ≤ D) :
    C₁₂ * ((T + 1) / X + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ)) +
    C_sub * ((T + 1) / X + 2) * (4 / (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45)) +
    C_sub * ((T + 1) / X + 2) * (2 * (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45) ^ D / (D.factorial : ℝ)) ≤
      ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2 := by
  have hX_pos : 0 < X := by linarith
  have hTX1 : (T + 1) / X + 1 ≤ 3 := by have : (T + 1) / X ≤ 2 := (div_le_iff₀ hX_pos).mpr (by linarith); linarith
  have hTX2 : (T + 1) / X + 2 ≤ 4 := by linarith
  have hM60 : 60 ≤ M₀ := by linarith [show 0 < 200 * C_sub / ε₀ by positivity]
  have hfl := interval_floor_exp_props hu (mrB_ge_exp_sixty hM60 j)
  rw [← hP_eq, ← hQ_eq] at hfl
  have hlogB : Real.log (mrB M₀ j) = M₀ * ((j + 1 : ℕ) : ℝ) ^ 2 := by unfold mrB; rw [Real.log_exp]
  have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j + 1))
  have h1P : C₁₂ * ((T + 1) / X + 1) * (1 / (P : ℝ)) ≤ ε₀ / (6 * ((j + 1 : ℕ) : ℝ) ^ 2) := by
    have hhalf : 18 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ = (1 / 2 : ℝ) * (36 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀) := by ring
    have hP_ge : 18 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ ≤ (P : ℝ) := by linarith [hfl.2.2.1, Real.add_one_le_exp u, hhalf]
    calc _ ≤ C₁₂ * 3 * (1 / (18 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀)) := by gcongr
      _ = ε₀ / (6 * ((j + 1 : ℕ) : ℝ) ^ 2) := by field_simp [hC₁₂.ne', hε₀.ne', (by positivity : ((j + 1 : ℕ) : ℝ) ≠ 0)]; ring
  have h1Δ : C₁₂ * ((T + 1) / X + 1) * (1 / (Δ : ℝ)) ≤ ε₀ / (6 * ((j + 1 : ℕ) : ℝ) ^ 2) := by
    calc _ ≤ C₁₂ * 3 * (1 / (100 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀)) := by gcongr
      _ = 3 * ε₀ / (100 * ((j + 1 : ℕ) : ℝ) ^ 2) := by field_simp [hC₁₂.ne', hε₀.ne', (by positivity : ((j + 1 : ℕ) : ℝ) ≠ 0)]
      _ ≤ ε₀ / (6 * ((j + 1 : ℕ) : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right (by linarith only [hε₀] : 18 * ε₀ ≤ 100 * ε₀) hjpos.le
        linarith only [hmul]
  have hzero : C_sub * ((T + 1) / X + 2) * (4 / (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45)) ≤
      ε₀ / (3 * ((j + 1 : ℕ) : ℝ) ^ 2) := by
    have hlog_ge : 50 * C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ ≤ Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45 := by
      have hll := hfl.2.2.2.2.2.2.2.2.2.2.1; rw [hlogB] at hll
      have hjnn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hM₀ hjnn
      have h62 : 62 ≤ 62 * ((j + 1 : ℕ) : ℝ) ^ 2 := by linarith only [hj1]
      have h200 : (200 * C_sub / ε₀) * ((j + 1 : ℕ) : ℝ) ^ 2 = 4 * (50 * C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀) := by ring
      have hpos50 : 0 ≤ 50 * C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ := by positivity
      linarith only [hll, hmul, h62, h200, hpos50]
    have hlog_pos : 0 < Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45 :=
      lt_of_lt_of_le (by positivity) hlog_ge
    calc _ ≤ C_sub * 4 * (4 / (50 * C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀)) := by gcongr
      _ = 16 * ε₀ / (50 * ((j + 1 : ℕ) : ℝ) ^ 2) := by field_simp [hCsub.ne', hε₀.ne', (by positivity : ((j + 1 : ℕ) : ℝ) ≠ 0)]; ring
      _ ≤ ε₀ / (3 * ((j + 1 : ℕ) : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right (by linarith only [hε₀] : 48 * ε₀ ≤ 50 * ε₀) hjpos.le
        linarith only [hmul]
  have hmany : C_sub * ((T + 1) / X + 2) *
      (2 * (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45) ^ D / (D.factorial : ℝ)) ≤
      ε₀ / (3 * ((j + 1 : ℕ) : ℝ) ^ 2) := by
    have hll_lo := hfl.2.2.2.2.2.2.2.2.2.2.1; rw [hlogB] at hll_lo
    have hll_hi := hfl.2.2.2.2.2.2.2.2.2.2.2; rw [hlogB] at hll_hi
    have hlog_ub : Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45 ≤ (D : ℝ) / 10 := by linarith
    have hlog45_nn : 0 ≤ Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45 := by
      have h60 : 60 ≤ M₀ * ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hM60, hj1]
      linarith only [hll_lo, h60]
    have hratio : (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45) ^ D / (D.factorial : ℝ) ≤ (1 / 3 : ℝ) ^ D := by
      have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      calc _ ≤ ((D : ℝ) / 10) ^ D / ((D : ℝ) / 3) ^ D :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ hlog45_nn hlog_ub _) (by positivity) (factorial_ge_div_three_pow D)
        _ = (3 / 10 : ℝ) ^ D := by rw [← div_pow]; congr 1; field_simp [hDr.ne']
        _ ≤ (1 / 3 : ℝ) ^ D := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h3pow : ∀ n : ℕ, (n : ℝ) ≤ (3 : ℝ) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ m ihm => rw [pow_succ]; push_cast; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := m)]
    have hD_big : 24 * C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ ≤ (3 : ℝ) ^ D := by
      have hjnn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right (by linarith only [hM₀] : 200 * C_sub / ε₀ ≤ M₀) hjnn
      have h200 : (200 * C_sub / ε₀) * ((j + 1 : ℕ) : ℝ) ^ 2 = 200 * C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ := by ring
      have hpos24 : 0 ≤ C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ := by positivity
      have hD1 : 24 * C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ ≤ (D : ℝ) := by
        have h1 : 24 * C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ = 24 * (C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀) := by ring
        have h2 : 200 * C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ = 200 * (C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀) := by ring
        linarith only [hD_ge, hmul, h200, hpos24, h1, h2]
      exact hD1.trans (h3pow D)
    calc C_sub * ((T + 1) / X + 2) * (2 * (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45) ^ D / (D.factorial : ℝ))
        ≤ C_sub * 4 * (2 * (1 / 3 : ℝ) ^ D) := by
          have : 2 * (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45) ^ D / (D.factorial : ℝ) =
              2 * ((Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45) ^ D / (D.factorial : ℝ)) := by ring
          rw [this]; gcongr
      _ = 8 * C_sub / (3 : ℝ) ^ D := by rw [one_div, inv_pow]; ring
      _ ≤ 8 * C_sub / (24 * C_sub * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀) := div_le_div_of_nonneg_left (by positivity) (by positivity) hD_big
      _ = ε₀ / (3 * ((j + 1 : ℕ) : ℝ) ^ 2) := by field_simp [hCsub.ne', hε₀.ne', (by positivity : ((j + 1 : ℕ) : ℝ) ≠ 0)]; ring
  have hsum_eq : ε₀ / (6 * ((j + 1 : ℕ) : ℝ) ^ 2) + ε₀ / (6 * ((j + 1 : ℕ) : ℝ) ^ 2) +
      ε₀ / (3 * ((j + 1 : ℕ) : ℝ) ^ 2) + ε₀ / (3 * ((j + 1 : ℕ) : ℝ) ^ 2) = ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2 := by
    field_simp [(by positivity : ((j + 1 : ℕ) : ℝ) ≠ 0)]; ring
  linarith [show C₁₂ * ((T + 1) / X + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ)) =
    C₁₂ * ((T + 1) / X + 1) * (1 / (P : ℝ)) + C₁₂ * ((T + 1) / X + 1) * (1 / (Δ : ℝ)) by ring]

/-- Non-vacuity witness for `T3D_MR_Prop1Dom`. -/
example : mrG (1 / 2) 1 / 2 ≤ mrG (1 / 2) 0 :=
  mrG_ge_half_succ (by norm_num) 0

end HardGapBarrier1.ShellLowerBound
