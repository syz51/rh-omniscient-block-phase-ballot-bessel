/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part7

set_option autoImplicit false

/-!
# Track 3D — MR16 Proposition 1 Part 8: Interval Setup & Separated-Set Bound (`T3D_MR_Prop1Part8`)

Defines the opaque interval sequence accessors `mrUI`, `mrVI`, `mrBI`, `mrPI`, `mrQI`, `mrΔI`, `mrDI`
and splits the inner separated-set mean-square proof of `mr16_prop1_rh` into two fast lemmas:
1. `mr16_prop1_interval_setup`: proves `ΔI` upper bounds, interval floor/log/size invariants,
   and the Ramaré + `S_bad` + `S_many` error bound for every `j < J + 2`.
2. `mr16_prop1_on_sep`: partitions any `1`-separated `𝒯 ⊆ [-T, T]` into `T_part 0, ..., T_part (J+1)`
   and `U_part` and sums to `≤ ε / 2`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- Opaque interval exponent left endpoint `u_j`. -/
noncomputable def mrUI (M₀ α_max u₀ a X : ℝ) (J j : ℕ) : ℝ :=
  if j ≤ J then mrU M₀ α_max u₀ j else a * Real.log X

/-- Opaque interval exponent right endpoint `v_j`. -/
noncomputable def mrVI (M₀ α_max u₀ b X : ℝ) (J j : ℕ) : ℝ :=
  if j ≤ J then mrV M₀ α_max u₀ j else b * Real.log X

/-- Opaque interval ratio `B_j = v_j / u_j`. -/
noncomputable def mrBI (M₀ B_last : ℝ) (J j : ℕ) : ℝ :=
  if j ≤ J then mrB M₀ j else B_last

/-- Opaque interval prime left endpoint `P_j = ⌊exp u_j⌋₊`. -/
noncomputable def mrPI (M₀ α_max u₀ a X : ℝ) (J j : ℕ) : ℕ :=
  ⌊Real.exp (mrUI M₀ α_max u₀ a X J j)⌋₊

/-- Opaque interval prime right endpoint `Q_j = ⌊exp v_j⌋₊`. -/
noncomputable def mrQI (M₀ α_max u₀ b X : ℝ) (J j : ℕ) : ℕ :=
  ⌊Real.exp (mrVI M₀ α_max u₀ b X J j)⌋₊

/-- Opaque interval bucket fineness `Δ_j`. -/
noncomputable def mrΔI (C₁₂ ε₀ : ℝ) (Δ_last J j : ℕ) : ℕ :=
  if j ≤ J then ⌈100 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀⌉₊ + Δ_last else Δ_last

/-- Opaque interval prime-factor cap `D_j`. -/
noncomputable def mrDI (M₀ : ℝ) (D_last J j : ℕ) : ℕ :=
  if j ≤ J then ⌈10 * (M₀ * ((j + 1 : ℕ) : ℝ) ^ 2 + 46) + 10 * ((j + 1 : ℕ) : ℝ)⌉₊ + 10 else D_last

/-- Interval setup (`hΔI_ub`, `hint_props`, `herr_bd`) for all `j < J + 2`. -/
lemma mr16_prop1_interval_setup
    {C_sub C₁₂ C₁ C_step ε₀ M₀ B_last M_last_ub δ_cof b a α_max K₀ u₀ X T : ℝ}
    {Δ_last D_last J : ℕ}
    (hC_sub : 0 < C_sub) (hC₁₂ : 0 < C₁₂) (hC₁ : 0 < C₁) (hC_step : 0 < C_step)
    (hε₀_pos : 0 < ε₀)
    (hM₀_eq : M₀ = 62 + 200 * C_sub / ε₀) (hM₀_ge : 62 ≤ M₀)
    (hΔ_last : 1 ≤ Δ_last) (hΔ_last_ge : 100 * C₁₂ / ε₀ ≤ (Δ_last : ℝ))
    (hB_last_eq : B_last = Real.exp M₀) (hBlast_ge : Real.exp 60 ≤ B_last) (hBlast_ge1 : 1 ≤ B_last)
    (hMub_eq : M_last_ub = M₀ + 46)
    (hδ_cof_le : δ_cof ≤ ε₀ / (100 * C_sub))
    (hD_last : 2 ≤ D_last)
    (htail_last : 2 * (D_last : ℝ) * (4 * M_last_ub) ^ D_last / (D_last.factorial : ℝ) ≤ δ_cof)
    (hBu_X : B_last * (a * Real.log X) = b * Real.log X)
    (hα_pos : 0 < α_max) (hα_le1 : α_max ≤ 1)
    (hK₀_eq : K₀ = mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last) (hK₀_ge1 : 1 ≤ K₀)
    (hu₀_dom : (mrB M₀ 26) ^ 12 * (mrG α_max 26) ^ 12 * K₀ ≤ u₀)
    (hu₀_ge_K₀ : K₀ ≤ u₀) (hu₀_ge10 : 10 ≤ u₀)
    (hX_ge16 : 16 ≤ X) (hT_le_X : T ≤ X)
    (hJ_le_a : mrU M₀ α_max u₀ (J + 1) ≤ a * Real.log X)
    (hlast_1 : 10 ≤ a * Real.log X)
    (hlast_3 : (⌊Real.exp (b * Real.log X)⌋₊ : ℝ) ^ 3 ≤ X) :
    (∀ j < J + 2, (mrΔI C₁₂ ε₀ Δ_last J j : ℝ) ≤
      200 * (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * ((j + 1 : ℕ) : ℝ) ^ 2) ∧
    (∀ j < J + 2,
      10 ≤ mrUI M₀ α_max u₀ a X J j ∧ Real.exp 60 ≤ mrBI M₀ B_last J j ∧
      mrVI M₀ α_max u₀ b X J j = mrBI M₀ B_last J j * mrUI M₀ α_max u₀ a X J j ∧
      4 ≤ mrPI M₀ α_max u₀ a X J j ∧ mrPI M₀ α_max u₀ a X J j ≤ mrQI M₀ α_max u₀ b X J j ∧
      1 ≤ mrDI M₀ D_last J j ∧ 1 ≤ mrΔI C₁₂ ε₀ Δ_last J j ∧
      (mrQI M₀ α_max u₀ b X J j : ℝ) ^ 3 ≤ X ∧
      60 ≤ Real.log (Real.log (mrQI M₀ α_max u₀ b X J j : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J j : ℝ)) ∧
      16 * (3 * (mrQI M₀ α_max u₀ b X J j : ℝ)) ≤ X) ∧
    (∀ j < J + 2,
      C₁₂ * ((T + 1) / X + 1) * (1 / (mrPI M₀ α_max u₀ a X J j : ℝ) + 1 / (mrΔI C₁₂ ε₀ Δ_last J j : ℝ)) +
      C_sub * ((T + 1) / X + 2) * (4 / (Real.log (Real.log (mrQI M₀ α_max u₀ b X J j : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J j : ℝ)) - 45)) +
      C_sub * ((T + 1) / X + 2) * (2 * (Real.log (Real.log (mrQI M₀ α_max u₀ b X J j : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J j : ℝ)) + 45) ^ (mrDI M₀ D_last J j) / ((mrDI M₀ D_last J j).factorial : ℝ)) ≤
      if j ≤ J then ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2 else ε₀) := by
  have hM60 : 60 ≤ M₀ := by linarith only [hM₀_ge]
  have hQ3_last : (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ) ^ 3 ≤ X := by
    simp only [mrQI, mrVI, show ¬ J + 1 ≤ J by omega, ↓reduceIte]; exact hlast_3
  have h36K : 36 * C₁₂ / ε₀ ≤ K₀ := by
    rw [hK₀_eq]; exact thirty_six_C_div_eps_le_K0 (Δ_last := Δ_last) hC_step hC₁ hC₁₂ hC_sub hBlast_ge1 hα_pos hε₀_pos
  have hΔI_ub : ∀ j < J + 2,
      (mrΔI C₁₂ ε₀ Δ_last J j : ℝ) ≤
        200 * (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 := fun j _ => by
    have hA : 1 ≤ C_step + C₁ + C₁₂ + C_sub + 1 := by linarith only [hC_step, hC₁, hC₁₂, hC_sub]
    have hB : 1 ≤ 1 / ε₀ + 1 := by linarith only [one_div_pos.mpr hε₀_pos]
    have hD1 : (1 : ℝ) ≤ (Δ_last : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) Δ_last]
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j + 1))
    have hD_le : (Δ_last : ℝ) + 1 ≤ (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 := by
      calc (Δ_last : ℝ) + 1 = 1 * ((Δ_last : ℝ) + 1) * 1 * 1 := by ring
        _ ≤ (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 := by gcongr
    have hP_nn : 0 ≤ (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
    by_cases hjJ : j ≤ J
    · simp only [mrΔI, hjJ, ↓reduceIte]
      rw [Nat.cast_add]
      have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 100 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ by positivity)).le
      have h2 : 100 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ ≤
          100 * (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 := by
        have hC12A : C₁₂ ≤ C_step + C₁ + C₁₂ + C_sub + 1 := by linarith only [hC_step, hC₁, hC₁₂, hC_sub]
        have hE1B : 1 / ε₀ ≤ 1 / ε₀ + 1 := by linarith only [one_div_pos.mpr hε₀_pos]
        calc 100 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀
            = 100 * C₁₂ * 1 * (1 / ε₀) * ((j + 1 : ℕ) : ℝ) ^ 2 := by ring
          _ ≤ 100 * (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 := by gcongr
      linarith only [hceil, h2, hD_le, hP_nn]
    · simp only [mrΔI, hjJ, ↓reduceIte]; linarith only [hD_le, hP_nn]
  have hint_props : ∀ j < J + 2,
      10 ≤ mrUI M₀ α_max u₀ a X J j ∧ Real.exp 60 ≤ mrBI M₀ B_last J j ∧
      mrVI M₀ α_max u₀ b X J j = mrBI M₀ B_last J j * mrUI M₀ α_max u₀ a X J j ∧
      4 ≤ mrPI M₀ α_max u₀ a X J j ∧ mrPI M₀ α_max u₀ a X J j ≤ mrQI M₀ α_max u₀ b X J j ∧
      1 ≤ mrDI M₀ D_last J j ∧ 1 ≤ mrΔI C₁₂ ε₀ Δ_last J j ∧
      (mrQI M₀ α_max u₀ b X J j : ℝ) ^ 3 ≤ X ∧
      60 ≤ Real.log (Real.log (mrQI M₀ α_max u₀ b X J j : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J j : ℝ)) ∧
      16 * (3 * (mrQI M₀ α_max u₀ b X J j : ℝ)) ≤ X := fun j hj => by
    by_cases hjJ : j ≤ J
    · have hu_ge : 10 ≤ mrU M₀ α_max u₀ j := by
        have hm := mrU_mono hM60 hα_pos hα_le1 (by linarith only [hu₀_ge10]) (Nat.zero_le j)
        change u₀ ≤ mrU M₀ α_max u₀ j at hm; linarith only [hu₀_ge10, hm]
      have hB_ge := mrB_ge_exp_sixty hM60 j
      have hp := interval_floor_exp_props hu_ge hB_ge
      have hv_le_a : mrV M₀ α_max u₀ j ≤ a * Real.log X := by
        have h1 : mrV M₀ α_max u₀ j ≤ mrU M₀ α_max u₀ (j + 1) := by
          simp only [mrV, mrU]
          have hG : (1 : ℝ) ≤ mrG α_max j := by linarith only [mrG_ge_one hα_pos hα_le1 j]
          have hBnn : 0 ≤ mrB M₀ j := by unfold mrB; positivity
          have hprod : 0 ≤ mrB M₀ j * mrU M₀ α_max u₀ j := mul_nonneg hBnn (by linarith only [hu_ge])
          have hmul := mul_le_mul_of_nonneg_right hG hprod
          linarith only [hmul, show mrG α_max j * (mrB M₀ j * mrU M₀ α_max u₀ j) = mrG α_max j * mrB M₀ j * mrU M₀ α_max u₀ j by ring]
        exact h1.trans ((mrU_mono hM60 hα_pos hα_le1 (by linarith only [hu₀_ge10]) (by omega : j + 1 ≤ J + 1)).trans hJ_le_a)
      have ha_le_b : a * Real.log X ≤ b * Real.log X := by
        have h1 : a * Real.log X ≤ B_last * (a * Real.log X) := by
          have haX_nn : 0 ≤ a * Real.log X := by linarith only [hlast_1]
          nlinarith only [hBlast_ge1, haX_nn]
        linarith only [h1, hBu_X]
      have hQ_le_last : (mrQI M₀ α_max u₀ b X J j : ℝ) ≤ (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ) := by
        have hle : mrVI M₀ α_max u₀ b X J j ≤ mrVI M₀ α_max u₀ b X J (J + 1) := by
          simp only [mrVI, hjJ, ↓reduceIte, show ¬ J + 1 ≤ J by omega]; exact hv_le_a.trans ha_le_b
        exact_mod_cast Nat.floor_mono (Real.exp_le_exp.mpr hle)
      have hQ3_j : (mrQI M₀ α_max u₀ b X J j : ℝ) ^ 3 ≤ X := (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le_last 3).trans hQ3_last
      have h16Q_j : 16 * (3 * (mrQI M₀ α_max u₀ b X J j : ℝ)) ≤ X :=
        sixteen_three_Q_le_X_of_exp hu_ge hB_ge (by simp [mrQI, mrVI, hjJ, mrV]) hQ3_j
      have hlogB : 61 ≤ Real.log (mrB M₀ j) := by
        unfold mrB; rw [Real.log_exp]
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j + 1))
        nlinarith only [hM₀_ge, hj1]
      refine ⟨by simp [mrUI, hjJ, hu_ge], by simp [mrBI, hjJ, hB_ge], by simp [mrUI, mrVI, mrBI, hjJ, mrV],
        by simp [mrPI, mrUI, hjJ, hp.1], by simp [mrPI, mrQI, mrUI, mrVI, hjJ, mrV, hp.2.1],
        by simp [mrDI, hjJ], by simp [mrΔI, hjJ]; omega, hQ3_j, ?_, h16Q_j⟩
      have hll := hp.2.2.2.2.2.2.2.2.2.2.1
      simp only [mrPI, mrQI, mrUI, mrVI, hjJ, ↓reduceIte, mrV]; linarith only [hll, hlogB]
    · have hj_eq : j = J + 1 := by omega
      subst hj_eq
      have hp := interval_floor_exp_props hlast_1 hBlast_ge
      rw [hBu_X] at hp
      have hlogB : 62 ≤ Real.log B_last := by rw [hB_last_eq, Real.log_exp]; exact hM₀_ge
      have h16Q : 16 * (3 * (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ)) ≤ X :=
        sixteen_three_Q_le_X_of_exp hlast_1 hBlast_ge
          (by simp only [mrQI, mrVI, show ¬ J + 1 ≤ J by omega, ↓reduceIte]; rw [hBu_X]) hQ3_last
      refine ⟨by simp only [mrUI, show ¬ J + 1 ≤ J by omega, ↓reduceIte]; exact hlast_1,
        by simp [mrBI, hBlast_ge], by simp [mrUI, mrVI, mrBI, hBu_X],
        by simp only [mrPI, mrUI, show ¬ J + 1 ≤ J by omega, ↓reduceIte]; exact hp.1,
        by simp only [mrPI, mrQI, mrUI, mrVI, show ¬ J + 1 ≤ J by omega, ↓reduceIte]; exact hp.2.1,
        by simp [mrDI]; omega, by simp [mrΔI]; omega, hQ3_last, ?_, h16Q⟩
      have hll := hp.2.2.2.2.2.2.2.2.2.2.1
      simp only [mrPI, mrQI, mrUI, mrVI, show ¬ J + 1 ≤ J by omega, ↓reduceIte]; linarith only [hll, hlogB]
  have herr_bd : ∀ j < J + 2,
      C₁₂ * ((T + 1) / X + 1) * (1 / (mrPI M₀ α_max u₀ a X J j : ℝ) + 1 / (mrΔI C₁₂ ε₀ Δ_last J j : ℝ)) +
      C_sub * ((T + 1) / X + 2) * (4 / (Real.log (Real.log (mrQI M₀ α_max u₀ b X J j : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J j : ℝ)) - 45)) +
      C_sub * ((T + 1) / X + 2) * (2 * (Real.log (Real.log (mrQI M₀ α_max u₀ b X J j : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J j : ℝ)) + 45) ^ (mrDI M₀ D_last J j) / ((mrDI M₀ D_last J j).factorial : ℝ)) ≤
      if j ≤ J then ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2 else ε₀ := fun j hj => by
    have hpj := hint_props j hj
    by_cases hjJ : j ≤ J
    · simp only [hjJ, ↓reduceIte]
      have hdom_j := mrU_dominates_all hM60 hα_pos hα_le1 hK₀_ge1 hu₀_dom j
      have hu_j : mrU M₀ α_max u₀ j = mrUI M₀ α_max u₀ a X J j := by simp [mrUI, hjJ]
      have hu_big : 36 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ ≤ mrUI M₀ α_max u₀ a X J j := by
        have hG_ge : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ mrG α_max (j + 1) := by
          unfold mrG; rw [le_div_iff₀ hα_pos]
          have hle : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((j + 1 + 3 : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : j + 1 ≤ j + 1 + 3)) 2
          nlinarith only [hα_pos, hα_le1, hle, sq_nonneg ((j + 1 : ℕ) : ℝ)]
        have hB_ge1 : 1 ≤ mrB M₀ (j + 1) := by linarith [mrB_ge_exp_sixty hM60 (j + 1), Real.add_one_le_exp (60 : ℝ)]
        have hG_ge1 : 1 ≤ mrG α_max (j + 1) := by linarith only [mrG_ge_one hα_pos hα_le1 (j + 1)]
        have h12 : mrG α_max (j + 1) ≤ (mrB M₀ (j + 1)) ^ 12 * (mrG α_max (j + 1)) ^ 12 := by
          have hB12 : 1 ≤ (mrB M₀ (j + 1)) ^ 12 := one_le_pow₀ hB_ge1
          have hG12 : mrG α_max (j + 1) ≤ (mrG α_max (j + 1)) ^ 12 := le_self_pow₀ hG_ge1 (by norm_num)
          linarith only [mul_le_mul hB12 hG12 (by linarith only [hG_ge1]) (by positivity)]
        rw [← hu_j]
        calc 36 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ = ((j + 1 : ℕ) : ℝ) ^ 2 * (36 * C₁₂ / ε₀) := by ring
          _ ≤ mrG α_max (j + 1) * K₀ := mul_le_mul hG_ge h36K (by positivity) (by positivity)
          _ ≤ ((mrB M₀ (j + 1)) ^ 12 * (mrG α_max (j + 1)) ^ 12) * K₀ := mul_le_mul_of_nonneg_right h12 (by positivity)
          _ ≤ mrU M₀ α_max u₀ j := hdom_j
      have hΔ_ge : 100 * C₁₂ * ((j + 1 : ℕ) : ℝ) ^ 2 / ε₀ ≤ (mrΔI C₁₂ ε₀ Δ_last J j : ℝ) := by
        simp only [mrΔI, hjJ, ↓reduceIte]
        exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ Δ_last)
      have hD_ge : 10 * ((62 + 200 * C_sub / ε₀) * ((j + 1 : ℕ) : ℝ) ^ 2 + 46) ≤ (mrDI M₀ D_last J j : ℝ) := by
        simp only [mrDI, hjJ, ↓reduceIte]; rw [← hM₀_eq]
        have h1 := Nat.le_ceil (10 * (M₀ * ((j + 1 : ℕ) : ℝ) ^ 2 + 46) + 10 * ((j + 1 : ℕ) : ℝ))
        have h2 : 10 * (M₀ * ((j + 1 : ℕ) : ℝ) ^ 2 + 46) ≤ (⌈10 * (M₀ * ((j + 1 : ℕ) : ℝ) ^ 2 + 46) + 10 * ((j + 1 : ℕ) : ℝ)⌉₊ : ℝ) := by
          linarith only [h1, show (0 : ℝ) ≤ 10 * ((j + 1 : ℕ) : ℝ) by positivity]
        exact h2.trans (by exact_mod_cast Nat.le_add_right _ 10)
      exact interior_interval_err_bound hC₁₂ hC_sub hε₀_pos hX_ge16 hT_le_X hpj.1 le_rfl rfl
        (by simp only [mrQI, mrVI, mrUI, hjJ, ↓reduceIte, mrV]; rw [hM₀_eq]) hu_big hΔ_ge hD_ge hpj.2.2.2.2.2.1
    · simp only [hjJ, ↓reduceIte]
      have hj_eq : j = J + 1 := by omega
      subst hj_eq
      have hu_L_big : 36 * C₁₂ / ε₀ ≤ mrUI M₀ α_max u₀ a X J (J + 1) := by
        have hP0_le : u₀ ≤ mrUI M₀ α_max u₀ a X J (J + 1) := by
          simp only [mrUI, show ¬ J + 1 ≤ J by omega, ↓reduceIte]
          have hm := mrU_mono hM60 hα_pos hα_le1 (by linarith only [hu₀_ge10]) (Nat.zero_le (J + 1))
          change u₀ ≤ mrU M₀ α_max u₀ (J + 1) at hm
          exact hm.trans hJ_le_a
        linarith only [h36K, hu₀_ge_K₀, hP0_le]
      have hDI_eq : mrDI M₀ D_last J (J + 1) = D_last := by simp [mrDI, show ¬ J + 1 ≤ J by omega]
      have hΔI_eq : mrΔI C₁₂ ε₀ Δ_last J (J + 1) = Δ_last := by simp [mrΔI, show ¬ J + 1 ≤ J by omega]
      rw [hDI_eq, hΔI_eq]
      exact last_interval_err_bound hC₁₂ hC_sub hε₀_pos hX_ge16 hT_le_X hpj.1 hM₀_eq.ge hB_last_eq
        hMub_eq rfl (by simp only [mrQI, mrVI, mrUI, show ¬ J + 1 ≤ J by omega, ↓reduceIte]; rw [hBu_X])
        hu_L_big hΔ_last_ge hD_last htail_last hδ_cof_le
  exact ⟨hΔI_ub, hint_props, herr_bd⟩

/-- Non-vacuity witness for `T3D_MR_Prop1Part8`. -/
example : mrUI 1 1 1 1 1 0 0 = 1 := by
  simp [mrUI, mrU]

end HardGapBarrier1.ShellLowerBound
