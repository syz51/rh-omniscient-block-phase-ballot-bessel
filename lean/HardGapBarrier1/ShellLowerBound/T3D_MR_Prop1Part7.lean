/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Dom

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 Assembly Helpers (`T3D_MR_Prop1Part7`)

Clean modular helpers extracted from `T3D_MR_Prop1.lean` to keep every file `<= 500` lines
and every declaration well within default heartbeat limits:
- `sixteen_three_Q_le_X_of_exp`: derives `16 * (3 * Q) ≤ X` from `Q = ⌊exp (B * u)⌋₊` and `Q^3 ≤ X`.
- `last_interval_err_bound`: Ramaré + `S_bad` + `S_many` error bound on the last interval `J + 1`.
- `mr16_prop1_step_ratios`: proves `v₂ / u₁`, `v₂ / u₂`, `αI` gap, and `u`/`v` order bounds
  for step `k → k + 1`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real

/-- If `10 ≤ u`, `exp 60 ≤ B`, `Q = ⌊exp (B * u)⌋₊`, and `Q^3 ≤ X`, then `16 * (3 * Q) ≤ X`. -/
lemma sixteen_three_Q_le_X_of_exp {u B X : ℝ} {Q : ℕ}
    (hu : 10 ≤ u) (hB : Real.exp 60 ≤ B) (hQ : Q = ⌊Real.exp (B * u)⌋₊)
    (hQ3 : (Q : ℝ) ^ 3 ≤ X) :
    16 * (3 * (Q : ℝ)) ≤ X := by
  have hfl := interval_floor_exp_props hu hB
  rw [← hQ] at hfl
  have hB61 : 61 ≤ B := by linarith [Real.add_one_le_exp (60 : ℝ)]
  have hBu : 610 ≤ B * u := by nlinarith only [hB61, hu]
  have hQ100 : (100 : ℝ) ≤ (Q : ℝ) := by
    have h1 := hfl.2.2.2.2.1
    have h2 : B * u + 1 ≤ Real.exp (B * u) := Real.add_one_le_exp (B * u)
    linarith only [h1, h2, hBu]
  have hsq : (48 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith only [hQ100]
  have hmul := mul_le_mul_of_nonneg_right hsq (by linarith only [hQ100] : 0 ≤ (Q : ℝ))
  have hcub : (Q : ℝ) ^ 2 * (Q : ℝ) = (Q : ℝ) ^ 3 := by ring
  linarith only [hmul, hcub, hQ3]

/-- Last-interval Ramaré + `S_bad` + `S_many` error bound `≤ ε₀`. -/
lemma last_interval_err_bound {C₁₂ C_sub M₀ B_last M_last_ub δ_cof ε₀ T X u_L : ℝ}
    {P_L Q_L D_last Δ_last : ℕ}
    (hC₁₂ : 0 < C₁₂) (hC_sub : 0 < C_sub) (hε₀ : 0 < ε₀) (hX : 16 ≤ X) (hTX : T ≤ X)
    (hu_L : 10 ≤ u_L) (hM₀ : 62 + 200 * C_sub / ε₀ ≤ M₀)
    (hBlast_eq : B_last = Real.exp M₀) (hMub_eq : M_last_ub = M₀ + 46)
    (hP_eq : P_L = ⌊Real.exp u_L⌋₊) (hQ_eq : Q_L = ⌊Real.exp (B_last * u_L)⌋₊)
    (hu_big : 36 * C₁₂ / ε₀ ≤ u_L) (hΔ_ge : 100 * C₁₂ / ε₀ ≤ (Δ_last : ℝ))
    (hD_last : 2 ≤ D_last)
    (htail_last : 2 * (D_last : ℝ) * (4 * M_last_ub) ^ D_last / (D_last.factorial : ℝ) ≤ δ_cof)
    (hδ_le : δ_cof ≤ ε₀ / (100 * C_sub)) :
    C₁₂ * ((T + 1) / X + 1) * (1 / (P_L : ℝ) + 1 / (Δ_last : ℝ)) +
    C_sub * ((T + 1) / X + 2) * (4 / (Real.log (Real.log (Q_L : ℝ) / Real.log (P_L : ℝ)) - 45)) +
    C_sub * ((T + 1) / X + 2) *
      (2 * (Real.log (Real.log (Q_L : ℝ) / Real.log (P_L : ℝ)) + 45) ^ D_last / (D_last.factorial : ℝ)) ≤ ε₀ := by
  have hX_pos : 0 < X := by linarith
  have hTX1 : (T + 1) / X + 1 ≤ 3 := by
    have : (T + 1) / X ≤ 2 := (div_le_iff₀ hX_pos).mpr (by linarith)
    linarith
  have hTX2 : (T + 1) / X + 2 ≤ 4 := by linarith
  have hM62 : 62 ≤ M₀ := by linarith [show 0 < 200 * C_sub / ε₀ by positivity]
  have hBlast_ge : Real.exp 60 ≤ B_last := by rw [hBlast_eq]; exact Real.exp_le_exp.mpr (by linarith)
  have hfl := interval_floor_exp_props hu_L hBlast_ge
  rw [← hP_eq, ← hQ_eq] at hfl
  have hlogB : Real.log B_last = M₀ := by rw [hBlast_eq, Real.log_exp]
  have hP_big : 18 * C₁₂ / ε₀ ≤ (P_L : ℝ) := by
    have hhalf : 18 * C₁₂ / ε₀ = (1 / 2 : ℝ) * (36 * C₁₂ / ε₀) := by ring
    linarith only [hfl.2.2.1, Real.add_one_le_exp u_L, hu_big, hhalf]
  have h1P : C₁₂ * ((T + 1) / X + 1) * (1 / (P_L : ℝ)) ≤ ε₀ / 6 := by
    calc _ ≤ C₁₂ * 3 * (1 / (18 * C₁₂ / ε₀)) := by gcongr
      _ = ε₀ / 6 := by field_simp [hC₁₂.ne', hε₀.ne']; ring
  have h1Δ : C₁₂ * ((T + 1) / X + 1) * (1 / (Δ_last : ℝ)) ≤ ε₀ / 6 := by
    calc _ ≤ C₁₂ * 3 * (1 / (100 * C₁₂ / ε₀)) := by gcongr
      _ = 3 * ε₀ / 100 := by field_simp [hC₁₂.ne', hε₀.ne']
      _ ≤ ε₀ / 6 := by linarith
  have hll_lo := hfl.2.2.2.2.2.2.2.2.2.2.1; rw [hlogB] at hll_lo
  have hll_hi := hfl.2.2.2.2.2.2.2.2.2.2.2; rw [hlogB] at hll_hi
  have hzero : C_sub * ((T + 1) / X + 2) * (4 / (Real.log (Real.log (Q_L : ℝ) / Real.log (P_L : ℝ)) - 45)) ≤ ε₀ / 3 := by
    have hlog_ge : 50 * C_sub / ε₀ ≤ Real.log (Real.log (Q_L : ℝ) / Real.log (P_L : ℝ)) - 45 := by
      have h4 : 200 * C_sub / ε₀ = 4 * (50 * C_sub / ε₀) := by ring
      have hpos : 0 ≤ 50 * C_sub / ε₀ := by positivity
      linarith only [hll_lo, hM₀, h4, hpos]
    have hlog_pos : 0 < Real.log (Real.log (Q_L : ℝ) / Real.log (P_L : ℝ)) - 45 :=
      lt_of_lt_of_le (by positivity) hlog_ge
    calc _ ≤ C_sub * 4 * (4 / (50 * C_sub / ε₀)) := by gcongr
      _ = 16 * ε₀ / 50 := by field_simp [hC_sub.ne', hε₀.ne']; ring
      _ ≤ ε₀ / 3 := by linarith
  have hmany : C_sub * ((T + 1) / X + 2) *
      (2 * (Real.log (Real.log (Q_L : ℝ) / Real.log (P_L : ℝ)) + 45) ^ D_last / (D_last.factorial : ℝ)) ≤ ε₀ / 3 := by
    have hlog_ub : Real.log (Real.log (Q_L : ℝ) / Real.log (P_L : ℝ)) + 45 ≤ M_last_ub := by
      rw [hMub_eq]; linarith only [hll_hi]
    have hlog_nn : 0 ≤ Real.log (Real.log (Q_L : ℝ) / Real.log (P_L : ℝ)) + 45 := by
      linarith only [hll_lo, hM62]
    have hMub_pos : 0 < M_last_ub := by rw [hMub_eq]; linarith only [hM62]
    have hpow : 2 * (Real.log (Real.log (Q_L : ℝ) / Real.log (P_L : ℝ)) + 45) ^ D_last / (D_last.factorial : ℝ) ≤
        ε₀ / (100 * C_sub) := by
      have h1 : (Real.log (Real.log (Q_L : ℝ) / Real.log (P_L : ℝ)) + 45) ^ D_last ≤ (4 * M_last_ub) ^ D_last :=
        pow_le_pow_left₀ hlog_nn (by linarith only [hlog_ub, hMub_pos]) D_last
      have h2 : 2 * (4 * M_last_ub) ^ D_last / (D_last.factorial : ℝ) ≤
          2 * (D_last : ℝ) * (4 * M_last_ub) ^ D_last / (D_last.factorial : ℝ) := by
        have hD1 : (1 : ℝ) ≤ (D_last : ℝ) := by exact_mod_cast (by omega : 1 ≤ D_last)
        have hpn : 0 ≤ (4 * M_last_ub) ^ D_last := pow_nonneg (by positivity) D_last
        have hmul := mul_le_mul_of_nonneg_right (by linarith only [hD1] : (2 : ℝ) ≤ 2 * (D_last : ℝ)) hpn
        exact div_le_div_of_nonneg_right hmul (by positivity)
      calc _ ≤ 2 * (4 * M_last_ub) ^ D_last / (D_last.factorial : ℝ) := by gcongr
        _ ≤ 2 * (D_last : ℝ) * (4 * M_last_ub) ^ D_last / (D_last.factorial : ℝ) := h2
        _ ≤ δ_cof := htail_last
        _ ≤ ε₀ / (100 * C_sub) := hδ_le
    calc _ ≤ C_sub * 4 * (ε₀ / (100 * C_sub)) := by gcongr
      _ = 4 * ε₀ / 100 := by field_simp [hC_sub.ne']
      _ ≤ ε₀ / 3 := by linarith
  linarith [show C₁₂ * ((T + 1) / X + 1) * (1 / (P_L : ℝ) + 1 / (Δ_last : ℝ)) =
    C₁₂ * ((T + 1) / X + 1) * (1 / (P_L : ℝ)) + C₁₂ * ((T + 1) / X + 1) * (1 / (Δ_last : ℝ)) by ring]

/-- Geometric ratio and gap inequalities for step `k → k + 1` in Proposition 1. -/
lemma mr16_prop1_step_ratios {M₀ B_last α_max u₀ a b X : ℝ} {J k : ℕ}
    (hM₀ : 60 ≤ M₀) (hBlast_eq : B_last = Real.exp M₀)
    (hα_pos : 0 < α_max) (hα_le1 : α_max ≤ 1) (hu₀_ge10 : 10 ≤ u₀)
    (hJ_le_a : mrU M₀ α_max u₀ (J + 1) ≤ a * Real.log X)
    (ha_lt_J2 : a * Real.log X < mrU M₀ α_max u₀ (J + 2))
    (hBu : B_last * (a * Real.log X) = b * Real.log X)
    (hkJ : k ≤ J) :
    let uI : ℕ → ℝ := fun j => if j ≤ J then mrU M₀ α_max u₀ j else a * Real.log X
    let vI : ℕ → ℝ := fun j => if j ≤ J then mrV M₀ α_max u₀ j else b * Real.log X
    let αI : ℕ → ℝ := fun j => if j ≤ J then α_max * (1 - 1 / ((j + 2 : ℕ) : ℝ)) else α_max
    0 < αI k ∧
    α_max / ((k + 3 : ℕ) : ℝ) ^ 2 ≤ αI (k + 1) - αI k ∧
    mrU M₀ α_max u₀ (k + 1) ≤ uI (k + 1) ∧
    uI (k + 1) ≤ mrU M₀ α_max u₀ (k + 2) ∧
    vI (k + 1) / uI (k + 1) ≤ mrB M₀ (k + 1) ∧
    vI (k + 1) / uI k ≤ (B_last + 1) * (mrB M₀ (k + 1)) ^ 2 * (mrG α_max (k + 1)) ^ 2 ∧
    vI k ≤ uI (k + 1) ∧
    uI (k + 1) ≤ vI (k + 1) := by
  intro uI vI αI
  have hBlast_ge1 : 1 ≤ B_last := by
    rw [hBlast_eq]; linarith [Real.add_one_le_exp M₀]
  have hu_k_ge10 : 10 ≤ mrU M₀ α_max u₀ k := by
    have h1 := mrU_mono hM₀ hα_pos hα_le1 (by linarith only [hu₀_ge10]) (Nat.zero_le k)
    simp only [mrU] at h1; linarith only [hu₀_ge10, h1]
  have hαk_pos : 0 < αI k := by
    simp only [αI, hkJ, ↓reduceIte]
    have h1 : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k + 2))
    nlinarith only [hα_pos, h1]
  have hδ_lo : α_max / ((k + 3 : ℕ) : ℝ) ^ 2 ≤ αI (k + 1) - αI k := by
    by_cases hk1J : k + 1 ≤ J
    · simp only [αI, hkJ, hk1J, ↓reduceIte]
      have hdiff : α_max * (1 - 1 / ((k + 1 + 2 : ℕ) : ℝ)) - α_max * (1 - 1 / ((k + 2 : ℕ) : ℝ)) =
          α_max / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
        have h3 : ((k + 1 + 2 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
        rw [h3]; field_simp [(by positivity : ((k + 2 : ℕ) : ℝ) ≠ 0), (by positivity : ((k + 3 : ℕ) : ℝ) ≠ 0)]
        push_cast; ring
      rw [hdiff]
      refine div_le_div_of_nonneg_left hα_pos.le (by positivity) ?_
      have hle : ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ k + 3)
      have hnn : (0 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hle, hnn]
    · simp only [αI, hkJ, hk1J, ↓reduceIte]
      have hdiff : α_max - α_max * (1 - 1 / ((k + 2 : ℕ) : ℝ)) = α_max / ((k + 2 : ℕ) : ℝ) := by ring
      rw [hdiff]
      refine div_le_div_of_nonneg_left hα_pos.le (by positivity) ?_
      have h1 : (1 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 3)
      have hle : ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ k + 3)
      nlinarith only [h1, hle]
  have hu₂_lo : mrU M₀ α_max u₀ (k + 1) ≤ uI (k + 1) := by
    by_cases hk1J : k + 1 ≤ J
    · simp [uI, hk1J]
    · have hk_eq : k = J := by omega
      subst hk_eq; simp [uI, hJ_le_a]
  have hu₂_hi : uI (k + 1) ≤ mrU M₀ α_max u₀ (k + 2) := by
    by_cases hk1J : k + 1 ≤ J
    · simp only [uI, hk1J, ↓reduceIte]
      exact mrU_mono hM₀ hα_pos hα_le1 (by linarith only [hu₀_ge10]) (by omega)
    · have hk_eq : k = J := by omega
      subst hk_eq; simp [uI, ha_lt_J2.le]
  have hu₂_ge10 : 10 ≤ uI (k + 1) := by
    have h1 := mrU_mono hM₀ hα_pos hα_le1 (by linarith only [hu₀_ge10]) (Nat.zero_le (k + 1))
    change u₀ ≤ mrU M₀ α_max u₀ (k + 1) at h1
    linarith only [hu₀_ge10, h1, hu₂_lo]
  have hB₂_le : vI (k + 1) / uI (k + 1) ≤ mrB M₀ (k + 1) := by
    by_cases hk1J : k + 1 ≤ J
    · simp only [vI, uI, hk1J, ↓reduceIte, mrV]
      rw [mul_div_cancel_right₀ _ (by
        have h1 := mrU_mono hM₀ hα_pos hα_le1 (by linarith only [hu₀_ge10]) (Nat.zero_le (k + 1))
        change u₀ ≤ mrU M₀ α_max u₀ (k + 1) at h1
        linarith only [hu₀_ge10, h1])]
    · simp only [vI, uI, hk1J, ↓reduceIte]
      rw [← hBu, mul_div_cancel_right₀ _ (by simp only [uI, hk1J, ↓reduceIte] at hu₂_ge10; linarith only [hu₂_ge10])]
      have h0 : mrB M₀ 0 = B_last := by rw [hBlast_eq]; unfold mrB; simp
      rw [← h0]; exact mrB_mono (by linarith only [hM₀]) (Nat.zero_le _)
  have hv₂_u₁ : vI (k + 1) / uI k ≤ (B_last + 1) * (mrB M₀ (k + 1)) ^ 2 * (mrG α_max (k + 1)) ^ 2 := by
    have hu1_eq : uI k = mrU M₀ α_max u₀ k := by simp [uI, hkJ]
    have hBk_le : mrB M₀ k ≤ mrB M₀ (k + 1) := mrB_mono (by linarith only [hM₀]) (by omega)
    have hGk_le : mrG α_max k ≤ mrG α_max (k + 1) := mrG_mono hα_pos (by omega)
    have hG1_ge1 : 1 ≤ mrG α_max (k + 1) := by linarith only [mrG_ge_one hα_pos hα_le1 (k + 1)]
    have hu_pos : 0 < uI k := by rw [hu1_eq]; linarith only [hu_k_ge10]
    by_cases hk1J : k + 1 ≤ J
    · have hrew : vI (k + 1) / uI k = mrB M₀ (k + 1) * mrG α_max k * mrB M₀ k := by
        simp only [vI, mrV, mrU, hu1_eq, hk1J, ↓reduceIte]
        field_simp [(by linarith only [hu_k_ge10] : mrU M₀ α_max u₀ k ≠ 0)]
      rw [hrew]
      have h1 : mrB M₀ (k + 1) * mrG α_max k * mrB M₀ k ≤ (mrB M₀ (k + 1)) ^ 2 * mrG α_max (k + 1) := by
        have hnn : 0 ≤ mrB M₀ (k + 1) := by unfold mrB; positivity
        have hnnG : 0 ≤ mrG α_max k := by unfold mrG; positivity
        calc mrB M₀ (k + 1) * mrG α_max k * mrB M₀ k = (mrB M₀ (k + 1) * mrB M₀ k) * mrG α_max k := by ring
          _ ≤ (mrB M₀ (k + 1) * mrB M₀ (k + 1)) * mrG α_max (k + 1) := by gcongr
          _ = _ := by ring
      have h2 : (mrB M₀ (k + 1)) ^ 2 * mrG α_max (k + 1) ≤ (B_last + 1) * (mrB M₀ (k + 1)) ^ 2 * (mrG α_max (k + 1)) ^ 2 := by
        have hsqB : 0 ≤ (mrB M₀ (k + 1)) ^ 2 := sq_nonneg _
        have hG2 : mrG α_max (k + 1) ≤ (mrG α_max (k + 1)) ^ 2 := le_self_pow₀ hG1_ge1 (by norm_num)
        have h3 : (mrB M₀ (k + 1)) ^ 2 * mrG α_max (k + 1) ≤ (mrB M₀ (k + 1)) ^ 2 * (mrG α_max (k + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hG2 hsqB
        have hBl1 : 1 ≤ B_last + 1 := by linarith only [hBlast_ge1]
        have h4 := mul_le_mul_of_nonneg_right hBl1 (mul_nonneg hsqB (sq_nonneg (mrG α_max (k + 1))))
        linarith only [h3, h4, show (B_last + 1) * ((mrB M₀ (k + 1)) ^ 2 * (mrG α_max (k + 1)) ^ 2) =
          (B_last + 1) * (mrB M₀ (k + 1)) ^ 2 * (mrG α_max (k + 1)) ^ 2 by ring]
      exact h1.trans h2
    · have hu2_div : uI (k + 1) / uI k ≤ (mrB M₀ (k + 1)) ^ 2 * (mrG α_max (k + 1)) ^ 2 := by
        have h1 : mrU M₀ α_max u₀ (k + 2) / uI k =
            mrG α_max (k + 1) * mrB M₀ (k + 1) * mrG α_max k * mrB M₀ k := by
          rw [hu1_eq]; simp only [mrU]
          field_simp [(by linarith only [hu_k_ge10] : mrU M₀ α_max u₀ k ≠ 0)]
        calc uI (k + 1) / uI k ≤ mrU M₀ α_max u₀ (k + 2) / uI k := div_le_div_of_nonneg_right hu₂_hi hu_pos.le
          _ = (mrB M₀ (k + 1) * mrB M₀ k) * (mrG α_max (k + 1) * mrG α_max k) := by rw [h1]; ring
          _ ≤ (mrB M₀ (k + 1) * mrB M₀ (k + 1)) * (mrG α_max (k + 1) * mrG α_max (k + 1)) := by
              have : 0 ≤ mrB M₀ k := by unfold mrB; positivity
              have : 0 ≤ mrB M₀ (k + 1) := by unfold mrB; positivity
              have : 0 ≤ mrG α_max k := by unfold mrG; positivity
              have : 0 ≤ mrG α_max (k + 1) := by unfold mrG; positivity
              gcongr
          _ = _ := by ring
      have hv_eq : vI (k + 1) = B_last * uI (k + 1) := by simp only [vI, uI, hk1J, ↓reduceIte, hBu]
      rw [hv_eq, mul_div_assoc]
      calc B_last * (uI (k + 1) / uI k) ≤ (B_last + 1) * ((mrB M₀ (k + 1)) ^ 2 * (mrG α_max (k + 1)) ^ 2) :=
            mul_le_mul (by linarith only [hBlast_ge1]) hu2_div (by positivity) (by linarith only [hBlast_ge1])
        _ = _ := by ring
  have hv1_le_u2 : vI k ≤ uI (k + 1) := by
    refine le_trans ?_ hu₂_lo
    simp only [vI, hkJ, ↓reduceIte, mrV, mrU]
    have hG : (1 : ℝ) ≤ mrG α_max k := by linarith only [mrG_ge_one hα_pos hα_le1 k]
    have hBnn : 0 ≤ mrB M₀ k := by unfold mrB; positivity
    have hmul := mul_le_mul_of_nonneg_right hG (mul_nonneg hBnn (by linarith only [hu_k_ge10]))
    linarith only [hmul, show mrG α_max k * (mrB M₀ k * mrU M₀ α_max u₀ k) = mrG α_max k * mrB M₀ k * mrU M₀ α_max u₀ k by ring]
  have hv2_ge : uI (k + 1) ≤ vI (k + 1) := by
    by_cases hk1J : k + 1 ≤ J
    · simp only [vI, uI, hk1J, ↓reduceIte, mrV]
      have hB1 : 1 ≤ mrB M₀ (k + 1) := by linarith [mrB_ge_exp_sixty hM₀ (k + 1), Real.add_one_le_exp (60 : ℝ)]
      have hu1 : 0 ≤ mrU M₀ α_max u₀ (k + 1) := by
        have h1 := mrU_mono hM₀ hα_pos hα_le1 (by linarith only [hu₀_ge10]) (Nat.zero_le (k + 1))
        change u₀ ≤ mrU M₀ α_max u₀ (k + 1) at h1
        linarith only [hu₀_ge10, h1]
      nlinarith only [hB1, hu1]
    · have hv_eq : vI (k + 1) = B_last * uI (k + 1) := by simp only [vI, uI, hk1J, ↓reduceIte, hBu]
      rw [hv_eq]; nlinarith only [hBlast_ge1, hu₂_ge10]
  exact ⟨hαk_pos, hδ_lo, hu₂_lo, hu₂_hi, hB₂_le, hv₂_u₁, hv1_le_u2, hv2_ge⟩

/-- Non-vacuity witness for `T3D_MR_Prop1Part7`. -/
example : 16 * (3 * (⌊Real.exp (Real.exp 60 * 10)⌋₊ : ℝ)) ≤ (⌊Real.exp (Real.exp 60 * 10)⌋₊ : ℝ) ^ 3 :=
  sixteen_three_Q_le_X_of_exp le_rfl le_rfl rfl le_rfl

end HardGapBarrier1.ShellLowerBound
