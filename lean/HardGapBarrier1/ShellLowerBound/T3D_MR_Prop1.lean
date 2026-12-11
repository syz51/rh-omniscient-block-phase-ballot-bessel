/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part9

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 under RH (`T3D_MR_Prop1`)

Proves `mr16_prop1_rh`: under `RiemannHypothesis`, for every modulus `q ≥ 1`, every Dirichlet
character `χ : DirichletCharacter ℂ q`, and every `ε > 0`, there exists `H₀ ≥ 4` such that for
every `H ≥ H₀` there exists `X₀ ≥ 16` such that for all `X ≥ X₀`:
`∫ t in Set.Icc (-(X / H)) (X / H), ‖muChiPoly χ X t‖ ^ 2 ≤ ε`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- **MR16 Proposition 1 under RH (`mr16_prop1_rh`):**
Under `RiemannHypothesis`, for every modulus `q ≥ 1`, every Dirichlet character
`χ : DirichletCharacter ℂ q`, and every `ε > 0`, there exists `H₀ ≥ 4` such that for every
`H ≥ H₀`, there exists `X₀ ≥ 16` such that for all `X ≥ X₀`:
`∫ t in Set.Icc (-(X / H)) (X / H), ‖muChiPoly χ X t‖ ^ 2 ≤ ε`. -/
theorem mr16_prop1_rh (hRH : RiemannHypothesis) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∀ ε : ℝ, 0 < ε →
      ∃ H₀ : ℝ, 4 ≤ H₀ ∧
        ∀ H : ℝ, H₀ ≤ H →
          ∃ X₀ : ℝ, 16 ≤ X₀ ∧
            ∀ X : ℝ, X₀ ≤ X →
              ∫ t in Set.Icc (-(X / H)) (X / H), ‖muChiPoly χ X t‖ ^ 2 ≤ ε := by
  obtain ⟨C_sub, hC_sub, hsub_mv⟩ := muChiSubPoly_l2_of_card_le
  obtain ⟨C₁₂, hC₁₂, hram_mv⟩ := ramare_decomp_l2_bound
  obtain ⟨C₁, hC₁, hfirst_mv⟩ := small_first_interval_l2_bound
  obtain ⟨C_step, hC_step, hstep_mv⟩ := small_next_interval_l2_bound
  obtain ⟨C_last, c_h, C_h, hClast, hch, hCh, hlast_mv⟩ := large_last_interval_l2_bound_rh hRH χ
  intro ε hε
  set ε₀ : ℝ := min (ε / 200) (1 / 100)
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by norm_num)
  have hε₀_le : ε₀ ≤ ε / 200 := min_le_left _ _
  set M₀ : ℝ := 62 + 200 * C_sub / ε₀
  have hM₀_ge : 62 ≤ M₀ := by dsimp only [M₀]; linarith [show 0 < 200 * C_sub / ε₀ by positivity]
  set Δ_last : ℕ := ⌈100 * C₁₂ / ε₀⌉₊ + 10
  have hΔ_last : 1 ≤ Δ_last := by omega
  have hΔ_last_ge : 100 * C₁₂ / ε₀ ≤ (Δ_last : ℝ) := by
    dsimp only [Δ_last]; exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 10)
  set B_last : ℝ := Real.exp M₀
  have hBlast_ge : Real.exp 60 ≤ B_last := Real.exp_le_exp.mpr (by linarith)
  have hBlast_ge1 : 1 ≤ B_last := by linarith [Real.add_one_le_exp (60 : ℝ)]
  set M_last_ub : ℝ := M₀ + 46
  have hMub_ge : Real.log B_last + 46 ≤ M_last_ub := by dsimp only [B_last, M_last_ub]; rw [Real.log_exp]
  have hMub_pos : 0 < M_last_ub := by dsimp only [M_last_ub]; linarith
  set δ_cof : ℝ := min (Real.sqrt (ε₀ / (16 * C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub)))
    (ε₀ / (100 * C_sub))
  have hδ_cof_pos : 0 < δ_cof := lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hcof_tot : C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub * (2 * δ_cof) ^ 2 * 2 ≤ ε₀ := by
    have hle_sq : δ_cof ^ 2 ≤ ε₀ / (16 * C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub) := by
      have h1 : δ_cof ≤ Real.sqrt (ε₀ / (16 * C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub)) := min_le_left _ _
      calc δ_cof ^ 2 ≤ (Real.sqrt (ε₀ / (16 * C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub))) ^ 2 :=
            pow_le_pow_left₀ hδ_cof_pos.le h1 2
        _ = ε₀ / (16 * C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub) := Real.sq_sqrt (by positivity)
    calc C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub * (2 * δ_cof) ^ 2 * 2
        = 8 * (C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub) * δ_cof ^ 2 := by ring
      _ ≤ 8 * (C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub) *
            (ε₀ / (16 * C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub)) :=
          mul_le_mul_of_nonneg_left hle_sq (by positivity)
      _ = ε₀ / 2 := by field_simp [hClast.ne', (by positivity : (Δ_last : ℝ) ≠ 0), (by positivity : B_last ≠ 0), hMub_pos.ne']; ring
      _ ≤ ε₀ := by linarith
  obtain ⟨D_last, hD_last, htail_last⟩ := exists_factorial_dominates (A := 4 * M_last_ub) (δ := δ_cof)
    (by linarith) hδ_cof_pos
  set b : ℝ := 1 / (2 * (D_last : ℝ))
  set a : ℝ := b / B_last
  set α_max : ℝ := a / 16
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hα_pos : 0 < α_max := by dsimp only [α_max]; positivity
  have hα_le1 : α_max ≤ 1 := by
    have hb1 : b ≤ 1 := by
      dsimp only [b]; rw [div_le_one (by positivity)]
      have hD2 : (2 : ℝ) ≤ (D_last : ℝ) := by exact_mod_cast hD_last
      linarith only [hD2]
    dsimp only [α_max, a]; linarith [div_le_self hb_pos.le hBlast_ge1]
  obtain ⟨X_last, hX_last_ge, hlast_ok⟩ := exists_last_interval_threshold hClast hch hCh hBlast_ge
    hD_last hΔ_last hMub_ge hδ_cof_pos hε₀_pos htail_last hcof_tot
  set K₀ : ℝ := mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last
  have hK₀_ge1 : 1 ≤ K₀ := by
    have h1 : (1 : ℝ) ≤ C_step + C₁ + C₁₂ + C_sub + 1 := by linarith
    have h2 : (1 : ℝ) ≤ B_last + 1 := by linarith
    have h3 : (1 : ℝ) ≤ (Δ_last : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Δ_last]
    have h4 : (1 : ℝ) ≤ 1 / α_max + 1 := by linarith [one_div_pos.mpr hα_pos]
    have h5 : (1 : ℝ) ≤ 1 / ε₀ + 1 := by linarith [one_div_pos.mpr hε₀_pos]
    have hp1 := one_le_pow₀ h1 (n := 4); have hp2 := one_le_pow₀ h2 (n := 8)
    have hp3 := one_le_pow₀ h3 (n := 4); have hp4 := one_le_pow₀ h4 (n := 8)
    have hp5 := one_le_pow₀ h5 (n := 4)
    dsimp only [K₀]; unfold mrK0
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ (1000000000000 : ℝ) * (C_step + C₁ + C₁₂ + C_sub + 1) ^ 4 * (B_last + 1) ^ 8 *
          ((Δ_last : ℝ) + 1) ^ 4 * (1 / α_max + 1) ^ 8 * (1 / ε₀ + 1) ^ 4 := by
        have hc : (1 : ℝ) ≤ 1000000000000 := by norm_num
        gcongr
  set u_min : ℝ := (mrB M₀ 26) ^ 12 * (mrG α_max 26) ^ 12 * K₀ + 1000
  set H₀ : ℝ := max 100 (Real.exp (2 * B_last * u_min))
  refine ⟨H₀, le_trans (by norm_num) (le_max_left _ _), fun H hH => ?_⟩
  have hH_ge100 : 100 ≤ H := (le_max_left _ _).trans hH
  have hH_pos : 0 < H := by linarith
  set u₀ : ℝ := Real.log H / (2 * B_last)
  have hu₀_ge : u_min ≤ u₀ := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hH)
    rw [Real.log_exp] at h1
    dsimp only [u₀]; rw [le_div_iff₀ (by positivity)]; linarith
  have hu₀_dom : (mrB M₀ 26) ^ 12 * (mrG α_max 26) ^ 12 * K₀ ≤ u₀ := by linarith
  have hu₀_ge_K₀ : K₀ ≤ u₀ := by
    have hB : 1 ≤ mrB M₀ 26 := by linarith [mrB_ge_exp_sixty (by linarith : 60 ≤ M₀) 26, Real.add_one_le_exp (60 : ℝ)]
    have hG : 1 ≤ mrG α_max 26 := by linarith [mrG_ge_one hα_pos hα_le1 26]
    have hB12 : (1 : ℝ) ≤ (mrB M₀ 26) ^ 12 := one_le_pow₀ hB
    have hG12 : (1 : ℝ) ≤ (mrG α_max 26) ^ 12 := one_le_pow₀ hG
    have h12 : (1 : ℝ) ≤ (mrB M₀ 26) ^ 12 * (mrG α_max 26) ^ 12 := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (mrB M₀ 26) ^ 12 * (mrG α_max 26) ^ 12 := by gcongr
    linarith only [mul_le_mul_of_nonneg_right h12 (by linarith only [hK₀_ge1] : 0 ≤ K₀), hu₀_dom]
  have hu₀_ge10 : 10 ≤ u₀ := by
    have : 0 ≤ (mrB M₀ 26) ^ 12 * (mrG α_max 26) ^ 12 * K₀ := by unfold mrB mrG; positivity
    linarith only [this, hu₀_ge]
  have hBu₀ : B_last * u₀ = (1 / 2 : ℝ) * Real.log H := by
    dsimp only [u₀]; field_simp [(Real.exp_pos M₀).ne']
  set X₀ : ℝ := max X_last (max (H ^ 2) (Real.exp (mrU M₀ α_max u₀ 1 / a + 10)))
  refine ⟨X₀, le_trans (by norm_num) (hX_last_ge.trans (le_max_left _ _)), fun X hX => ?_⟩
  have hX_last : X_last ≤ X := (le_max_left _ _).trans hX
  have hX_geH2 : H ^ 2 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX_ge16 : 16 ≤ X := by nlinarith only [hH_ge100, hX_geH2]
  have hX_pos : 0 < X := by linarith only [hX_ge16]
  have hlogX_mrU1 : mrU M₀ α_max u₀ 1 ≤ a * Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
    rw [Real.log_exp] at h1
    rw [mul_comm]; exact (div_le_iff₀ ha_pos).mp (by linarith only [h1])
  have hXH_ge1 : 1 ≤ X / H := by rw [one_le_div hH_pos]; nlinarith only [hH_ge100, hX_geH2]
  obtain ⟨𝒯₁, 𝒯₂, h1_bd, h1_sep, h2_bd, h2_sep, hint_le⟩ :=
    integral_sq_le_two_well_spaced (muChiPoly χ X) (continuous_muChiPoly χ X) hXH_ge1
  set T : ℝ := X / H + 2
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  have hT_le_X9 : T ≤ X / 9 := by
    have hdiv := div_le_div_of_nonneg_left hX_pos.le (by norm_num : (0 : ℝ) < 100) hH_ge100
    dsimp only [T]; linarith only [hdiv, hX_ge16, hX_last, hX_last_ge]
  have hT_le_X : T ≤ X := by linarith only [hT_le_X9, hX_ge16]
  set S_X : Finset ℕ := (Finset.range (⌈a * Real.log X⌉₊ + 2)).filter (fun j => mrU M₀ α_max u₀ (j + 1) ≤ a * Real.log X)
  have h0_in_SX : 0 ∈ S_X := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlogX_mrU1⟩
  set J : ℕ := S_X.max' ⟨0, h0_in_SX⟩
  have hJ_le_a : mrU M₀ α_max u₀ (J + 1) ≤ a * Real.log X := (Finset.mem_filter.mp (Finset.max'_mem S_X ⟨0, h0_in_SX⟩)).2
  have ha_lt_J2 : a * Real.log X < mrU M₀ α_max u₀ (J + 2) := by
    by_contra hle; push Not at hle
    have hM60 : 60 ≤ M₀ := by linarith only [hM₀_ge]
    have h2pow := mrU_ge_two_pow hM60 hα_pos hα_le1 (by linarith only [hu₀_ge10]) (J + 2)
    have hlt_pow : ((J + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (J + 2) := by
      exact_mod_cast (lt_trans (by omega) Nat.lt_two_pow_self : J + 1 < 2 ^ (J + 2))
    have hJ1_in : J + 1 ∈ S_X := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hle⟩
      have h2pow' : (2 : ℝ) ^ (J + 2) ≤ mrU M₀ α_max u₀ (J + 2) := by
        nlinarith only [h2pow, hu₀_ge10, show (0 : ℝ) ≤ (2 : ℝ) ^ (J + 2) by positivity]
      have h1 : ((J + 1 : ℕ) : ℝ) < a * Real.log X := by linarith only [hlt_pow, h2pow', hle]
      have h1' : (J : ℝ) + 1 < a * Real.log X := by simpa [Nat.cast_add, Nat.cast_one] using h1
      have : ((J + 1 : ℕ) : ℝ) < ((⌈a * Real.log X⌉₊ + 2 : ℕ) : ℝ) := by
        push_cast; linarith only [h1', Nat.le_ceil (a * Real.log X)]
      exact_mod_cast this
    have := Finset.le_max' S_X (J + 1) hJ1_in; omega
  have hBu_X : B_last * (a * Real.log X) = b * Real.log X := by dsimp only [a]; field_simp [(Real.exp_pos M₀).ne']
  have hlast_props := hlast_ok X hX_last
  have hsingle_T : ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T) →
      (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ 𝒯, ‖muChiPoly χ X t‖ ^ 2 ≤ ε / 2 := fun 𝒯 h𝒯_bd h𝒯_sep =>
    mr16_prop1_on_sep χ hC_sub hC₁₂ hC₁ hC_step hε hε₀_pos hε₀_le rfl hM₀_ge hΔ_last hΔ_last_ge
      rfl hBlast_ge hBlast_ge1 rfl (min_le_right _ _) hD_last htail_last hBu_X
      hα_pos hα_le1 rfl hK₀_ge1 hu₀_dom hu₀_ge_K₀ hu₀_ge10 hBu₀ hH_ge100 hX_geH2 hX_ge16
      rfl hT_nn hT_le_X9 hT_le_X hJ_le_a ha_lt_J2
      (fun X' T' hX' hT' A hA 𝒯' hb hs => hsub_mv χ hX' hT' A hA 𝒯' hb hs)
      (fun P' Q' D' Δ' X' T' hP' hPQ' hD' hΔ' hX' hQX' hT' 𝒯' hb hs => hram_mv χ P' Q' D' Δ' X' T' hP' hPQ' hD' hΔ' hX' hQX' hT' 𝒯' hb hs)
      (fun P' Q' D' Δ' X' T' α' hP' hPQ' hD' hΔ' hX' hQX' hT' hα' 𝒯' hb hs hg => hfirst_mv χ P' Q' D' Δ' X' T' α' hP' hPQ' hD' hΔ' hX' hQX' hT' hα' 𝒯' hb hs hg)
      (fun P1 Q1 P2 Q2 D2 Δ1 Δ2 X' T' α1 α2 hP1 hPQ1 hP2 hPQ2 hQP hD2 hΔ1 hΔ2 hX' hQ2X hT' hTX hα1 hαlt 𝒯' hb hs hg hng =>
        hstep_mv χ P1 Q1 P2 Q2 D2 Δ1 Δ2 X' T' α1 α2 hP1 hPQ1 hP2 hPQ2 hQP hD2 hΔ1 hΔ2 hX' hQ2X hT' hTX hα1 hαlt 𝒯' hb hs hg hng)
      hlast_mv hlast_props.1 hlast_props.2.1 hlast_props.2.2.1 hlast_props.2.2.2.1 hlast_props.2.2.2.2
      hClast 𝒯 h𝒯_bd h𝒯_sep
  calc ∫ t in Set.Icc (-(X / H)) (X / H), ‖muChiPoly χ X t‖ ^ 2
      ≤ (∑ t ∈ 𝒯₁, ‖muChiPoly χ X t‖ ^ 2) + ∑ t ∈ 𝒯₂, ‖muChiPoly χ X t‖ ^ 2 := hint_le
    _ ≤ ε / 2 + ε / 2 := add_le_add (hsingle_T 𝒯₁ h1_bd h1_sep) (hsingle_T 𝒯₂ h2_bd h2_sep)
    _ = ε := by ring

/-- Non-vacuity witness for `T3D_MR_Prop1`. -/
example (hRH : RiemannHypothesis) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧
      ∀ H : ℝ, H₀ ≤ H →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            ∫ t in Set.Icc (-(X / H)) (X / H), ‖muChiPoly (1 : DirichletCharacter ℂ 1) X t‖ ^ 2 ≤ 1 :=
  mr16_prop1_rh hRH (1 : DirichletCharacter ℂ 1) 1 zero_lt_one

end HardGapBarrier1.ShellLowerBound
