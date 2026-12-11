/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part8

set_option autoImplicit false

/-!
# Track 3D — MR16 Proposition 1 Part 9: Partition & Sum Assembly (`T3D_MR_Prop1Part9`)

Splits the separated-set bound of `mr16_prop1_rh` into three compact lemmas:
1. `mr16_prop1_T_part_bound`: bounds `∑_{t ∈ T_part j} ‖muChiPoly χ X t‖²` for each `j < J + 2`.
2. `mr16_prop1_U_part_bound`: bounds `∑_{t ∈ U_part} ‖muChiPoly χ X t‖² ≤ 8 * ε₀`.
3. `mr16_prop1_on_sep`: combines `finset_partition_first` with the two bounds to prove `≤ ε / 2`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- Threshold exponent sequence `αI α_max J j`. -/
noncomputable def mrAlphaI (α_max : ℝ) (J j : ℕ) : ℝ :=
  if j ≤ J then α_max * (1 - 1 / ((j + 2 : ℕ) : ℝ)) else α_max

/-- Good predicate on interval `j`: all prime buckets satisfy the `-α_j` power bound. -/
def mrGood {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (C₁₂ ε₀ M₀ α_max u₀ a b X : ℝ) (Δ_last J j : ℕ) (t : ℝ) : Prop :=
  ∀ r ∈ Finset.range (bucketCount (mrPI M₀ α_max u₀ a X J j) (mrQI M₀ α_max u₀ b X J j) (mrΔI C₁₂ ε₀ Δ_last J j)),
    ‖primeBucketPoly χ (mrPI M₀ α_max u₀ a X J j) (mrQI M₀ α_max u₀ b X J j) (mrΔI C₁₂ ε₀ Δ_last J j) r t‖ ≤
      (bucketLeft (mrPI M₀ α_max u₀ a X J j) (mrΔI C₁₂ ε₀ Δ_last J j) r) ^ (-mrAlphaI α_max J j)

/-- Bound on `T_part j` for any `j < J + 2`. -/
private lemma mr16_prop1_T_part_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {C_sub C₁₂ C₁ C_step ε₀ M₀ B_last b a α_max K₀ u₀ H X T : ℝ} {Δ_last D_last J j : ℕ}
    (hC_sub : 0 < C_sub) (hC₁₂ : 0 < C₁₂) (hC₁ : 0 < C₁) (hC_step : 0 < C_step)
    (hε₀_pos : 0 < ε₀) (hM60 : 60 ≤ M₀) (hB_last_eq : B_last = Real.exp M₀)
    (hBlast_ge : Real.exp 60 ≤ B_last) (hBlast_ge1 : 1 ≤ B_last)
    (hBu_X : B_last * (a * Real.log X) = b * Real.log X)
    (hα_pos : 0 < α_max) (hα_le1 : α_max ≤ 1)
    (hK₀_eq : K₀ = mrK0 C_step C₁ C₁₂ C_sub B_last α_max ε₀ Δ_last) (hK₀_ge1 : 1 ≤ K₀)
    (hu₀_dom : (mrB M₀ 26) ^ 12 * (mrG α_max 26) ^ 12 * K₀ ≤ u₀)
    (hu₀_ge_K₀ : K₀ ≤ u₀) (hu₀_ge10 : 10 ≤ u₀) (hBu₀ : B_last * u₀ = (1 / 2 : ℝ) * Real.log H)
    (hH_ge100 : 100 ≤ H) (hX_geH2 : H ^ 2 ≤ X) (hX_ge16 : 16 ≤ X)
    (hT_eq : T = X / H + 2) (hT_nn : 0 ≤ T) (hT_le_X : T ≤ X)
    (hJ_le_a : mrU M₀ α_max u₀ (J + 1) ≤ a * Real.log X)
    (ha_lt_J2 : a * Real.log X < mrU M₀ α_max u₀ (J + 2))
    (hΔI_ub : ∀ j' < J + 2, (mrΔI C₁₂ ε₀ Δ_last J j' : ℝ) ≤
      200 * (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) * ((j' + 1 : ℕ) : ℝ) ^ 2)
    (hint_props : ∀ j' < J + 2,
      10 ≤ mrUI M₀ α_max u₀ a X J j' ∧ Real.exp 60 ≤ mrBI M₀ B_last J j' ∧
      mrVI M₀ α_max u₀ b X J j' = mrBI M₀ B_last J j' * mrUI M₀ α_max u₀ a X J j' ∧
      4 ≤ mrPI M₀ α_max u₀ a X J j' ∧ mrPI M₀ α_max u₀ a X J j' ≤ mrQI M₀ α_max u₀ b X J j' ∧
      1 ≤ mrDI M₀ D_last J j' ∧ 1 ≤ mrΔI C₁₂ ε₀ Δ_last J j' ∧
      (mrQI M₀ α_max u₀ b X J j' : ℝ) ^ 3 ≤ X ∧
      60 ≤ Real.log (Real.log (mrQI M₀ α_max u₀ b X J j' : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J j' : ℝ)) ∧
      16 * (3 * (mrQI M₀ α_max u₀ b X J j' : ℝ)) ≤ X)
    (herr_bd : ∀ j' < J + 2,
      C₁₂ * ((T + 1) / X + 1) * (1 / (mrPI M₀ α_max u₀ a X J j' : ℝ) + 1 / (mrΔI C₁₂ ε₀ Δ_last J j' : ℝ)) +
      C_sub * ((T + 1) / X + 2) * (4 / (Real.log (Real.log (mrQI M₀ α_max u₀ b X J j' : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J j' : ℝ)) - 45)) +
      C_sub * ((T + 1) / X + 2) * (2 * (Real.log (Real.log (mrQI M₀ α_max u₀ b X J j' : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J j' : ℝ)) + 45) ^ (mrDI M₀ D_last J j') / ((mrDI M₀ D_last J j').factorial : ℝ)) ≤
      if j' ≤ J then ε₀ / ((j' + 1 : ℕ) : ℝ) ^ 2 else ε₀)
    (hsub_mv : ∀ (X' T' : ℝ), 16 ≤ X' → 0 ≤ T' → ∀ A ⊆ Finset.Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊,
      ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') → (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ 𝒯, ‖muChiSubPoly χ A t‖ ^ 2 ≤ C_sub * ((T' + 1) / X' + 2) * ((A.card : ℝ) / X'))
    (hram_mv : ∀ (P Q D Δ : ℕ) (X' T' : ℝ), 2 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X' →
      (Q : ℝ) ≤ X' / 4 → 0 ≤ T' → ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') →
      (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      let S := (Finset.Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun n => 1 ≤ omegaIcc P Q n ∧ omegaIcc P Q n ≤ D)
      ∑ t ∈ 𝒯, ‖muChiSubPoly χ S t -
        (∑ r ∈ Finset.range (bucketCount P Q Δ),
          primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X' Δ r t)‖ ^ 2 ≤
        C₁₂ * ((T' + 1) / X' + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ)))
    (hfirst_mv : ∀ (P Q D Δ : ℕ) (X' T' α : ℝ), 2 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X' →
      16 * (3 * (Q : ℝ)) ≤ X' → 0 ≤ T' → 0 < α → ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') →
      (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ 𝒯, ∀ r ∈ Finset.range (bucketCount P Q Δ),
        ‖primeBucketPoly χ P Q Δ r t‖ ≤ (bucketLeft P Δ r) ^ (-α)) →
      ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range (bucketCount P Q Δ),
        primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X' Δ r t‖ ^ 2 ≤
        C₁ * ((bucketCount P Q Δ : ℝ) ^ 2) * (P : ℝ) ^ (-2 * α) *
          ((T' + 1) * (3 * (Q : ℝ)) / X' + 2))
    (hstep_mv : ∀ (P₁ Q₁ P₂ Q₂ D₂ Δ₁ Δ₂ : ℕ) (X' T' α₁ α₂ : ℝ),
      4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ → 3 * Q₁ ≤ P₂ → 1 ≤ D₂ → 1 ≤ Δ₁ → 1 ≤ Δ₂ →
      16 ≤ X' → 16 * (3 * (Q₂ : ℝ)) ≤ X' → 0 ≤ T' → T' ≤ X' → 0 < α₁ → α₁ < α₂ →
      ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') → (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ 𝒯, ∀ r ∈ Finset.range (bucketCount P₂ Q₂ Δ₂),
        ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ≤ (bucketLeft P₂ Δ₂ r) ^ (-α₂)) →
      (∀ t ∈ 𝒯, ∃ r' ∈ Finset.range (bucketCount P₁ Q₁ Δ₁),
        (bucketLeft P₁ Δ₁ r') ^ (-α₁) < ‖primeBucketPoly χ P₁ Q₁ Δ₁ r' t‖) →
      let Lmax : ℕ := ⌈Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ)⌉₊ + 1
      ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range (bucketCount P₂ Q₂ Δ₂),
        primeBucketPoly χ P₂ Q₂ Δ₂ r t * cofactorBucketPoly χ P₂ Q₂ D₂ X' Δ₂ r t‖ ^ 2 ≤
        C_step * ((bucketCount P₂ Q₂ Δ₂ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ₁ : ℝ) *
          ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
          (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) *
          (P₂ : ℝ) ^ (-2 * (α₂ - α₁)))
    (𝒯 : Finset ℝ) (h𝒯_bd : ∀ t ∈ 𝒯, |t| ≤ T)
    (h𝒯_sep : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    (hj_lt : j < J + 2) :
    let Tj := 𝒯.filter (fun t => mrGood χ C₁₂ ε₀ M₀ α_max u₀ a b X Δ_last J j t ∧
      ∀ i < j, ¬ mrGood χ C₁₂ ε₀ M₀ α_max u₀ a b X Δ_last J i t)
    ∑ t ∈ Tj, ‖muChiPoly χ X t‖ ^ 2 ≤
      8 * ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2 + (if j ≤ J then 0 else 4 * ε₀) := by
  intro Tj
  have hpj := hint_props j hj_lt
  have hsp := muChiPoly_ramare_split_le χ hC_sub hsub_mv hram_mv
    hpj.2.2.2.1 hpj.2.2.2.2.1 hpj.2.2.2.2.2.1 hpj.2.2.2.2.2.2.1 hX_ge16 hpj.2.2.2.2.2.2.2.1 hpj.2.2.2.2.2.2.2.2.1 hT_nn
    (𝒯' := Tj)
    (fun t ht => h𝒯_bd t (Finset.mem_filter.mp ht).1)
    (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne)
  have herrj := herr_bd j hj_lt
  have hmain : ∑ t ∈ Tj, ‖∑ r ∈ Finset.range (bucketCount (mrPI M₀ α_max u₀ a X J j) (mrQI M₀ α_max u₀ b X J j) (mrΔI C₁₂ ε₀ Δ_last J j)),
        primeBucketPoly χ (mrPI M₀ α_max u₀ a X J j) (mrQI M₀ α_max u₀ b X J j) (mrΔI C₁₂ ε₀ Δ_last J j) r t *
        cofactorBucketPoly χ (mrPI M₀ α_max u₀ a X J j) (mrQI M₀ α_max u₀ b X J j) (mrDI M₀ D_last J j) X (mrΔI C₁₂ ε₀ Δ_last J j) r t‖ ^ 2 ≤
      ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2 := by
    cases j with
    | zero =>
        have hα0_eq : mrAlphaI α_max J 0 = α_max / 2 := by simp [mrAlphaI]; ring
        have hmv0 := hfirst_mv (mrPI M₀ α_max u₀ a X J 0) (mrQI M₀ α_max u₀ b X J 0) (mrDI M₀ D_last J 0)
          (mrΔI C₁₂ ε₀ Δ_last J 0) X T (mrAlphaI α_max J 0)
          (by have := hpj.2.2.2.1; omega) hpj.2.2.2.2.1 hpj.2.2.2.2.2.1 hpj.2.2.2.2.2.2.1 hX_ge16 hpj.2.2.2.2.2.2.2.2.2 hT_nn
          (by rw [hα0_eq]; positivity) Tj
          (fun t ht => h𝒯_bd t (Finset.mem_filter.mp ht).1)
          (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne)
          (fun t ht => (Finset.mem_filter.mp ht).2.1)
        have hΔ0_bd : (mrΔI C₁₂ ε₀ Δ_last J 0 : ℝ) ≤ 200 * (C_step + C₁ + C₁₂ + C_sub + 1) * ((Δ_last : ℝ) + 1) * (1 / ε₀ + 1) := by
          simpa using hΔI_ub 0 (by omega)
        have hdom0 := first_dom_of_K0 hC_step hC₁ hC₁₂ hC_sub hBlast_ge1 hα_pos hε₀_pos hΔ0_bd (hK₀_eq ▸ hu₀_ge_K₀)
        have hdec := first_interval_decay (P₀ := mrPI M₀ α_max u₀ a X J 0) (Q₀ := mrQI M₀ α_max u₀ b X J 0) (α₀ := mrAlphaI α_max J 0)
          hu₀_ge10 hBlast_ge (by rw [hα0_eq]; positivity) hC₁ hε₀_pos
          hpj.2.2.2.2.2.2.1 (by linarith only [hH_ge100]) hX_geH2 (by simp [mrPI, mrUI, mrU])
          (by simp [mrQI, mrVI, mrV, mrU, mrB, hB_last_eq]) hBu₀ (by rw [hα0_eq]; exact hdom0)
        rw [hT_eq] at hmv0; simpa using hmv0.trans hdec
    | succ k =>
        have hkJ : k ≤ J := by omega
        have hpk := hint_props k (by omega)
        obtain ⟨hαk_pos, hδ_lo, hu₂_lo, hu₂_hi, hB₂_le, hv₂_u₁, hv1_le_u2, hv2_ge⟩ :=
          mr16_prop1_step_ratios hM60 hB_last_eq hα_pos hα_le1 hu₀_ge10 hJ_le_a ha_lt_J2 hBu_X hkJ
        have hα_lt : mrAlphaI α_max J k < mrAlphaI α_max J (k + 1) := by
          by_cases hk1J : k + 1 ≤ J
          · simp only [mrAlphaI, hkJ, hk1J, ↓reduceIte]
            have hinv : (1 : ℝ) / ((k + 1 + 2 : ℕ) : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) :=
              one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast (by omega : k + 2 < k + 1 + 2))
            nlinarith only [hα_pos, hinv]
          · simp only [mrAlphaI, hkJ, hk1J, ↓reduceIte]
            have hpos : 0 < (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by positivity
            nlinarith only [hα_pos, hpos]
        have hdom_k := mrU_dominates_all hM60 hα_pos hα_le1 hK₀_ge1 hu₀_dom k
        have hstep_dom := step_dom_of_K0 (u₁ := mrUI M₀ α_max u₀ a X J k) (v₁ := mrVI M₀ α_max u₀ b X J k)
          hC_step hC₁ hC₁₂ hC_sub hM60 hBlast_ge1 hα_pos hα_le1 hε₀_pos (by simp [mrUI, hkJ]) (by simp [mrVI, hkJ])
          hu₂_lo hu₂_hi hB₂_le hv₂_u₁ hδ_lo le_rfl (hΔI_ub k (by omega)) (hΔI_ub (k + 1) (by omega))
          (by rw [← hK₀_eq]; exact hdom_k) hpk.1 hv2_ge
        have hnot_good : ∀ t ∈ Tj,
            ∃ r' ∈ Finset.range (bucketCount (mrPI M₀ α_max u₀ a X J k) (mrQI M₀ α_max u₀ b X J k) (mrΔI C₁₂ ε₀ Δ_last J k)),
              (bucketLeft (mrPI M₀ α_max u₀ a X J k) (mrΔI C₁₂ ε₀ Δ_last J k) r') ^ (-mrAlphaI α_max J k) <
                ‖primeBucketPoly χ (mrPI M₀ α_max u₀ a X J k) (mrQI M₀ α_max u₀ b X J k) (mrΔI C₁₂ ε₀ Δ_last J k) r' t‖ := fun t ht => by
          have hng := (Finset.mem_filter.mp ht).2.2 k (by omega)
          unfold mrGood at hng; push Not at hng; exact hng
        have hmv_k := hstep_mv (mrPI M₀ α_max u₀ a X J k) (mrQI M₀ α_max u₀ b X J k)
          (mrPI M₀ α_max u₀ a X J (k + 1)) (mrQI M₀ α_max u₀ b X J (k + 1))
          (mrDI M₀ D_last J (k + 1)) (mrΔI C₁₂ ε₀ Δ_last J k) (mrΔI C₁₂ ε₀ Δ_last J (k + 1))
          X T (mrAlphaI α_max J k) (mrAlphaI α_max J (k + 1)) hpk.2.2.2.1 hpk.2.2.2.2.1 hpj.2.2.2.1 hpj.2.2.2.2.1 hstep_dom.2.1
          hpj.2.2.2.2.2.1 hpk.2.2.2.2.2.2.1 hpj.2.2.2.2.2.2.1 hX_ge16 hpj.2.2.2.2.2.2.2.2.2 hT_nn hT_le_X
          hαk_pos hα_lt Tj
          (fun t ht => h𝒯_bd t (Finset.mem_filter.mp ht).1)
          (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne)
          (fun t ht => (Finset.mem_filter.mp ht).2.1) hnot_good
        have hdec_k := step_decay_of_exp_dom (u₁ := mrUI M₀ α_max u₀ a X J k) (v₁ := mrVI M₀ α_max u₀ b X J k)
          (u₂ := mrUI M₀ α_max u₀ a X J (k + 1)) (v₂ := mrVI M₀ α_max u₀ b X J (k + 1))
          hpk.1 (by
            rw [hpk.2.2.1]; have hB1 : 1 ≤ mrBI M₀ B_last J k := by linarith [hpk.2.1, Real.add_one_le_exp (60 : ℝ)]
            nlinarith only [hB1, hpk.1])
          hpj.1 hv2_ge hv1_le_u2 rfl rfl rfl rfl hpk.2.2.2.2.2.2.1 hpj.2.2.2.2.2.2.1
          (sub_pos.mpr hα_lt) hC_step (by positivity) hstep_dom.1 hstep_dom.2.2
        exact hmv_k.trans hdec_k
  have h8eq : 4 * (ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2) + 4 * (ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2) =
      8 * ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2 := by ring
  have hnn_e : 0 ≤ ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
  by_cases hjJ : j ≤ J
  · simp only [hjJ, ↓reduceIte] at herrj ⊢; linarith only [hsp, hmain, herrj, h8eq]
  · simp only [hjJ, ↓reduceIte] at herrj ⊢; linarith only [hsp, hmain, herrj, h8eq, hnn_e]

/-- Bound on the final bad set `U_part`. -/
private lemma mr16_prop1_U_part_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {C_sub C₁₂ C_last c_h C_h ε₀ M₀ B_last b a α_max u₀ X T : ℝ} {Δ_last D_last J : ℕ}
    (hC_sub : 0 < C_sub) (hα_pos : 0 < α_max) (hX_ge16 : 16 ≤ X)
    (hT_nn : 0 ≤ T) (hT_le_X9 : T ≤ X / 9) (hT_le_X : T ≤ X)
    (hClast : 0 < C_last)
    (hpL : 10 ≤ mrUI M₀ α_max u₀ a X J (J + 1) ∧ Real.exp 60 ≤ mrBI M₀ B_last J (J + 1) ∧
      mrVI M₀ α_max u₀ b X J (J + 1) = mrBI M₀ B_last J (J + 1) * mrUI M₀ α_max u₀ a X J (J + 1) ∧
      4 ≤ mrPI M₀ α_max u₀ a X J (J + 1) ∧ mrPI M₀ α_max u₀ a X J (J + 1) ≤ mrQI M₀ α_max u₀ b X J (J + 1) ∧
      1 ≤ mrDI M₀ D_last J (J + 1) ∧ 1 ≤ mrΔI C₁₂ ε₀ Δ_last J (J + 1) ∧
      (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ) ^ 3 ≤ X ∧
      60 ≤ Real.log (Real.log (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J (J + 1) : ℝ)) ∧
      16 * (3 * (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ)) ≤ X)
    (herrL : C₁₂ * ((T + 1) / X + 1) * (1 / (mrPI M₀ α_max u₀ a X J (J + 1) : ℝ) + 1 / (mrΔI C₁₂ ε₀ Δ_last J (J + 1) : ℝ)) +
      C_sub * ((T + 1) / X + 2) * (4 / (Real.log (Real.log (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J (J + 1) : ℝ)) - 45)) +
      C_sub * ((T + 1) / X + 2) * (2 * (Real.log (Real.log (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ) / Real.log (mrPI M₀ α_max u₀ a X J (J + 1) : ℝ)) + 45) ^ (mrDI M₀ D_last J (J + 1)) / ((mrDI M₀ D_last J (J + 1)).factorial : ℝ)) ≤ ε₀)
    (hsub_mv : ∀ (X' T' : ℝ), 16 ≤ X' → 0 ≤ T' → ∀ A ⊆ Finset.Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊,
      ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') → (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ 𝒯, ‖muChiSubPoly χ A t‖ ^ 2 ≤ C_sub * ((T' + 1) / X' + 2) * ((A.card : ℝ) / X'))
    (hram_mv : ∀ (P Q D Δ : ℕ) (X' T' : ℝ), 2 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X' →
      (Q : ℝ) ≤ X' / 4 → 0 ≤ T' → ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') →
      (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      let S := (Finset.Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun n => 1 ≤ omegaIcc P Q n ∧ omegaIcc P Q n ≤ D)
      ∑ t ∈ 𝒯, ‖muChiSubPoly χ S t -
        (∑ r ∈ Finset.range (bucketCount P Q Δ),
          primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X' Δ r t)‖ ^ 2 ≤
        C₁₂ * ((T' + 1) / X' + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ)))
    (hlast_mv : ∀ (P Q D Δ : ℕ) (X' T' α : ℝ), 4 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X' →
      16 * (3 * (Q : ℝ)) * (Q : ℝ) ^ (D - 1) ≤ X' → 0 ≤ T' → T' ≤ X' →
      T' ≤ (X' / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D - 1)) ^ 2 → 0 < α →
      ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') → (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ 𝒯, ∃ r ∈ Finset.range (bucketCount P Q Δ),
        (bucketLeft P Δ r) ^ (-α) < ‖primeBucketPoly χ P Q Δ r t‖) →
      let R := bucketCount P Q Δ
      let M_P := ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      let kmax := ⌊Real.log X' / Real.log (P : ℝ)⌋₊ + 1
      let E_cof := (D : ℝ) * (1 + M_P) ^ D *
          (C_h * (Real.log (X' / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D - 1))) ^ (-c_h) + 2 * (D : ℝ) / (P : ℝ)) +
          2 * (D : ℝ) * 4 ^ D * M_P ^ D / (D.factorial : ℝ)
      let U_bd := (R : ℝ) * (3 * (Q : ℝ) * X') ^ (2 * α) *
          (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * 18 ^ kmax
      ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range R,
        primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X' Δ r t‖ ^ 2 ≤
        C_last * ((R : ℝ) / Real.log (P : ℝ)) * M_P * E_cof ^ 2 *
          (1 + U_bd * Real.log (T' + 2) / (P : ℝ) ^ (1 / 4 : ℝ)))
    (hlast_2 : 16 * (3 * (⌊Real.exp (b * Real.log X)⌋₊ : ℝ)) * (⌊Real.exp (b * Real.log X)⌋₊ : ℝ) ^ (D_last - 1) ≤ X)
    (hlast_4 : X / 9 ≤ (X / (3 * (⌊Real.exp (b * Real.log X)⌋₊ : ℝ)) / (⌊Real.exp (b * Real.log X)⌋₊ : ℝ) ^ (D_last - 1)) ^ 2)
    (hlast_5 :
      let P := ⌊Real.exp (a * Real.log X)⌋₊
      let Q := ⌊Real.exp (b * Real.log X)⌋₊
      let R := bucketCount P Q Δ_last
      let M_P := ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      let kmax := ⌊Real.log X / Real.log (P : ℝ)⌋₊ + 1
      let E_cof := (D_last : ℝ) * (1 + M_P) ^ D_last *
          (C_h * (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))) ^ (-c_h) + 2 * (D_last : ℝ) / (P : ℝ)) +
          2 * (D_last : ℝ) * 4 ^ D_last * M_P ^ D_last / (D_last.factorial : ℝ)
      let U_bd := (R : ℝ) * (3 * (Q : ℝ) * X) ^ (2 * α_max) *
          (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * 18 ^ kmax
      C_last * ((R : ℝ) / Real.log (P : ℝ)) * M_P * E_cof ^ 2 *
        (1 + U_bd * Real.log (X + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) ≤ ε₀)
    (𝒯 : Finset ℝ) (h𝒯_bd : ∀ t ∈ 𝒯, |t| ≤ T)
    (h𝒯_sep : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    let U_part := 𝒯.filter (fun t => ∀ i < J + 2, ¬ mrGood χ C₁₂ ε₀ M₀ α_max u₀ a b X Δ_last J i t)
    ∑ t ∈ U_part, ‖muChiPoly χ X t‖ ^ 2 ≤ 8 * ε₀ := by
  intro U_part
  have hsp := muChiPoly_ramare_split_le χ hC_sub hsub_mv hram_mv
    hpL.2.2.2.1 hpL.2.2.2.2.1 hpL.2.2.2.2.2.1 hpL.2.2.2.2.2.2.1 hX_ge16 hpL.2.2.2.2.2.2.2.1 hpL.2.2.2.2.2.2.2.2.1 hT_nn
    (𝒯' := U_part)
    (fun t ht => h𝒯_bd t (Finset.mem_filter.mp ht).1)
    (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne)
  have hnot_good : ∀ t ∈ U_part,
      ∃ r ∈ Finset.range (bucketCount (mrPI M₀ α_max u₀ a X J (J + 1)) (mrQI M₀ α_max u₀ b X J (J + 1)) (mrΔI C₁₂ ε₀ Δ_last J (J + 1))),
        (bucketLeft (mrPI M₀ α_max u₀ a X J (J + 1)) (mrΔI C₁₂ ε₀ Δ_last J (J + 1)) r) ^ (-α_max) <
          ‖primeBucketPoly χ (mrPI M₀ α_max u₀ a X J (J + 1)) (mrQI M₀ α_max u₀ b X J (J + 1)) (mrΔI C₁₂ ε₀ Δ_last J (J + 1)) r t‖ := fun t ht => by
    have hng := (Finset.mem_filter.mp ht).2 (J + 1) (by omega)
    unfold mrGood at hng; simp only [mrAlphaI, show ¬ J + 1 ≤ J by omega, ↓reduceIte] at hng
    push Not at hng; exact hng
  have hDI_L : mrDI M₀ D_last J (J + 1) = D_last := by simp [mrDI, show ¬ J + 1 ≤ J by omega]
  have hΔI_L : mrΔI C₁₂ ε₀ Δ_last J (J + 1) = Δ_last := by simp [mrΔI, show ¬ J + 1 ≤ J by omega]
  have hPI_L : mrPI M₀ α_max u₀ a X J (J + 1) = ⌊Real.exp (a * Real.log X)⌋₊ := by simp [mrPI, mrUI, show ¬ J + 1 ≤ J by omega]
  have hQI_L : mrQI M₀ α_max u₀ b X J (J + 1) = ⌊Real.exp (b * Real.log X)⌋₊ := by simp [mrQI, mrVI, show ¬ J + 1 ≤ J by omega]
  have hmainU : ∑ t ∈ U_part, ‖∑ r ∈ Finset.range (bucketCount (mrPI M₀ α_max u₀ a X J (J + 1)) (mrQI M₀ α_max u₀ b X J (J + 1)) (mrΔI C₁₂ ε₀ Δ_last J (J + 1))),
        primeBucketPoly χ (mrPI M₀ α_max u₀ a X J (J + 1)) (mrQI M₀ α_max u₀ b X J (J + 1)) (mrΔI C₁₂ ε₀ Δ_last J (J + 1)) r t *
          cofactorBucketPoly χ (mrPI M₀ α_max u₀ a X J (J + 1)) (mrQI M₀ α_max u₀ b X J (J + 1)) (mrDI M₀ D_last J (J + 1)) X (mrΔI C₁₂ ε₀ Δ_last J (J + 1)) r t‖ ^ 2 ≤ ε₀ := by
    have h16Q : 16 * (3 * (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ)) * (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ) ^ (mrDI M₀ D_last J (J + 1) - 1) ≤ X := by
      rw [hQI_L, hDI_L]; exact hlast_2
    have hTcof : T ≤ (X / (3 * (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ)) / (mrQI M₀ α_max u₀ b X J (J + 1) : ℝ) ^ (mrDI M₀ D_last J (J + 1) - 1)) ^ 2 := by
      rw [hQI_L, hDI_L]; exact hT_le_X9.trans hlast_4
    have hmvU := hlast_mv (mrPI M₀ α_max u₀ a X J (J + 1)) (mrQI M₀ α_max u₀ b X J (J + 1))
      (mrDI M₀ D_last J (J + 1)) (mrΔI C₁₂ ε₀ Δ_last J (J + 1)) X T α_max
      hpL.2.2.2.1 hpL.2.2.2.2.1 hpL.2.2.2.2.2.1 hpL.2.2.2.2.2.2.1 hX_ge16 h16Q hT_nn hT_le_X hTcof hα_pos
      U_part (fun t ht => h𝒯_bd t (Finset.mem_filter.mp ht).1)
      (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne) hnot_good
    refine hmvU.trans ?_
    rw [hPI_L, hQI_L, hDI_L, hΔI_L]
    have hlogTX : Real.log (T + 2) ≤ Real.log (X + 2) := Real.log_le_log (by linarith only [hT_nn]) (by linarith only [hT_le_X])
    have hP_pos : (0 : ℝ) < (⌊Real.exp (a * Real.log X)⌋₊ : ℝ) := by rw [← hPI_L]; exact_mod_cast (by have := hpL.2.2.2.1; omega : 0 < mrPI M₀ α_max u₀ a X J (J + 1))
    have hlogP_pos : 0 < Real.log (⌊Real.exp (a * Real.log X)⌋₊ : ℝ) := by rw [← hPI_L]; exact Real.log_pos (by exact_mod_cast (by have := hpL.2.2.2.1; omega : 1 < mrPI M₀ α_max u₀ a X J (J + 1)))
    have hMP_nn : 0 ≤ ∑ p ∈ (Finset.Icc ⌊Real.exp (a * Real.log X)⌋₊ ⌊Real.exp (b * Real.log X)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    refine le_trans ?_ hlast_5
    gcongr
  linarith only [hsp, hmainU, herrL]

/-- Inner well-spaced `L²` bound on any `1`-separated set `𝒯 ⊆ [-T, T]`. -/
lemma mr16_prop1_on_sep {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {C_sub C₁₂ C₁ C_step C_last c_h C_h ε ε₀ M₀ B_last M_last_ub δ_cof b a α_max K₀ u₀ H X T : ℝ}
    {Δ_last D_last J : ℕ}
    (hC_sub : 0 < C_sub) (hC₁₂ : 0 < C₁₂) (hC₁ : 0 < C₁) (hC_step : 0 < C_step)
    (hε : 0 < ε) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ ε / 200)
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
    (hu₀_ge_K₀ : K₀ ≤ u₀) (hu₀_ge10 : 10 ≤ u₀) (hBu₀ : B_last * u₀ = (1 / 2 : ℝ) * Real.log H)
    (hH_ge100 : 100 ≤ H) (hX_geH2 : H ^ 2 ≤ X) (hX_ge16 : 16 ≤ X)
    (hT_eq : T = X / H + 2) (hT_nn : 0 ≤ T) (hT_le_X9 : T ≤ X / 9) (hT_le_X : T ≤ X)
    (hJ_le_a : mrU M₀ α_max u₀ (J + 1) ≤ a * Real.log X)
    (ha_lt_J2 : a * Real.log X < mrU M₀ α_max u₀ (J + 2))
    (hsub_mv : ∀ (X' T' : ℝ), 16 ≤ X' → 0 ≤ T' → ∀ A ⊆ Finset.Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊,
      ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') → (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ 𝒯, ‖muChiSubPoly χ A t‖ ^ 2 ≤ C_sub * ((T' + 1) / X' + 2) * ((A.card : ℝ) / X'))
    (hram_mv : ∀ (P Q D Δ : ℕ) (X' T' : ℝ), 2 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X' →
      (Q : ℝ) ≤ X' / 4 → 0 ≤ T' → ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') →
      (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      let S := (Finset.Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun n => 1 ≤ omegaIcc P Q n ∧ omegaIcc P Q n ≤ D)
      ∑ t ∈ 𝒯, ‖muChiSubPoly χ S t -
        (∑ r ∈ Finset.range (bucketCount P Q Δ),
          primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X' Δ r t)‖ ^ 2 ≤
        C₁₂ * ((T' + 1) / X' + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ)))
    (hfirst_mv : ∀ (P Q D Δ : ℕ) (X' T' α : ℝ), 2 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X' →
      16 * (3 * (Q : ℝ)) ≤ X' → 0 ≤ T' → 0 < α → ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') →
      (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ 𝒯, ∀ r ∈ Finset.range (bucketCount P Q Δ),
        ‖primeBucketPoly χ P Q Δ r t‖ ≤ (bucketLeft P Δ r) ^ (-α)) →
      ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range (bucketCount P Q Δ),
        primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X' Δ r t‖ ^ 2 ≤
        C₁ * ((bucketCount P Q Δ : ℝ) ^ 2) * (P : ℝ) ^ (-2 * α) *
          ((T' + 1) * (3 * (Q : ℝ)) / X' + 2))
    (hstep_mv : ∀ (P₁ Q₁ P₂ Q₂ D₂ Δ₁ Δ₂ : ℕ) (X' T' α₁ α₂ : ℝ),
      4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ → 3 * Q₁ ≤ P₂ → 1 ≤ D₂ → 1 ≤ Δ₁ → 1 ≤ Δ₂ →
      16 ≤ X' → 16 * (3 * (Q₂ : ℝ)) ≤ X' → 0 ≤ T' → T' ≤ X' → 0 < α₁ → α₁ < α₂ →
      ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') → (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ 𝒯, ∀ r ∈ Finset.range (bucketCount P₂ Q₂ Δ₂),
        ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ≤ (bucketLeft P₂ Δ₂ r) ^ (-α₂)) →
      (∀ t ∈ 𝒯, ∃ r' ∈ Finset.range (bucketCount P₁ Q₁ Δ₁),
        (bucketLeft P₁ Δ₁ r') ^ (-α₁) < ‖primeBucketPoly χ P₁ Q₁ Δ₁ r' t‖) →
      let Lmax : ℕ := ⌈Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ)⌉₊ + 1
      ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range (bucketCount P₂ Q₂ Δ₂),
        primeBucketPoly χ P₂ Q₂ Δ₂ r t * cofactorBucketPoly χ P₂ Q₂ D₂ X' Δ₂ r t‖ ^ 2 ≤
        C_step * ((bucketCount P₂ Q₂ Δ₂ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ₁ : ℝ) *
          ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
          (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) *
          (P₂ : ℝ) ^ (-2 * (α₂ - α₁)))
    (hlast_mv : ∀ (P Q D Δ : ℕ) (X' T' α : ℝ), 4 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X' →
      16 * (3 * (Q : ℝ)) * (Q : ℝ) ^ (D - 1) ≤ X' → 0 ≤ T' → T' ≤ X' →
      T' ≤ (X' / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D - 1)) ^ 2 → 0 < α →
      ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T') → (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ 𝒯, ∃ r ∈ Finset.range (bucketCount P Q Δ),
        (bucketLeft P Δ r) ^ (-α) < ‖primeBucketPoly χ P Q Δ r t‖) →
      let R := bucketCount P Q Δ
      let M_P := ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      let kmax := ⌊Real.log X' / Real.log (P : ℝ)⌋₊ + 1
      let E_cof := (D : ℝ) * (1 + M_P) ^ D *
          (C_h * (Real.log (X' / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D - 1))) ^ (-c_h) + 2 * (D : ℝ) / (P : ℝ)) +
          2 * (D : ℝ) * 4 ^ D * M_P ^ D / (D.factorial : ℝ)
      let U_bd := (R : ℝ) * (3 * (Q : ℝ) * X') ^ (2 * α) *
          (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * 18 ^ kmax
      ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range R,
        primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X' Δ r t‖ ^ 2 ≤
        C_last * ((R : ℝ) / Real.log (P : ℝ)) * M_P * E_cof ^ 2 *
          (1 + U_bd * Real.log (T' + 2) / (P : ℝ) ^ (1 / 4 : ℝ)))
    (hlast_1 : 10 ≤ a * Real.log X)
    (hlast_2 : 16 * (3 * (⌊Real.exp (b * Real.log X)⌋₊ : ℝ)) * (⌊Real.exp (b * Real.log X)⌋₊ : ℝ) ^ (D_last - 1) ≤ X)
    (hlast_3 : (⌊Real.exp (b * Real.log X)⌋₊ : ℝ) ^ 3 ≤ X)
    (hlast_4 : X / 9 ≤ (X / (3 * (⌊Real.exp (b * Real.log X)⌋₊ : ℝ)) / (⌊Real.exp (b * Real.log X)⌋₊ : ℝ) ^ (D_last - 1)) ^ 2)
    (hlast_5 :
      let P := ⌊Real.exp (a * Real.log X)⌋₊
      let Q := ⌊Real.exp (b * Real.log X)⌋₊
      let R := bucketCount P Q Δ_last
      let M_P := ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      let kmax := ⌊Real.log X / Real.log (P : ℝ)⌋₊ + 1
      let E_cof := (D_last : ℝ) * (1 + M_P) ^ D_last *
          (C_h * (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))) ^ (-c_h) + 2 * (D_last : ℝ) / (P : ℝ)) +
          2 * (D_last : ℝ) * 4 ^ D_last * M_P ^ D_last / (D_last.factorial : ℝ)
      let U_bd := (R : ℝ) * (3 * (Q : ℝ) * X) ^ (2 * α_max) *
          (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * 18 ^ kmax
      C_last * ((R : ℝ) / Real.log (P : ℝ)) * M_P * E_cof ^ 2 *
        (1 + U_bd * Real.log (X + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) ≤ ε₀)
    (hClast : 0 < C_last)
    (𝒯 : Finset ℝ) (h𝒯_bd : ∀ t ∈ 𝒯, |t| ≤ T)
    (h𝒯_sep : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    ∑ t ∈ 𝒯, ‖muChiPoly χ X t‖ ^ 2 ≤ ε / 2 := by
  have hM60 : 60 ≤ M₀ := by linarith only [hM₀_ge]
  obtain ⟨hΔI_ub, hint_props, herr_bd⟩ := mr16_prop1_interval_setup hC_sub hC₁₂ hC₁ hC_step hε₀_pos
    hM₀_eq hM₀_ge hΔ_last hΔ_last_ge hB_last_eq hBlast_ge hBlast_ge1 hMub_eq hδ_cof_le hD_last
    htail_last hBu_X hα_pos hα_le1 hK₀_eq hK₀_ge1 hu₀_dom hu₀_ge_K₀ hu₀_ge10 hX_ge16 hT_le_X
    hJ_le_a hlast_1 hlast_3
  rw [finset_partition_first 𝒯 (J + 2) (mrGood χ C₁₂ ε₀ M₀ α_max u₀ a b X Δ_last J) (fun t => ‖muChiPoly χ X t‖ ^ 2)]
  have hT_all : ∀ j ∈ Finset.range (J + 2),
      ∑ t ∈ 𝒯.filter (fun t => mrGood χ C₁₂ ε₀ M₀ α_max u₀ a b X Δ_last J j t ∧
        ∀ i < j, ¬ mrGood χ C₁₂ ε₀ M₀ α_max u₀ a b X Δ_last J i t), ‖muChiPoly χ X t‖ ^ 2 ≤
        8 * ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2 + (if j ≤ J then 0 else 4 * ε₀) := fun j hj =>
    mr16_prop1_T_part_bound χ hC_sub hC₁₂ hC₁ hC_step hε₀_pos hM60 hB_last_eq hBlast_ge hBlast_ge1
      hBu_X hα_pos hα_le1 hK₀_eq hK₀_ge1 hu₀_dom hu₀_ge_K₀ hu₀_ge10 hBu₀ hH_ge100 hX_geH2 hX_ge16
      hT_eq hT_nn hT_le_X hJ_le_a ha_lt_J2 hΔI_ub hint_props herr_bd hsub_mv hram_mv hfirst_mv hstep_mv
      𝒯 h𝒯_bd h𝒯_sep (Finset.mem_range.mp hj)
  have herrL := herr_bd (J + 1) (by omega)
  simp only [show ¬ J + 1 ≤ J by omega, ↓reduceIte] at herrL
  have hU := mr16_prop1_U_part_bound χ hC_sub hα_pos hX_ge16 hT_nn hT_le_X9 hT_le_X hClast
    (hint_props (J + 1) (by omega)) herrL hsub_mv hram_mv hlast_mv hlast_2 hlast_4 hlast_5 𝒯 h𝒯_bd h𝒯_sep
  have hsum_T : ∑ j ∈ Finset.range (J + 2),
      ∑ t ∈ 𝒯.filter (fun t => mrGood χ C₁₂ ε₀ M₀ α_max u₀ a b X Δ_last J j t ∧
        ∀ i < j, ¬ mrGood χ C₁₂ ε₀ M₀ α_max u₀ a b X Δ_last J i t), ‖muChiPoly χ X t‖ ^ 2 ≤ 20 * ε₀ := by
    calc _ ≤ ∑ j ∈ Finset.range (J + 2), (8 * ε₀ / ((j + 1 : ℕ) : ℝ) ^ 2 + (if j ≤ J then 0 else 4 * ε₀)) :=
          Finset.sum_le_sum hT_all
      _ = 8 * ε₀ * (∑ j ∈ Finset.range (J + 2), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) +
            ∑ j ∈ Finset.range (J + 2), (if j ≤ J then (0 : ℝ) else 4 * ε₀) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 8 * ε₀ * 2 + 4 * ε₀ := by
          have h1 := sum_inv_sq_range_le_two (J + 2)
          have h2 : ∑ j ∈ Finset.range (J + 2), (if j ≤ J then (0 : ℝ) else 4 * ε₀) = 4 * ε₀ := by
            rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
            have hz : ∑ j ∈ Finset.range (J + 1), (if j ≤ J then (0 : ℝ) else 4 * ε₀) = 0 :=
              Finset.sum_eq_zero fun j hj => ite_eq_left_iff.mpr (fun h => absurd (by have := Finset.mem_range.mp hj; omega) h)
            rw [hz, zero_add]
          nlinarith only [h1, h2, hε₀_pos]
      _ = 20 * ε₀ := by ring
  dsimp only at hU
  linarith only [hU, hsum_T, hε₀_le, hε]

/-- Non-vacuity witness for `T3D_MR_Prop1Part9`. -/
example : mrAlphaI 1 0 0 = 1 / 2 := by
  simp [mrAlphaI]; norm_num

end HardGapBarrier1.ShellLowerBound
