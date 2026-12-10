/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.PaperDefs
import BallotBessel.MultiShell.Main
import Mathlib.Tactic

/-!
# Verified Proof — Shard 3: Multi-Shell Unit-Circle Lock, Valley Seal & Fixed-Grid Upgrade (`SolutionStackR`)

Zero-`sorry`, pure-Mathlib proof of Theorem 1.3 (`thm3_stackr_unit_circle_and_fixed_grid`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open BallotBessel.PaperDefs

namespace BallotBessel.Paper

noncomputable section

private lemma rh_nontrivialZero_re_half_sr (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : Zeta23.IsNontrivialZero ρ) : ρ.re = 1 / 2 := by
  refine hRH ρ hρ.1 ?_ ?_
  · rintro ⟨n, rfl⟩
    have hre := hρ.2.1
    simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re, Complex.natCast_re,
      Complex.one_re, Complex.neg_im, Complex.im_ofNat, Complex.add_im, Complex.natCast_im,
      Complex.one_im] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro h1; have hlt := hρ.2.2; rw [h1, Complex.one_re] at hlt; linarith

private lemma zerosIn_eq_raw_sr (T₁ T₂ : ℝ) :
    Zeta23.zerosIn T₁ T₂ =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂} := by
  ext ρ
  simp [Zeta23.zerosIn, Zeta23.IsNontrivialZero, and_assoc]

private lemma finset_subset_zerosIn_iff_raw_sr (T₀ : ℝ) (E : Finset ℂ) :
    E ⊆ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset ↔
      ∀ ρ ∈ E, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀ := by
  simp only [Finset.subset_iff, Set.Finite.mem_toFinset, zerosIn_eq_raw_sr, Set.mem_ofPred_eq]

private lemma finsum_J_neg_one_eq_of_hardgap (hRH : RiemannHypothesis) {δ_gap T₀ : ℝ}
    (hHG : HardGap δ_gap T₀) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 : ℝ))) =
      HardGapBarrier1.J_neg 1 T₀ := by
  rw [← zerosIn_eq_raw_sr T₀ (2 * T₀),
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₀ (2 * T₀)),
    HardGapBarrier1.J_neg, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₀ (2 * T₀))]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hmem := (Set.Finite.mem_toFinset _).mp hρ
  have hre : ρ.re = 1 / 2 := rh_nontrivialZero_re_half_sr hRH hmem.1
  have hρ_eq : ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ :=
    Complex.ext (by simp [hre]) (by simp)
  have hT₀_pos : 0 < T₀ := lt_trans (by positivity : (0 : ℝ) < 4 * Real.pi) hHG.2.2.1
  have hm1 : (analyticOrderAt riemannZeta ρ).toNat = 1 := by
    have h := (hHG.2.2.2.1 ρ.im (by linarith [hmem.2.1]) (by linarith [hmem.2.2])
      (by rw [hρ_eq]; exact hmem.1.1)).1
    rwa [hρ_eq] at h
  rw [hm1, Nat.cast_one, one_mul, mul_one]

theorem thm3_stackr_unit_circle_and_fixed_grid {δ_gap ε : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hε : 0 < ε) :
    ((∀ {ι : Type} {R : ℕ} {T₀ : ℝ}, 0 < T₀ →
        ∀ (E : Finset ι) (D : Fin R → ℝ → ℂ) (v : ι → Fin R → ℝ → ℂ)
          (zp : ι → ℂ) (δ : ι → ℝ),
          (∀ r, Continuous (D r)) → (∀ γ ∈ E, ∀ r, Continuous (v γ r)) →
          let c : ι → ℂ := fun γ => (1 - Complex.exp ((-(4 * Real.pi * δ γ) : ℝ) * Complex.I)) / zp γ
          let S_p : Fin R → ℝ → ℂ := fun r t => ∑ γ ∈ E, c γ * v γ r t
          let off₁ : ι → ℂ := fun γ => stackRInner T₀ D (v γ) - (1 / zp γ) * (stackREnergy T₀ (v γ) : ℂ)
          stackREnergy T₀ (fun r t => D r t - S_p r t) =
            stackREnergy T₀ D +
              (∑ γ₁ ∈ E, ∑ γ₂ ∈ E.erase γ₁, c γ₁ * starRingEnd ℂ (c γ₂) * stackRInner T₀ (v γ₁) (v γ₂)).re -
              2 * (∑ γ ∈ E, starRingEnd ℂ (c γ) * off₁ γ).re) ∧
      (∀ {N : ℕ} (hN : 1 ≤ N) (δ : ℝ),
        let θ : Fin N → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (N : ℝ)
        let aTrue : Fin N → ℂ := fun k => (1 : ℂ) / ((N : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I) ^ (N - 1))
        let gram0 : Fin N → ℂ := fun k => ∑ m : Fin N, Complex.exp (((m : ℝ) * θ k : ℝ) * Complex.I)
        let aOpt0 : ℂ := (∑ k : Fin N, aTrue k * gram0 k) / (N : ℂ)
        let aCirc0 : ℂ := (1 - Complex.exp ((-(4 * Real.pi * δ) : ℝ) * Complex.I)) / (N : ℂ)
        (∀ k : Fin N, gram0 k = if k.1 = 0 then (N : ℂ) else 0) ∧
        aOpt0 = (1 : ℂ) / (N : ℂ) ∧
        (‖aTrue ⟨0, hN⟩ - aCirc0‖ ^ 2) / (‖aTrue ⟨0, hN⟩‖ ^ 2) = 1) ∧
      (∀ {C_na : ℝ}, 0 < C_na →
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
                    let zeros : Set ℂ :=
                      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀}
                    let J1 : ℝ := ∑ᶠ ρ ∈ zeros,
                      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 : ℝ))
                    (C_na / (R : ℝ)) * (J1 / T₀) <
                      (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀))) ∧
      (∃ C_sub T_star : ℝ, 0 < C_sub ∧ Real.exp (Real.exp 2) ≤ T_star ∧
        ∀ {T₀ : ℝ}, T_star ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
          ∀ (E : Finset ℂ) (δ : ℂ → ℝ),
            (∀ ρ ∈ E, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀) →
            (∀ ρ ∈ E, |δ ρ| ≤ 1) →
            (1 / (T₀ * Real.log T₀)) * ∑ ρ ∈ E, (δ ρ) ^ 2 ≤
              (Real.log T₀)⁻¹ * Real.exp (-C_sub * Real.sqrt (Real.log (Real.log T₀))) →
            (1 / T₀) * ∑ ρ ∈ E, (δ ρ) ^ 2 * ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ) < ε) ∧
      (∀ (_hRH : RiemannHypothesis) {C₀ C₁ lam : ℝ}, 1 ≤ C₀ → 0 ≤ C₁ → 0 < lam →
        ∃ T_star : ℝ, 1000 ≤ T_star ∧
          ∀ {T : ℝ}, T_star ≤ T →
            ∀ (E : Finset ℂ) (δ : ℂ → ℝ),
              (∀ ρ ∈ E, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T ∧ ρ ∈ B_L T C₀ C₁) →
              (∀ ρ ∈ E, |δ ρ| ≤ 1) →
              (1 / (T * L_T T)) * ∑ ρ ∈ E, (δ ρ) ^ 2 ≤ (L_T T) ^ (-(1 + lam)) →
              (1 / T) * ∑ ρ ∈ E, (δ ρ) ^ 2 * ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ) < ε)) ∧
    ((∀ {m : ℕ}, 0 < m → ∀ (r : Fin m → ℝ), (∀ j, 0 ≤ r j) →
        ∀ (u : Fin m → ℂ), (∀ j, ‖u j‖ = 1) →
          minkowskiCellGap r ≤ ‖∑ j : Fin m, (r j : ℂ) * u j‖) ∧
      (∀ {T₀ L_T c_v r₀ : ℝ} {M : ℕ}, 0 < T₀ → 0 < L_T → 0 < c_v → 0 < r₀ →
        (M : ℝ) ≤ c_v * T₀ → ∀ φ : Fin M → Fin 2 → ℝ,
          ∃ δ : Fin M → Fin 2 → ℝ,
            (∀ b j, |δ b j| ≤ 1 / 4) ∧
            (∀ b : Fin M,
              minkowskiCellGap (![r₀, r₀] : Fin 2 → ℝ) = 0 ∧
              ∑ j : Fin 2, (r₀ : ℂ) * Complex.exp (((φ b j - 4 * Real.pi * δ b j : ℝ) : ℂ) * Complex.I) = 0) ∧
            (1 / (T₀ * L_T)) * ∑ b : Fin M, ∑ j : Fin 2, (δ b j) ^ 2 ≤ c_v / (8 * L_T))) ∧
    ((∀ {ω_R α : ℝ}, 0 < ω_R → 0 ≤ α → ∀ Δ : ℝ,
        ‖kernelFL ω_R α Δ‖ ≤ 241 * Real.exp (-(ω_R * α / 2)) / (1 + (ω_R * Δ) ^ 2)) ∧
      (∃ (C_δ β c' C' X₀ : ℝ), 0 < C_δ ∧ 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
        ∀ {X : ℝ}, X₀ ≤ X →
          ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
            (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
            ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
              let ω_R : ℝ := β * Real.log (Real.log X)
              (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω_R) T₀ ∧
              ∀ {Δ_M η : ℝ}, (1 + 24 * Real.pi * C_δ * 241 * 5) / ω_R < Δ_M → Δ_M ≤ T₀ →
                0 < η → η ≤ 1 / 2 → RiemannHypothesis → HardGap δ_gap T₀ →
                (1 / Δ_M) * ∫ t₀ in (0 : ℝ)..Δ_M,
                  ((1 / T₀) * ∑ b₁ ∈ Finset.range ⌊T₀ / Δ_M⌋₊, ∑ b₂ ∈ Finset.range ⌊T₀ / Δ_M⌋₊,
                    ‖kernelFL ω_R 0 (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)‖ *
                      cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₁ : ℝ) * Δ_M) *
                      cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₂ : ℝ) * Δ_M)) <
                  shellEnergySmooth (Real.exp ω_R) T₀)) ∧
    (∃ C_sr T_star : ℝ, 0 < C_sr ∧ Real.exp (Real.exp 2) ≤ T_star ∧
      ∀ {T₀ : ℝ}, T_star ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        ∀ (B : Finset ℂ) (S : ℂ → ℂ),
          (∀ ρ ∈ B, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀) →
          (B.card : ℝ) ≤ T₀ * Real.exp (-C_sr * Real.sqrt (Real.log (Real.log T₀))) →
          (1 / T₀) * ∑ ρ ∈ B, ‖S ρ‖ ^ 2 < ε / 4 →
          (1 / T₀) * ∑ ρ ∈ B, ‖(deriv riemannZeta ρ)⁻¹ + S ρ‖ ^ 2 < ε) := by
  have hM := BallotBessel.MultiShell.b22_stackr_master_bundle hδ0 hδ_half hε
  obtain ⟨C_sub, T_sub, hCsub, hTsub, hmacro⟩ := hM.1.2.1
  obtain ⟨C_sr, T_sr, hCsr, hTsr, hlap⟩ := hM.2.2.1.2.2.2
  have hee2_sub : Real.exp (Real.exp 2) ≤ T_sub :=
    le_trans HardGapBarrier1.HarperComb.harperT0Min_gt_ee2.le hTsub
  have hee2_sr : Real.exp (Real.exp 2) ≤ T_sr :=
    le_trans HardGapBarrier1.HarperComb.harperT0Min_gt_ee2.le hTsr
  refine ⟨⟨fun hT E D v zp δ hD hv =>
        BallotBessel.MultiShell.stackr_unit_circle_o2_diagonal_annihilation hT E D v zp δ hD hv,
      fun hN δ => BallotBessel.MultiShell.acue_stackr_unit_circle_residual_floor hN δ,
      fun {C_na} hCna => ?_,
      ⟨C_sub, T_sub, hCsub, hee2_sub, fun {T₀} hT₀ hRH hHG E δ hE =>
        hmacro hT₀ hRH hHG E δ ((finset_subset_zerosIn_iff_raw_sr T₀ E).mpr hE)⟩,
      fun hRH {C₀ C₁ lam} hC₀ hC₁ hlam => ?_⟩,
    ⟨fun hm r hr u hu => (BallotBessel.MultiShell.minkowski_circle_sum_lower_bound hm r hr u hu).1,
      hM.1.2.2⟩,
    hM.2.1,
    ⟨C_sr, T_sr, hCsr, hee2_sr, fun {T₀} hT₀ hRH hHG B S hB =>
      hlap hT₀ hRH hHG B S ((finset_subset_zerosIn_iff_raw_sr T₀ B).mpr hB)⟩⟩
  · obtain ⟨β, c', C', X₀, R, hβ, hc', hC', hX₀, hR, hna⟩ :=
      BallotBessel.MultiShell.stackr_nonadapt_and_uniform_o2_shattering hδ0 hδ_half hCna
    refine ⟨β, c', C', X₀, R, hβ, hc', hC', hX₀, hR, fun {X} hX => ?_⟩
    obtain ⟨E, hEm, hEs, hEd, ω, hω, hsep, hT⟩ := hna hX
    refine ⟨E, hEm, hEs, hEd, ω, hω, hsep, fun {T₀} hT₀ => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hT hT₀
    refine ⟨h1, h2, fun hRH hHG => ?_⟩
    dsimp only
    rw [finsum_J_neg_one_eq_of_hardgap hRH hHG]
    exact h3 hRH hHG
  · obtain ⟨T_star, hTs, hblk⟩ :=
      BallotBessel.MultiShell.stackr_macro_o2_b25_bulk_shattering hRH hC₀ hC₁ hlam hε
    refine ⟨T_star, hTs, fun {T} hT E δ hE => hblk hT E δ (fun ρ hρ => ?_)⟩
    obtain ⟨hz, hre0, hre1, him0, him1, hBL⟩ := hE ρ hρ
    exact ⟨(Set.Finite.mem_toFinset _).mpr ((zerosIn_eq_raw_sr T (2 * T)).symm ▸ ⟨hz, hre0, hre1, him0, him1⟩), hBL⟩

end

end BallotBessel.Paper
