/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.PaperDefs
import BallotBessel.ZeroCutBridge.Main
import Mathlib.Tactic

/-!
# Verified Proof — Shard 1: Zero-Hard-Gap `√2` Full-Cut Obstruction (`SolutionBallotSqrt2`)

Zero-`sorry`, pure-Mathlib proof of Theorem 1.1 (`thm1_zero_hardgap_full_cut_sqrt2`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open BallotBessel.PaperDefs

namespace BallotBessel.Paper

noncomputable section

private lemma rh_nontrivialZero_re_half (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : Zeta23.IsNontrivialZero ρ) : ρ.re = 1 / 2 := by
  refine hRH ρ hρ.1 ?_ ?_
  · rintro ⟨n, rfl⟩
    have hre := hρ.2.1
    simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re, Complex.natCast_re,
      Complex.one_re, Complex.neg_im, Complex.im_ofNat, Complex.add_im, Complex.natCast_im,
      Complex.one_im] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro h1; have hlt := hρ.2.2; rw [h1, Complex.one_re] at hlt; linarith

private lemma zerosIn_eq_raw (T₁ T₂ : ℝ) :
    Zeta23.zerosIn T₁ T₂ =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂} := by
  ext ρ
  simp [Zeta23.zerosIn, Zeta23.IsNontrivialZero, and_assoc]

private lemma finsum_Ncount_eq_cast (T₁ T₂ : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      (Zeta23.Ncount T₁ T₂ : ℝ) := by
  rw [← zerosIn_eq_raw T₁ T₂,
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Nat.cast_sum]
  rfl

private lemma finsum_badMassOpen_eq (hRH : RiemannHypothesis) (T₀ a b : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        -3 * T₀ < ρ.im ∧ ρ.im ≤ 6 * T₀ ∧ a < ρ.im ∧ ρ.im < b},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      BallotBessel.CZCover.badMassOpen
        ((Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im)
        (fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)) a b := by
  set S_all : Finset ℂ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset
  set S_ab : Finset ℂ := S_all.filter (fun ρ => a < ρ.im ∧ ρ.im < b)
  set A : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
    -3 * T₀ < ρ.im ∧ ρ.im ≤ 6 * T₀ ∧ a < ρ.im ∧ ρ.im < b}
  have hA_eq : A = (S_ab : Set ℂ) := by
    ext ρ
    simp only [A, S_ab, S_all, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
      zerosIn_eq_raw, Set.mem_ofPred_eq, and_assoc]
  have hA_fin : A.Finite := hA_eq ▸ S_ab.finite_toSet
  rw [finsum_mem_eq_finite_toFinset_sum _ hA_fin]
  have htoFin : hA_fin.toFinset = S_ab := by
    ext ρ; rw [Set.Finite.mem_toFinset, hA_eq, Finset.mem_coe]
  rw [htoFin]
  have hinj : Set.InjOn Complex.im (S_ab : Set ℂ) := fun ρ₁ h1 ρ₂ h2 him => by
    have h1' : Zeta23.IsNontrivialZero ρ₁ :=
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp h1).1).1
    have h2' : Zeta23.IsNontrivialZero ρ₂ :=
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp h2).1).1
    exact Complex.ext (by rw [rh_nontrivialZero_re_half hRH h1', rh_nontrivialZero_re_half hRH h2']) him
  have him_eq : S_ab.image Complex.im = (S_all.image Complex.im).filter (fun γ => a < γ ∧ γ < b) := by
    ext γ
    simp only [S_ab, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨ρ, ⟨hρ_all, hab⟩, rfl⟩
      exact ⟨⟨ρ, hρ_all, rfl⟩, hab⟩
    · rintro ⟨⟨ρ, hρ_all, rfl⟩, hab⟩
      exact ⟨ρ, ⟨hρ_all, hab⟩, rfl⟩
  unfold BallotBessel.CZCover.badMassOpen
  rw [← him_eq, Finset.sum_image (fun ρ₁ h1 ρ₂ h2 him => hinj h1 h2 him)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρ_nt : Zeta23.IsNontrivialZero ρ :=
    ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hρ).1).1
  have hρ_eq : (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ :=
    Complex.ext (by simp [rh_nontrivialZero_re_half hRH hρ_nt]) (by simp)
  dsimp only
  rw [hρ_eq]
  rfl

private lemma hasMidBLD_iff_raw (T₀ M₀ u : ℝ) :
    BallotBessel.OmniSqrt2.HasMidBLD T₀ M₀ u ↔
      ∀ R : ℝ, alpha0 T₀ ≤ R → R ≤ 3 * T₀ →
        (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ u - R < ρ.im ∧ ρ.im ≤ u + R},
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 2 * M₀ * (R / alpha0 T₀) := by
  unfold BallotBessel.OmniSqrt2.HasMidBLD
  simp only [finsum_Ncount_eq_cast]
  rfl

private lemma zero_sep_iff_raw (T₀ M₀ u : ℝ) :
    (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
        Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ↔
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        u - alpha0 T₀ < ρ.im → ρ.im ≤ u + alpha0 T₀ →
        Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) := by
  simp only [Set.Finite.mem_toFinset, zerosIn_eq_raw, Set.mem_ofPred_eq, and_imp]

theorem thm1_zero_hardgap_full_cut_sqrt2 (hRH : RiemannHypothesis)
    {c ε : ℝ} (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    (∃ C_CCM T_ε : ℝ, 0 < C_CCM ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        let M₀ : ℝ := topSliverM0 T₀
        let badMass : ℝ → ℝ → ℝ := fun a b =>
          ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
              -3 * T₀ < ρ.im ∧ ρ.im ≤ 6 * T₀ ∧ a < ρ.im ∧ ρ.im < b},
            ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
        (∃ (boxes : List (ℝ × ℝ)) (safeCut : ℝ → ℝ),
          boxes.Pairwise (fun a b => a.2 < b.1) ∧
          (∀ a b : ℝ, alpha0 T₀ ≤ b - a → M₀ * ((b - a) / alpha0 T₀) < badMass a b →
            Set.Ioo a b ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2) ∧
          (∀ I ∈ boxes, M₀ / 6 ≤ badMass I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
          (∀ a b : ℝ, alpha0 T₀ ≤ b - a →
            (∃ u ∈ Set.Ioo a b, ∀ I ∈ boxes, u ∉ Set.Icc I.1 I.2) →
            badMass a b ≤ M₀ * ((b - a) / alpha0 T₀)) ∧
          (∀ I ∈ boxes, I.2 - I.1 < 1) ∧
          (∀ I ∈ boxes, (∃ t ∈ Set.Icc T₀ (2 * T₀), t ∈ Set.Icc I.1 I.2) →
            unfoldedWidth T₀ I.1 I.2 ≤ 12 * C_CCM * (L_T T₀ / (M₀ * L_2 T₀)) ∧
            I.2 - I.1 ≤ 24 * Real.pi * C_CCM / (M₀ * L_2 T₀)) ∧
          (∀ {Δ_M : ℝ} {B : Finset ℝ},
            Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
            (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
            let B_safe : Finset ℝ := B.image safeCut
            Set.InjOn safeCut (B : Set ℝ) ∧
            B_safe.card = B.card ∧
            (∀ t ∈ B,
              |safeCut t - t| ≤ max (alpha0 T₀) (24 * Real.pi * C_CCM / (M₀ * L_2 T₀)) ∧
              |safeCut t - t| ≤ Δ_M / 4) ∧
            (∀ u ∈ B_safe, T₀ ≤ u ∧ u ≤ 2 * T₀) ∧
            (∀ t₁ ∈ B_safe, ∀ t₂ ∈ B_safe, t₁ ≠ t₂ → Δ_M / 2 ≤ |t₁ - t₂|) ∧
            (∀ u ∈ B_safe,
              (∀ I ∈ boxes, u ∉ Set.Ioo I.1 I.2) ∧
              (∀ R : ℝ, alpha0 T₀ ≤ R → R ≤ 3 * T₀ →
                (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
                    u - R < ρ.im ∧ ρ.im ≤ u + R},
                  ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 2 * M₀ * (R / alpha0 T₀)) ∧
              (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
                u - alpha0 T₀ < ρ.im → ρ.im ≤ u + alpha0 T₀ →
                Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|)) ∧
            (∀ {ω_R : ℝ}, 0 ≤ ω_R →
              (1 / T₀) * ∑ u ∈ B_safe, (cutLaplaceIntegral ω_R 0 u) ^ 2 < ε ∧
              (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 (safeCut t)) ^ 2 < ε))) ∧
        (∀ {Δ_M : ℝ} {B : Finset ℝ},
          Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
          (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (∀ t ∈ B, ∀ R : ℝ, alpha0 T₀ ≤ R → R ≤ 3 * T₀ →
            (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
                t - R < ρ.im ∧ ρ.im ≤ t + R},
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 2 * M₀ * (R / alpha0 T₀)) →
          (∀ t ∈ B, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
            t - alpha0 T₀ < ρ.im → ρ.im ≤ t + alpha0 T₀ →
            Real.pi / ((M₀ + 1) * L_T T₀) ≤ |t - ρ.im|) →
          ∀ {ω_R : ℝ}, 0 ≤ ω_R →
            (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 t) ^ 2 < ε)) ∧
    (∃ A_m T_m : ℝ, 0 < A_m ∧ 10000 ≤ T_m ∧
      ∀ {T₀ s p : ℝ}, T_m ≤ T₀ →
        L_2 T₀ - 11 * L_3 T₀ ≤ s → s ≤ L_2 T₀ →
        1 ≤ p → p ≤ 3 / 2 →
        ∫ t in {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧
          ∀ R : ℝ, alpha0 T₀ ≤ R → R ≤ 3 * T₀ →
            (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
                t - R < ρ.im ∧ ρ.im ≤ t + R},
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 2 * topSliverM0 T₀ * (R / alpha0 T₀)},
          ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * p)) ≤
          Real.exp (A_m * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) * T₀ * Real.exp (p ^ 2 * s)) ∧
    (c < 2 →
      Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) atTop atTop ∧
      Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) := by
  have hb := BallotBessel.ZeroCutBridge.b22b_zero_cut_bridge_master_bundle hRH hc hε
  obtain ⟨C_CCM, T_ε, hCccm, hTe3, hfull⟩ := hb.1
  obtain ⟨A_m, T_m, hAm, hTm, hmom⟩ := hb.2.1
  refine ⟨⟨C_CCM, T_ε, hCccm, hTe3, fun {T₀} hT₀ => ?_⟩,
    ⟨A_m, T_m, hAm, hTm, fun {T₀ s p} hT hs1 hs2 hp1 hp2 => ?_⟩,
    fun hc2 => ?_⟩
  · obtain ⟨⟨boxes, safeCut, hpw, hcov, hrho, hbld_out, hlt1, hccm, hlift⟩, hdir⟩ := hfull hT₀
    refine ⟨⟨boxes, safeCut, hpw, ?_, ?_, ?_, hlt1, hccm, fun {Δ_M B} hΔ hB hsep => ?_⟩,
      fun {Δ_M B} hΔ hB hsep hbld hzsep {ω_R} hω => ?_⟩
    · intro a b hab hmass u hu
      dsimp only at hmass
      rw [finsum_badMassOpen_eq hRH T₀ a b] at hmass
      exact hcov ⟨a, b, hab, hu, hmass⟩
    · intro I hI
      dsimp only
      rw [finsum_badMassOpen_eq hRH T₀ I.1 I.2]
      exact hrho I hI
    · intro a b hab hout
      dsimp only
      rw [finsum_badMassOpen_eq hRH T₀ a b]
      exact hbld_out a b hab hout
    · obtain ⟨hinj, hcard, hmove, hIcc, hsep_safe, hprops, henergy⟩ := hlift hΔ hB hsep
      refine ⟨hinj, hcard, hmove, hIcc, hsep_safe, fun u hu => ?_, fun {ω_R} hω => ?_⟩
      · obtain ⟨hout, hbld_u, hsep_u⟩ := hprops u hu
        exact ⟨hout, (hasMidBLD_iff_raw T₀ (topSliverM0 T₀) u).mp hbld_u,
          (zero_sep_iff_raw T₀ (topSliverM0 T₀) u).mp hsep_u⟩
      · obtain ⟨_, _, hE1, hE2⟩ := henergy hω
        exact ⟨hE1, hE2⟩
    · exact (hdir hΔ hB hsep
        (fun t ht => (hasMidBLD_iff_raw T₀ (topSliverM0 T₀) t).mpr (hbld t ht))
        (fun t ht => (zero_sep_iff_raw T₀ (topSliverM0 T₀) t).mpr (hzsep t ht)) hω).2.2
  · have hset : {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧
        ∀ R : ℝ, alpha0 T₀ ≤ R → R ≤ 3 * T₀ →
          (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
              t - R < ρ.im ∧ ρ.im ≤ t + R},
            ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 2 * topSliverM0 T₀ * (R / alpha0 T₀)} =
        {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧ BallotBessel.OmniSqrt2.HasMidBLD T₀ (topSliverM0 T₀) t} := by
      ext t; exact and_congr_right fun _ => (hasMidBLD_iff_raw T₀ (topSliverM0 T₀) t).symm
    rw [hset]
    exact hmom hT hs1 hs2 hp1 hp2
  · have hc_pos : 0 < c := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hc
    have h2_lt : (2 : ℝ) < 2 * Real.sqrt 2 := hb.2.2.2.2.1.2.1
    exact ⟨hb.2.2.1 hc_pos (lt_trans hc2 h2_lt), hb.2.2.2.1 hc_pos hc2⟩

end

end BallotBessel.Paper
