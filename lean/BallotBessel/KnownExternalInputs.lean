/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.Main
import BallotBessel.ChowlaShell.Main
import BallotBessel.ShortExpSum.Main
import BallotBessel.PilatteDecoupling.Main
import BallotBessel.NonPretentious.Main
import BallotBessel.CZCover.CZBesicovitchCore
import BallotBessel.CZCover.CZBesicovitchCover
import BallotBessel.CZCover.UniformGrowingHarper
import BallotBessel.OmniSqrt2.MVGaussianTransfer
import BallotBessel.MultiShell.UniformJNegMoment
import MultiscaleBulk.Bulk.CCMShortInterval

/-!
# Table B — Formalized Classical and External Prerequisites (`KnownExternalInputs`)

Strictly segregated from Table A (`Statement*.lean`, `comparator-*.json`, and `Headline.lean`).
Every declaration here formalizes a classical or previously published theorem directly from Mathlib
for end-to-end formal-verification completeness; none is claimed as new mathematics.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal Matrix
open Complex Real Finset Filter MeasureTheory ProbabilityTheory Set Matrix
open BallotBessel.ProbEngine
open BallotBessel.ChowlaShell
open BallotBessel.ShortExpSum
open BallotBessel.PilatteDecoupling
open BallotBessel.PilatteWalks
open BallotBessel.PilatteTrace
open BallotBessel.NonPretentious
open BallotBessel.CZCover
open BallotBessel.OmniSqrt2
open BallotBessel.MultiShell
open MultiscaleBulk.Bulk
open MultiscaleBulk.Obstructions (stdGaussTail)
open HardGapBarrier1 (HardGap J_neg)
open HardGapBarrier1.HarperComb (harperT0Min)
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.KnownExternalInputs

noncomputable section

private lemma known_zerosIn_eq_raw (T₁ T₂ : ℝ) :
    Zeta23.zerosIn T₁ T₂ =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂} := by
  ext ρ
  simp [Zeta23.zerosIn, Zeta23.IsNontrivialZero, and_assoc]

private lemma known_finsum_Ncount_eq_cast (T₁ T₂ : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      (Zeta23.Ncount T₁ T₂ : ℝ) := by
  rw [← known_zerosIn_eq_raw T₁ T₂,
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Nat.cast_sum]
  rfl

private lemma known_finsum_filter_zeros_eq (T : ℝ) (S : Set ℂ) (f : ℂ → ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} ∩ S,
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * f ρ) =
      ∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S), (Zeta23.zeroMult ρ : ℝ) * f ρ := by
  have hfin : ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} ∩ S).Finite := by
    rw [← known_zerosIn_eq_raw T (2 * T)]
    exact (Zeta23.zerosIn_finite T (2 * T)).inter_of_left S
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ρ
  simp [zerosFinset, known_zerosIn_eq_raw, Set.Finite.mem_toFinset]

/-- **Table B.1 (Known Classical; Ballot, Williams 1974, Khas'minskii 1959, Girsanov 1960).** -/
theorem known_ballot_bessel_khas :
    (∀ {y L₂ : ℝ}, 0 < y → 0 < L₂ →
      ∫ s in Ioo 0 L₂, firstPassageDensity y s = 2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt L₂))
    ∧ (∀ {K : ℕ} {y : ℝ}, 1 ≤ K → Real.sqrt (2 * (K : ℝ)) ≤ y →
        ∑ kStar ∈ Finset.Icc 1 K,
          ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} ≤
          ENNReal.ofReal (256 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))))
    ∧ (∫ r in Ioi (0 : ℝ), Real.exp (-r) * bessel3Green0 r = 4)
    ∧ (2 * ∫ r₁ in Ioi (0 : ℝ), Real.exp (-r₁) * bessel3Green0 r₁ *
        (∫ r₂ in Ioi (0 : ℝ), Real.exp (-r₂) * bessel3Green r₁ r₂) ≤ 32)
    ∧ (∀ {kStar : ℕ}, 1 ≤ kStar →
        (∫⁻ z, ({z : Fin kStar → ℝ | ∀ j < kStar, driftedWalk 1 z j < driftedWalk 1 z kStar}).indicator
            (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (kStar + 1),
              Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2)) z
          ∂(stdWalkMeasure kStar)) /
        stdWalkMeasure kStar {z | ∀ j < kStar, driftedWalk 1 z j < driftedWalk 1 z kStar} ≤
          ENNReal.ofReal ((10 : ℝ) ^ 19))
    ∧ (∀ {m : ℝ}, -1 ≤ m →
        sSup ((fun x : ℝ => ∫ y in (-m)..1, killedGreen x y) '' Iic 1) = 2 * (m + 1) ^ 2)
    ∧ (∀ {m : ℝ}, 0 ≤ m → ∀ (N : ℕ) (x T : ℝ),
        stdWalkMeasure N {z | T ≤ killedOccTime (Icc (-m) 1) x N z} ≤
          ENNReal.ofReal (2 * Real.exp (-T / (8 * (m + 5) ^ 2))))
    ∧ ((∀ m : ℕ, 3 * Real.exp 3 / (512 * Real.pi ^ 2) ≤
          3 * Real.exp (m : ℝ) / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 4))
        ∧ (1 / 100 : ℝ) < 3 * Real.exp 3 / (512 * Real.pi ^ 2))
    ∧ (∀ {s : ℕ} {m : ℝ}, 1 ≤ s → 0 ≤ m →
        ENNReal.ofReal (Real.exp (s : ℝ)) *
          stdWalkMeasure s {z | (∀ j ∈ Finset.Icc 1 s, driftedWalk 1 z j < 1) ∧
            driftedWalk 1 z s ∈ Ioc (-(m + 1)) (-m)} ≤
          ENNReal.ofReal (540 * (m + 4) * Real.exp (2 * (m + 1)) / ((s : ℝ) ^ (3 / 2 : ℝ))))
    ∧ (∀ {K kStar : ℕ}, 1 ≤ kStar → kStar ≤ K →
        (∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar}).indicator
            (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1),
              Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2)) z
          ∂(stdWalkMeasure K)) /
        stdWalkMeasure K {z | firstMaxAt 1 z kStar} ≤
          ENNReal.ofReal (2 * ((10 : ℝ) ^ 19 + 13)))
    ∧ (∀ a : ℝ, 0 < a →
        (Tendsto (fun L₂ : ℝ => L₂ ^ ((1 / 2 : ℝ) - a ^ 2)) atTop (𝓝 0) ↔ 1 / Real.sqrt 2 < a))
    ∧ (∀ {c : ℝ}, Real.sqrt 2 < c → ∀ C_bulk C_tail : ℝ,
        let a : ℝ := (c + Real.sqrt 2) / 4
        1 / Real.sqrt 2 < a ∧ 2 * a < c
        ∧ Tendsto (fun L₂ : ℝ =>
            C_bulk * Real.exp (-c * Real.sqrt (L₂ * Real.log L₂)) *
              Real.exp (2 * (a * Real.sqrt (L₂ * Real.log L₂)))) atTop (𝓝 0)
        ∧ Tendsto (fun L₂ : ℝ =>
            C_tail * ballotTailIntegral L₂ (a * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0)) :=
  b22_ballot_bessel_khas_master_bundle

/-- **Table B.2 (Known External; Tao–Teräväinen 2025 Thm. 3.1(ii) & 2-Sided Shell Covariance, unconditional).** -/
theorem known_tt25_chowla_shell_covariance :
    (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ} {h : ℕ}, X₀ ≤ X → 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ c →
        (1 / Real.log X) * ∫ N in Set.Icc (Real.sqrt X) X,
          |(1 / N) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| / N ≤
          C * (Real.log X) ^ (-c)) ∧
    (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C * (Real.log X) ^ (-c) ∧
          ∀ {h : ℕ}, 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ c →
            ∀ {N : ℝ}, N ∈ Set.Icc (Real.sqrt X) X \ E →
              |(1 / N) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
                (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤
                C * (Real.log X) ^ (-c)) ∧
    (∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {ω₁ ω₂ : ℝ},
              ω₁ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
              ω₂ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
                ‖(((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
                    (fejerWindowShifted (t / T₀) : ℂ) *
                      shellPoly (Real.exp ω₁ * T₀ / (2 * Real.pi)) (2 * (Real.exp ω₁ * T₀ / (2 * Real.pi))) t *
                      starRingEnd ℂ (shellPoly (Real.exp ω₂ * T₀ / (2 * Real.pi)) (2 * (Real.exp ω₂ * T₀ / (2 * Real.pi))) t)) -
                  (((6 / Real.pi ^ 2) * max 0 (Real.log 2 - |ω₁ - ω₂|) : ℝ) : ℂ)‖ ≤
                  C' * (Real.log T₀) ^ (-c')) ∧
    (∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {ω : ℝ}, ω ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
              (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
              shellEnergySmooth (Real.exp ω) T₀ ≤ (1 / 2 : ℝ) ∧
              (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀) ∧
    (∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {R : ℕ} {ω : Fin R → ℝ},
              (∀ r : Fin R, ω r ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X))) →
                |((1 / T₀) * ∫ t : ℝ,
                    fejerWindowShifted (t / T₀) *
                      ‖∑ r : Fin R, shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀ t‖ ^ 2) -
                  (6 / Real.pi ^ 2) * ∑ r : Fin R, ∑ s : Fin R, shellInnerProd 1 2 (fun _ => 1) (ω r) (ω s)| ≤
                  C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c') ∧
                ((∀ r s : Fin R, r ≠ s → Real.log (2 / 1) ≤ |ω r - ω s|) →
                  |((1 / T₀) * ∫ t : ℝ,
                      fejerWindowShifted (t / T₀) *
                        ‖∑ r : Fin R, shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀ t‖ ^ 2) -
                    (6 / Real.pi ^ 2) * ∑ r : Fin R, shellInnerProd 1 2 (fun _ => 1) (ω r) (ω r)| ≤
                    C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c'))) :=
  b22_tt25_chowla_master_bundle

/-- **Table B.3 (Known External; Matomäki–Radziwiłł–Tao 2015 Thm. 1.7, unconditional).** -/
theorem known_mrt15_short_exp_sum :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 100 →
        ∀ X : ℝ, X₀ ≤ X →
          ∀ N' : ℝ, X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
            ∀ M : ℕ, Real.exp ((Real.log X) ^ ((1 - ε₁) / 10)) ≤ (M : ℝ) →
              (M : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) →
              ∀ α : ℝ,
                (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                  ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M),
                    (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ ≤
                  C * (Real.log X) ^ (-c) :=
  tt25_short_exp_sum_mu

/-- **Table B.4 (Known External; Pilatte 2023 & Tao–Teräväinen 2025 Thm. 3.3 Decoupling, unconditional).** -/
theorem known_pilatte_decoupling :
    (∀ {I : Finset ℤ} {E : Finset (ℤ × ℤ)},
        (∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I) →
        (∀ e ∈ E, (e.2, e.1) ∈ E) → (∀ e ∈ E, e.1 ≠ e.2) →
        ∀ {w : ℤ → ℤ → ℝ}, (∀ x y, w x y = w y x) →
        (∀ x y, (x, y) ∉ E → w x y = 0) →
        ∀ {u : ℝ}, (∀ e ∈ E, 1 - u ^ 2 * w e.1 e.2 ^ 2 ≠ 0) →
          (1 - u • nbMatrixK E w).det =
            (∏ e ∈ posEdges E, (1 - u ^ 2 * w e.1 e.2 ^ 2)) *
              (1 - u • adjMatrixK I w + u ^ 2 • (iharaD I w u - iharaO I w u)).det)
    ∧ ((∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
          (M.charpoly.roots.map (fun z => ‖z‖ ^ 2)).sum ≤ (Matrix.trace (Mᴴ * M)).re)
      ∧ (∀ {ε₁ : ℝ} {H J J' : ℕ}, 0 < ε₁ → ε₁ ≤ 1 / 2000 →
          Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) → 1 ≤ J →
          (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) → 1 ≤ J' →
          ∀ {idx : Fin J' → Fin J}, StrictMono idx →
          ∀ {V_bd : ℝ}, pilatteVMax ε₁ H J ≤ V_bd →
          ∀ {c : ℕ → ℝ}, (∀ d, |c d| ≤ 1) →
          ∀ {a b : ℤ}, Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ) →
            let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
            let Y : Set ℤ := typicalSetYL P (pilatteL ε₁ H)
            let M_Y := nbMatrix (primeDirEdges P (Finset.Icc a b)) (centeredWeight c P Y (Finset.Icc a b))
            let R : ℝ := Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2)
            (((Finset.Icc a b).filter (fun n => n ∉ Y)).card : ℝ) ≤
              (pilatteH0 ε₁ H) ^ (-(1 / 3 : ℝ)) * ((Finset.Icc a b).card : ℝ) ∧
            ((((M_Y.map Complex.ofReal).charpoly.roots.filter (fun z => R ≤ ‖z‖)).card : ℝ) ≤
              ((Finset.Icc a b).card : ℝ) / (H : ℝ) ^ 3)))
    ∧ (∀ {ε₁ : ℝ} {H J J' : ℕ}, 0 < ε₁ → ε₁ ≤ 1 / 2000 →
        Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) → 1 ≤ J →
        (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) → 1 ≤ J' →
        ∀ {idx : Fin J' → Fin J}, StrictMono idx →
        ∀ {c : ℕ → ℝ}, (∀ d, |c d| ≤ 1) →
        ∀ {a b : ℤ}, Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ) →
          let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
          let V₀ : ℝ := pilatteVMax ε₁ H J
          let I := Finset.Icc a b
          ∃ X : Finset ℤ, ∃ hX : X ⊆ I,
            (((I \ X).card : ℝ) ≤ 7 * Real.exp (-((J' : ℝ) * V₀) / 3) * (I.card : ℝ)) ∧
            ∀ j, |(isHermitian_submatrix (adjMatrix_centeredWeight_isHermitian c P Set.univ I)
              (fun x : {x // x ∈ X} => (⟨x.1, hX x.2⟩ : {x // x ∈ I}))).eigenvalues₀ j| ≤
              2 * Real.exp (12 * (J' : ℝ)) * V₀ ^ ((J' : ℝ) / 2))
    ∧ ((∀ {ε₁ : ℝ} {H J J' : ℕ}, 0 < ε₁ → ε₁ ≤ 1 / 2000 →
          Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) → 1 ≤ J →
          (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) → 1 ≤ J' →
          ∀ {idx : Fin J' → Fin J}, StrictMono idx →
          ∀ {V_bd : ℝ}, pilatteVMax ε₁ H J ≤ V_bd →
          ∀ {c : ℕ → ℝ}, (∀ d, |c d| ≤ 1) →
          ∀ {g : ℤ → ℝ}, (∀ n, |g n| ≤ 1) →
          ∀ (b_res : ℕ → ℤ) {σ : ℤ}, (σ = 1 ∨ σ = -1) →
          ∀ {a b : ℤ}, Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ) →
            let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
            |∑ d ∈ primeProducts P, c d *
              ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
                ∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n| ≤
              2 * Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2) * ((Finset.Icc a b).card : ℝ))
      ∧ (∀ {ε₁ : ℝ} {H J J' : ℕ}, 0 < ε₁ → ε₁ ≤ Real.exp (-1201) →
          Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) → 1 ≤ J →
          (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) → 1 ≤ J' →
          ∀ {idx : Fin J' → Fin J}, StrictMono idx →
          ∀ {V_bd : ℝ}, pilatteVMax ε₁ H J ≤ V_bd →
          ∀ {c : ℕ → ℝ}, (∀ d, |c d| ≤ 1) →
          ∀ {g : ℤ → ℝ}, (∀ n, |g n| ≤ 1) →
          ∀ (b_res : ℕ → ℤ) {σ : ℤ}, (σ = 1 ∨ σ = -1) →
          ∀ {a b : ℤ}, Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ) →
            let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
            |∑ d ∈ primeProducts P, c d *
              ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
                ∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n| ≤
              2 * V_bd ^ ((51 / 100 : ℝ) * (J' : ℝ)) * ((Finset.Icc a b).card : ℝ))
      ∧ (∀ {ε₁ : ℝ} {H J J' : ℕ}, 0 < ε₁ → ε₁ ≤ Real.exp (-1201) →
          Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) → 1 ≤ J →
          (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) → 1 ≤ J' →
          ∀ {idx : Fin J' → Fin J}, StrictMono idx →
          ∀ {V_bd : ℝ}, pilatteVMax ε₁ H J ≤ V_bd →
          ∀ {c : ℕ → ℝ}, (∀ d, |c d| ≤ 1) →
          ∀ {g : ℤ → ℂ}, (∀ n, ‖g n‖ ≤ 1) →
          ∀ (b_res : ℕ → ℤ) {σ : ℤ}, (σ = 1 ∨ σ = -1) →
          ∀ {a b : ℤ}, Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ) →
            let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
            ‖∑ d ∈ primeProducts P, (c d : ℂ) *
              ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
                ((∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n : ℝ) : ℂ)‖ ≤
              12 * V_bd ^ ((51 / 100 : ℝ) * (J' : ℝ)) * ((Finset.Icc a b).card : ℝ))) :=
  b22_tt25_decoupling_master_bundle

/-- **Table B.5 (Known Classical; Vinogradov–Korobov 1958 ZFR & Non-Pretentiousness of `μ`, unconditional).** -/
theorem known_vk_zfr_and_nonpretentious :
    (∃ c_cl : ℝ, 0 < c_cl ∧ c_cl ≤ 1 / 4 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {σ t : ℝ},
        5 ≤ |t| →
        1 - c_cl / Real.log (((q : ℝ) + 2) * (|t| + 2)) ≤ σ →
        χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
    (∃ c_vk : ℝ, 0 < c_vk ∧ c_vk ≤ 1 / 4 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {σ t : ℝ},
        Real.exp 100 ≤ |t| →
        (q : ℝ) ≤ (Real.log (|t| + 2)) ^ (1 / 25 : ℝ) →
        1 - c_vk / ((Real.log (|t| + 2)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (|t| + 2))) ^ (1 / 3 : ℝ)) ≤ σ →
        χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
    (∃ c₀ C₀ C₁ X₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < C₁ ∧ 16 ≤ X₀ ∧
      (∀ X : ℝ, X₀ ≤ X →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
            c₀ * Real.log (Real.log X) - C₀ ≤
              pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
                (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)) X) ∧
      (∀ X : ℝ, X₀ ≤ X →
        Real.exp (-muUniformM X (X ^ 2) ((Real.log X) ^ (1 / 125 : ℝ))) ≤
          C₁ * (Real.log X) ^ (-c₀))) :=
  ⟨classical_LFunction_zfr, vk_LFunction_zfr, b22_tt25_nonpretentious_master_bundle⟩

/-- **Table B.6 (Known Classical/External; Besicovitch, Calderón–Zygmund, CCM 2013, Harper 2013, ABR 2017).** -/
theorem known_besicovitch_cz_harper_abr :
    (∀ S : Finset (ℝ × ℝ), ∃ B : Finset (ℝ × ℝ), B ⊆ S ∧
      (⋃ I ∈ B, Set.Icc I.1 I.2) = (⋃ I ∈ S, Set.Icc I.1 I.2) ∧
      ∀ x : ℝ, (B.filter (fun I => x ∈ Set.Icc I.1 I.2)).card ≤ 2) ∧
    (∀ (Z : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ Z, 1 ≤ m γ) →
      ∀ {T M₀ : ℝ}, 2 * Real.pi < T → 0 < M₀ →
        ∃ (boxes rawComps : List (ℝ × ℝ)),
          rawComps.Pairwise (fun a b => a.2 ≤ b.1) ∧
          (∀ u : ℝ, u ∈ czSuperlevel Z m (alpha0 T) M₀ ↔ ∃ C ∈ rawComps, C.1 < u ∧ u < C.2) ∧
          (∀ I ∈ boxes, 1 ≤ unfoldedWidth T I.1 I.2) ∧
          boxes.Pairwise (fun a b => a.2 < b.1) ∧
          czSuperlevel Z m (alpha0 T) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
          (boxes.map (fun I => unfoldedWidth T I.1 I.2)).sum ≤
            3 * (rawComps.map (fun C => unfoldedWidth T C.1 C.2)).sum ∧
          (∀ I ∈ boxes,
            M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T I.1 I.2 ∧
            (∀ γ ∈ Z, Real.pi / ((M₀ + 1) * L_T T) ≤ |I.1 - γ|) ∧
            (∀ γ ∈ Z, Real.pi / ((M₀ + 1) * L_T T) ≤ |I.2 - γ|) ∧
            IsBoundaryDensityBounded Z m (alpha0 T) M₀ I.1 ∧
            IsBoundaryDensityBounded Z m (alpha0 T) M₀ I.2) ∧
          IsBLDOutside Z m (alpha0 T) M₀ boxes ∧
          (∀ (Zg E : Finset ℝ) {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → 18 / δ ≤ M₀ →
            Z ⊆ Zg ∪ E → (∀ γ ∈ Zg, m γ = 1) →
            (∀ γ₁ ∈ Zg, ∀ γ₂ ∈ Zg, γ₁ < γ₂ → δ * alpha0 T ≤ γ₂ - γ₁) →
            ∀ I ∈ boxes, (1 / 2 : ℝ) * badMassOpen Z m I.1 I.2 ≤ badMassOpen E m I.1 I.2)) ∧
    (∃ T₀ C_CCM : ℝ, 1000 ≤ T₀ ∧ 0 < C_CCM ∧
      ∀ (_hRH : RiemannHypothesis) {T t h : ℝ},
        T₀ ≤ T → T / 2 ≤ t → t ≤ 3 * T → 0 ≤ h → h ≤ 1 →
        let zerosI : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ t < ρ.im ∧ ρ.im ≤ t + h}
        let NcountI : ℝ := ∑ᶠ ρ ∈ zerosI, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
        |NcountI - (h / (2 * Real.pi)) * L_T T| ≤ C_CCM * (L_T T / L_2 T)) ∧
    (∀ (_hRH : RiemannHypothesis) {K_max : ℝ}, (1 / 2 : ℝ) ≤ K_max →
      ∃ A_Har T₀ : ℝ, 0 < A_Har ∧ 1000 ≤ T₀ ∧
        ∀ {T k C₀ C₁ : ℝ}, T₀ ≤ T → 1 / 2 ≤ k → k ≤ K_max → 1 ≤ C₀ →
          2 ≤ C₁ → C₁ ≤ L_2 T / 4 →
          let zeros : Set ℂ :=
            {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
          ∑ᶠ ρ ∈ zeros ∩ B_L T C₀ C₁,
            ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
            C₀ ^ k * Real.exp (A_Har * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) *
              T * (L_T T) ^ ((k - 1) ^ 2)) ∧
    (∀ {δ_gap : ℝ}, 0 < δ_gap → δ_gap ≤ 1 / 2 →
      ∃ C_unif : ℝ, 0 < C_unif ∧
        ∀ k ∈ Set.Icc (1 : ℝ) 2, ∀ T₀ : ℝ, harperT0Min ≤ T₀ →
          RiemannHypothesis → HardGap δ_gap T₀ →
          J_neg k T₀ ≤ C_unif * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2)) ∧
    (∀ {K : ℕ} {σ R T E_cf : ℝ}, 0 < σ → 0 < R → 0 < T → 0 ≤ E_cf →
      ∀ (S : Fin K → Finset ℕ) (a : ℕ → ℝ) {v : Fin K → ℝ≥0},
        (∀ r : Fin K, v r ≠ 0) →
        (∀ ξ : Fin K → ℝ, ∑ r : Fin K, (ξ r) ^ 2 ≤ R ^ 2 →
          ‖((1 / (T : ℂ)) * ∫ t in T..(2 * T),
              Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I)) -
            ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ)‖ ≤ E_cf) →
        ∀ {g : (Fin K → ℝ) → ℝ}, (∀ u, 0 ≤ g u) → Integrable g volume →
          |((1 / T) * ∫ t in T..(2 * T), gaussianSmoothed σ g (fun r => primeShellPoly (S r) a t)) -
            ∫ z : Fin K → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v)| ≤
          ((∫ u : Fin K → ℝ, g u) / (2 * Real.pi) ^ K) *
            ((Real.sqrt (2 * Real.pi) / σ) ^ K * E_cf +
              2 * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K)) := by
  refine ⟨fun S => besicovitch_1d_overlap_le_two S,
    fun Z m hm {_T _M₀} hT hM₀ => cz_besicovitch_nudge_merge_theorem Z m hm hT hM₀,
    ?_,
    fun hRH {K_max} hKm => ?_,
    fun hδ0 hδh => hardgap_harper_J_neg_bound_uniform_Icc_one_two hδ0 hδh,
    @mv_gaussian_smoothed_transfer⟩
  · obtain ⟨T₀, C_CCM, hT₀, hC, hbd⟩ := rh_ccm_short_interval_zero_count
    refine ⟨T₀, C_CCM, hT₀, hC, fun hRH {T t h} hT htlo hthi hh0 hh1 => ?_⟩
    simpa only [known_finsum_Ncount_eq_cast] using hbd hRH hT htlo hthi hh0 hh1
  · obtain ⟨A_Har, T₀, hA, hT₀, hbd⟩ := f153_uniform_growing_C1_bound hRH hKm
    refine ⟨A_Har, T₀, hA, hT₀, fun {T k C₀ C₁} hT hk1 hk2 hC₀ hC₁1 hC₁2 => ?_⟩
    have hJ := (hbd hT hk1 hk2 hC₀ hC₁1 hC₁2).2
    simpa only [known_finsum_filter_zeros_eq, J_neg_subset] using hJ

end

end BallotBessel.KnownExternalInputs
