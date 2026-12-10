/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteDecoupling.CRTShiftAndQuadForm
import BallotBessel.PilatteDecoupling.DecouplingThm33
import BallotBessel.PilatteDecoupling.HermitianInterlacing
import BallotBessel.PilatteDecoupling.IharaBass
import BallotBessel.PilatteDecoupling.LocalizedBandMatrix
import BallotBessel.PilatteDecoupling.PolyRootTransfer
import BallotBessel.PilatteDecoupling.PrimeFactorMoments
import BallotBessel.PilatteDecoupling.SchurSpectralTail
import BallotBessel.PilatteDecoupling.SpectralRadiusProp34
import BallotBessel.PilatteDecoupling.SpectralTransfer
import BallotBessel.PilatteDecoupling.TypicalRowBounds

/-!
# Paper B2-2 Unified (`TT25-D1`) — Master Barrel (`B22TT25Decoupling`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero analytic-bridge `structure`s, zero proxies) formalization of **Pilatte (`arXiv:2310.19357`)
§§3.2, 4, 5.1 & Tao–Teräväinen (`arXiv:2512.01739`) §3.1 Theorem 3.3** building directly on
`BallotBessel.PilatteWalks` and `BallotBessel.PilatteTrace`:

1. **Schur Inequality & Non-Backtracking Spectral Tail (`SchurSpectralTail`):**
   - `roots_charpoly_pow`, `schur_inequality` (`Lemma 5.1`), `schur_inequality_pow`,
     `pilatte_prop_4_7` (`Prop. 4.7`).
2. **Weighted Ihara–Bass Formula (`IharaBass`):**
   - `ihara_bass_weighted` (`Prop. 4.5`), `det_one_sub_nbMatrix_eq_prod_eigs`,
     `ihara_bass_primeGraph`.
3. **Real Symmetric Spectral Machinery (`HermitianInterlacing`, `PolyRootTransfer`,
   `TypicalRowBounds`, `SpectralTransfer`, `LocalizedBandMatrix`):**
   - `l1_linf_mulVec_norm_sq` (`Lemma 4.10`), `pilatte_lemma_4_11`, `pilatte_lemma_4_12`,
     `weyl_inequality_le` / `weyl_inequality_ge` (`Lemma 4.13`), `cauchy_interlacing`
     (`Lemma 4.14`), `pilatte_lemma_4_15`, `pilatte_lemma_4_16`.
4. **Norton Prime-Factor Bounds & Spectral Radius (`PrimeFactorMoments`, `SpectralRadiusProp34`):**
   - `sum_choose_omegaSet_le`, `norton_omegaP_tail_bound`, `norton_omegaP_moment_bound`,
     `pilatte_prop_3_4` (`Prop. 3.4`).
5. **Pilatte Decoupling Inequality (`DecouplingThm33`):**
   - `tt25_pilatte_decoupling_exp`, `tt25_pilatte_decoupling_thm33`,
     `tt25_pilatte_decoupling_thm33_piFinset`, `tt25_pilatte_decoupling_thm33_zero_shift`,
     `tt25_pilatte_decoupling_thm33_complex` ready for direct import by **`TT25-D2`
     (`standalone-formalization`)**.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical Matrix
open Finset Matrix Real BallotBessel.PilatteWalks BallotBessel.PilatteTrace

noncomputable section

/-- **`TT25-D1` Master Bundle (`b22_tt25_decoupling_master_bundle`):**
Single pure-Mathlib (`Bucket B = 0`) theorem re-exporting:
1. Weighted Ihara–Bass formula (`ihara_bass_weighted`, Pilatte Prop. 4.5);
2. Schur inequality (`schur_inequality`, Pilatte Lemma 5.1) & `pilatte_prop_4_7`;
3. Spectral radius of restriction (`pilatte_prop_3_4`, Pilatte Prop. 3.4);
4. Pilatte decoupling inequality (`tt25_pilatte_decoupling_exp`, `tt25_pilatte_decoupling_thm33`,
   and complex 1-bounded `tt25_pilatte_decoupling_thm33_complex`, `TT25` Thm. 3.3 Eq. (3.7))
for direct downstream import by `TT25-D2` (`standalone-formalization`). -/
theorem b22_tt25_decoupling_master_bundle :
    -- (1) Pilatte Proposition 4.5 (finite-dimensional weighted Ihara–Bass formula over `ℝ`)
    (∀ {I : Finset ℤ} {E : Finset (ℤ × ℤ)},
        (∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I) →
        (∀ e ∈ E, (e.2, e.1) ∈ E) → (∀ e ∈ E, e.1 ≠ e.2) →
        ∀ {w : ℤ → ℤ → ℝ}, (∀ x y, w x y = w y x) →
        (∀ x y, (x, y) ∉ E → w x y = 0) →
        ∀ {u : ℝ}, (∀ e ∈ E, 1 - u ^ 2 * w e.1 e.2 ^ 2 ≠ 0) →
          (1 - u • nbMatrixK E w).det =
            (∏ e ∈ posEdges E, (1 - u ^ 2 * w e.1 e.2 ^ 2)) *
              (1 - u • adjMatrixK I w + u ^ 2 • (iharaD I w u - iharaO I w u)).det)
    -- (2) Pilatte Lemma 5.1 (Schur's inequality) & Proposition 4.7 (spectral tail of `M_Y`)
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
    -- (3) Pilatte Proposition 3.4 (spectral radius of restricted adjacency matrix `(A_ℤ)|_X`)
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
    -- (4) `TT25` Theorem 3.3 Eq. (3.7) (Pilatte decoupling: real exp, real `V^{0.51 J'}`, & complex)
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
  ⟨fun {_I} {_E} hE hsym hloop {_w} hw_symm hw_supp {_u} hden =>
    ihara_bass_weighted hE hsym hloop hw_symm hw_supp hden,
   ⟨fun M => schur_inequality M, @pilatte_prop_4_7⟩,
   @pilatte_prop_3_4,
   ⟨@tt25_pilatte_decoupling_exp, @tt25_pilatte_decoupling_thm33,
    @tt25_pilatte_decoupling_thm33_complex⟩⟩

/-- Concrete non-vacuity witness for `b22_tt25_decoupling_master_bundle`:
instantiates Schur's inequality (`Pillar (2)(a)`) directly from the master bundle on the concrete
`2 × 2` matrix `!![1, 1; 0, 1]`. -/
example :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    (M.charpoly.roots.map (fun z => ‖z‖ ^ 2)).sum ≤ (Matrix.trace (Mᴴ * M)).re :=
  b22_tt25_decoupling_master_bundle.2.1.1 !![1, 1; 0, 1]

end

end BallotBessel.PilatteDecoupling
