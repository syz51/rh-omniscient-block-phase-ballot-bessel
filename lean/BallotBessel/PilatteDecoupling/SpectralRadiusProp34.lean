/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteDecoupling.LocalizedBandMatrix
import BallotBessel.PilatteDecoupling.SchurSpectralTail
import BallotBessel.PilatteDecoupling.SpectralTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Radius of Restricted Adjacency Matrix (`Pilatte` §3.2, Proposition 3.4)

Pure-Mathlib (`Bucket B = 0`) proof of Pilatte Proposition 3.4 (`pilatte_prop_3_4`):
combining `pilatte_prop_4_7` (spectral tail of `M_Y`), `pilatte_lemma_4_15` (Ihara–Bass transfer to
`A_Y|_{I_typ}`), `pilatte_lemma_4_16` (localized band excision to `I_typ ∩ E`), and
`norton_omegaP_tail_bound` (`|I \ I_typ| ≤ 5 exp(-J' V₀ / 3) N`), we obtain a dense subset
`X ⊆ I = Finset.Icc a b` such that:
1. `|I \ X| ≤ 7 * exp(-J' V₀ / 3) * N`;
2. Every eigenvalue `λ` of `(A_ℤ)|_X` satisfies `|λ| ≤ 2 * exp(12 * J') * V₀ ^ (J' / 2)`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical Matrix
open Finset Matrix Real BallotBessel.PilatteWalks BallotBessel.PilatteTrace

noncomputable section

/-- Symmetry of `adjMatrix I (centeredWeight c P Y I)`. -/
lemma adjMatrix_centeredWeight_isHermitian {J' : ℕ} (c : ℕ → ℝ) (P : Fin J' → Finset ℕ)
    (Y : Set ℤ) (I : Finset ℤ) :
    (adjMatrix I (centeredWeight c P Y I)).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext x y
  simp [adjMatrix, Matrix.conjTranspose_apply, centeredWeight_symm]

/-- Strict upper bound `d < H` for every `d ∈ primeProducts` of a Pilatte sub-selection. -/
lemma pilatte_primeProducts_lt_H {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    {idx : Fin J' → Fin J} (hidx : StrictMono idx) :
    ∀ d ∈ primeProducts (fun k => pilattePrimeSet ε₁ H J (idx k).1), d < H := by
  have h23 := pilatte_lemma_2_3 hε (by linarith) (pilatte_H_ge_200 hε hε_le hH) hJ0 hJ
  have hH0_big : (1000 : ℝ) ≤ Real.log (pilatteH0 ε₁ H) := by
    rw [pilatteH0, Real.log_exp]
    exact le_trans (by norm_num : (1000 : ℝ) ≤ (10 : ℝ) ^ 20)
      (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith))
  have hne : ∀ j : Fin J, (pilattePrimeSet ε₁ H J j.1).Nonempty := fun j => by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hVj0 : pilatteVj ε₁ H J j.1 = 0 := by unfold pilatteVj; simp [hemp]
    have h1 := (abs_le.mp (h23.2.2.2.1 j.1 j.2)).1
    have hratio : 1 / (2 * ε₁) ≤ ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h1000 : (1000 : ℝ) ≤ 1 / (2 * ε₁) := by rw [le_div_iff₀ (by positivity)]; linarith
    have herr : 32 / Real.log (pilatteH0 ε₁ H) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  intro d hd
  obtain ⟨f, hf, rfl⟩ := mem_primeProducts_iff.mp hd
  let g : Fin J → ℕ := fun j =>
    if h : ∃ k : Fin J', idx k = j then f (Classical.choose h) else (hne j).choose
  have hg : ∀ j : Fin J, g j ∈ pilattePrimeSet ε₁ H J j.1 := fun j => by
    dsimp only [g]; split_ifs with h
    · have hk := hf (Classical.choose h); rwa [Classical.choose_spec h] at hk
    · exact (hne j).choose_spec
  have hprod_lt : (∏ j : Fin J, (g j : ℝ)) < (H : ℝ) := (h23.2.2.1 g hg).1
  have hle_prod : (∏ k : Fin J', f k) ≤ ∏ j : Fin J, g j := by
    have himg : (∏ k : Fin J', f k) = ∏ j ∈ Finset.univ.image idx, g j := by
      rw [Finset.prod_image (fun _ _ _ _ h => hidx.injective h)]
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [g]
      have hex : ∃ k' : Fin J', idx k' = idx k := ⟨k, rfl⟩
      rw [dite_eq_left hex, hidx.injective (Classical.choose_spec hex)]
    rw [himg]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      (fun j _ _ => ((h23.2.1 j.1 j.2 (g j) (hg j)).1).one_le)
  have hle_prod_r : ((∏ k : Fin J', f k : ℕ) : ℝ) ≤ ((∏ j : Fin J, g j : ℕ) : ℝ) := by
    exact_mod_cast hle_prod
  have hnat : ((∏ k : Fin J', f k : ℕ) : ℝ) < (H : ℝ) :=
    lt_of_le_of_lt hle_prod_r (by simpa [Nat.cast_prod] using hprod_lt)
  exact_mod_cast hnat

/-- **Pilatte Proposition 3.4 (`pilatte_prop_3_4`):**
In Pilatte's regime (`0 < ε₁ ≤ 1/2000`, `exp(exp(1000 / ε₁²)) ≤ H`, `1 ≤ J ≤ ε₁² log log H`,
`1 ≤ J'`, `StrictMono idx : Fin J' → Fin J`, `|c d| ≤ 1`, `exp((log H)^{201/100}) ≤ N`),
setting `P k := pilattePrimeSet ε₁ H J (idx k).1` and `V₀ := pilatteVMax ε₁ H J`:
there exists a subset `X ⊆ Finset.Icc a b` such that:
1. `((Finset.Icc a b \ X).card : ℝ) ≤ 7 * exp(-((J' : ℝ) * V₀) / 3) * N`;
2. Every eigenvalue `λ` of `(A_ℤ)|_X` satisfies `|λ| ≤ 2 * exp(12 * J') * V₀ ^ (J' / 2)`. -/
theorem pilatte_prop_3_4 {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    let V₀ : ℝ := pilatteVMax ε₁ H J
    let I := Finset.Icc a b
    ∃ X : Finset ℤ, ∃ hX : X ⊆ I,
      (((I \ X).card : ℝ) ≤ 7 * Real.exp (-((J' : ℝ) * V₀) / 3) * (I.card : ℝ)) ∧
      ∀ j, |(isHermitian_submatrix (adjMatrix_centeredWeight_isHermitian c P Set.univ I)
        (fun x : {x // x ∈ X} => (⟨x.1, hX x.2⟩ : {x // x ∈ I}))).eigenvalues₀ j| ≤
        2 * Real.exp (12 * (J' : ℝ)) * V₀ ^ ((J' : ℝ) / 2) := by
  dsimp only
  set P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
  set V₀ : ℝ := pilatteVMax ε₁ H J
  set I := Finset.Icc a b
  set L : ℕ := pilatteL ε₁ H
  set Y : Set ℤ := typicalSetYL P L
  set R : ℝ := Real.exp (12 * (J' : ℝ)) * V₀ ^ ((J' : ℝ) / 2)
  have hV := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV_pos : 0 < V₀ := by linarith [hV.1]
  have hP := pilatte_subselection_primeFamily hε (by linarith) (pilatte_H_ge_200 hε hε_le hH)
    hJ0 hJ idx hidx
  have hH16 : 16 ≤ H := pilatte_H_ge16 hε (by linarith) (pilatte_H_ge_200 hε hε_le hH)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  -- Step 1: Proposition 4.7 gives `|I \ Y| ≤ H₀^{-1/3} N` and `#{‖λ(M_Y)‖ ≥ R} ≤ N / H³`
  obtain ⟨hY_dens, hMY_tail⟩ := pilatte_prop_4_7 hε hε_le hH hJ0 hJ hJ'0 hidx le_rfl hc hN
  -- Step 2: Lemma 4.15 transfers spectral tail from `M_Y` to `A_Y|_{I_typ}`
  have hR2 : 2 ≤ R := by
    have hJ'1 : (1 : ℝ) ≤ (J' : ℝ) := by exact_mod_cast hJ'0
    have he12 : (2 : ℝ) ≤ Real.exp (12 * (J' : ℝ)) := by
      linarith [Real.add_one_le_exp (12 * (J' : ℝ))]
    have hVpow : (1 : ℝ) ≤ V₀ ^ ((J' : ℝ) / 2) := Real.one_le_rpow hV.1 (by positivity)
    dsimp only [R]; nlinarith
  have hRsq : 5 * (3 * V₀) ^ J' ≤ R ^ 2 := by
    have hR2_eq : R ^ 2 = Real.exp (24 * (J' : ℝ)) * V₀ ^ J' := by
      dsimp only [R]
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (V₀ ^ ((J' : ℝ) / 2)),
        ← Real.rpow_mul hV_pos.le]
      congr 1
      · congr 1; push_cast; ring
      · rw [← Real.rpow_natCast V₀ J']; congr 1; push_cast; ring
    rw [hR2_eq, mul_pow]
    have h53 : 5 * (3 : ℝ) ^ J' ≤ (15 : ℝ) ^ J' := by
      have h5pow : (5 : ℝ) ≤ (5 : ℝ) ^ J' := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hJ'0
      calc 5 * (3 : ℝ) ^ J' ≤ (5 : ℝ) ^ J' * (3 : ℝ) ^ J' :=
            mul_le_mul_of_nonneg_right h5pow (by positivity)
        _ = (15 : ℝ) ^ J' := by rw [← mul_pow]; norm_num
    have h15e : (15 : ℝ) ^ J' ≤ Real.exp (24 * (J' : ℝ)) := by
      have h1 : (15 : ℝ) ≤ Real.exp 24 := by linarith [Real.add_one_le_exp (24 : ℝ)]
      rw [show Real.exp (24 * (J' : ℝ)) = Real.exp 24 ^ J' by
        rw [← Real.exp_nat_mul]; congr 1; ring]
      exact pow_le_pow_left₀ (by norm_num) h1 J'
    calc 5 * ((3 : ℝ) ^ J' * V₀ ^ J') = (5 * (3 : ℝ) ^ J') * V₀ ^ J' := by ring
      _ ≤ Real.exp (24 * (J' : ℝ)) * V₀ ^ J' := mul_le_mul_of_nonneg_right (h53.trans h15e) (by positivity)
  set Ityp := typicalPrimeSet P V₀ I
  let inc : {x // x ∈ Ityp} → {x // x ∈ I} := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
  let hAtyp := isHermitian_submatrix (iharaB_isHermitian I (centeredWeight_symm c P Y I) 0) inc
  have h415 := pilatte_lemma_4_15 hJ'0 hP hc Y I hR2 hRsq
  have hAtyp_tail : ((Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ Ityp}) =>
      2 * R < |hAtyp.eigenvalues₀ i|).card : ℝ) ≤ (I.card : ℝ) / (H : ℝ) ^ 3 := by
    have hstrict_le : ((nbMatrix (primeDirEdges P I) (centeredWeight c P Y I)).map Complex.ofReal).charpoly.roots.filter
          (fun z => R < ‖z‖) ≤
        ((nbMatrix (primeDirEdges P I) (centeredWeight c P Y I)).map Complex.ofReal).charpoly.roots.filter
          (fun z => R ≤ ‖z‖) := by
      refine Multiset.le_iff_count.mpr fun z => ?_
      rw [Multiset.count_filter, Multiset.count_filter]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (le_of_lt h1) h2
      · exact Nat.zero_le _
      · exact le_rfl
    have hcard_le : (Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ Ityp}) =>
        2 * R < |hAtyp.eigenvalues₀ i|).card ≤
        (((nbMatrix (primeDirEdges P I) (centeredWeight c P Y I)).map Complex.ofReal).charpoly.roots.filter
          (fun z => R ≤ ‖z‖)).card :=
      h415.trans (Multiset.card_le_card hstrict_le)
    have hR_eq : Real.exp ((12 * J' : ℕ) : ℝ) * V₀ ^ ((J' : ℝ) / 2) = R := by
      dsimp only [R]; push_cast; rfl
    have hMY_tail' : ((((nbMatrix (primeDirEdges P I) (centeredWeight c P Y I)).map Complex.ofReal).charpoly.roots.filter
        (fun z => R ≤ ‖z‖)).card : ℝ) ≤ (I.card : ℝ) / (H : ℝ) ^ 3 := by
      simpa only [hR_eq] using hMY_tail
    exact (Nat.cast_le.mpr hcard_le).trans hMY_tail'
  -- Step 3: Lemma 4.16 excises `E ⊆ I` with `|I \ E| ≤ 3 N / H` and all `|λ(A_Y|_{I_typ ∩ E})| ≤ 2 R`
  have h10H3 : 10 * H ^ 3 ≤ I.card := by
    have h4 : ((4 : ℕ) : ℝ) ≤ (Real.log (H : ℝ)) ^ (101 / 100 : ℝ) :=
      le_trans (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ 20)
        (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num))
    have hH4 : (H : ℝ) ^ 4 ≤ (I.card : ℝ) := pilatte_H_pow_le_N hε hε_le hH hN h4
    have h10 : 10 * H ^ 3 ≤ H ^ 4 := by
      have : 10 ≤ H := by omega
      calc 10 * H ^ 3 ≤ H * H ^ 3 := Nat.mul_le_mul_right _ this
        _ = H ^ 4 := by ring
    exact h10.trans (by exact_mod_cast hH4)
  have hband : ∀ m n : {x // x ∈ Ityp}, H ≤ (m.1 - n.1).natAbs →
      ((iharaB I (centeredWeight c P Y I) 0).submatrix inc inc) m n = 0 := by
    intro m n hdist
    simp only [Matrix.submatrix_apply, iharaB, zero_smul, sub_zero, adjMatrixK, centeredWeight]
    split_ifs with h
    · exfalso
      have hlt := pilatte_primeProducts_lt_H hε hε_le hH hJ0 hJ hidx _ h.2.2.2.2
      change ((m.1 - n.1).natAbs) < H at hlt
      omega
    · rfl
  obtain ⟨E, hEI, hE_dens, hE_eigs⟩ := pilatte_lemma_4_16 (by omega : 1 ≤ H) h10H3
    (Finset.filter_subset _ _) hAtyp hband (by linarith : 0 ≤ 2 * R) hAtyp_tail
  -- Step 4: Set `X := (Ityp ∩ E).filter (fun n => n ∈ Y)`
  let X := (Ityp ∩ E).filter fun n => n ∈ Y
  have hX_sub_IE : X ⊆ Ityp ∩ E := Finset.filter_subset _ _
  have hX_sub_I : X ⊆ I := fun x hx => hEI (Finset.mem_inter.mp (hX_sub_IE hx)).2
  refine ⟨X, hX_sub_I, ?_, ?_⟩
  · -- Density bound `|I \ X| ≤ |I \ Ityp| + |I \ E| + |I \ Y| ≤ 7 * exp(-J' V₀ / 3) * N`
    have hcov : I \ X ⊆ (I.filter fun n => 2 * (J' : ℝ) * V₀ < (omegaP P n : ℝ)) ∪
        (I \ E) ∪ (I.filter fun n => n ∉ Y) := by
      intro n hn
      obtain ⟨hnI, hnX⟩ := Finset.mem_sdiff.mp hn
      simp only [X, Ityp, typicalPrimeSet, Finset.mem_filter, Finset.mem_inter, hnI, true_and,
        not_and_or] at hnX
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, hnI, true_and]
      rcases hnX with (h1 | h2) | h3
      · left; left; exact not_le.mp h1
      · left; right; exact h2
      · right; exact h3
    have hcard_cov : ((I \ X).card : ℝ) ≤
        ((I.filter fun n => 2 * (J' : ℝ) * V₀ < (omegaP P n : ℝ)).card : ℝ) +
        ((I \ E).card : ℝ) + ((I.filter fun n => n ∉ Y).card : ℝ) := by
      have hnat : (I \ X).card ≤ (I.filter fun n => 2 * (J' : ℝ) * V₀ < (omegaP P n : ℝ)).card +
          (I \ E).card + (I.filter fun n => n ∉ Y).card :=
        (Finset.card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast hnat
    have htyp_tail := norton_omegaP_tail_bound hε hε_le hH hJ0 hJ hJ'0 hidx hN
    -- Show `H₀^{-1/3} ≤ exp(-J' V₀ / 3)` and `3 / H ≤ exp(-J' V₀ / 3)`
    have hX_pos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le (by positivity) (pilatte_X_pos hε hε_le hH)
    have hX1 : (1 : ℝ) ≤ Real.log (H : ℝ) := by linarith [pilatte_X_pos hε hε_le hH]
    have hJV_le_logH0 : (J' : ℝ) * V₀ ≤ (Real.log (H : ℝ)) ^ (1 - ε₁) := by
      calc (J' : ℝ) * V₀ ≤ (Real.log (H : ℝ)) ^ (ε₁ / 2) * (Real.log (H : ℝ)) ^ (ε₁ / 2) :=
            mul_le_mul (pilatte_J'_le_rpow hε hε_le hH hJ (pilatte_J'_le_J hidx)) hV.2.2
              hV_pos.le (by positivity)
        _ = (Real.log (H : ℝ)) ^ ε₁ := by rw [← Real.rpow_add hX_pos]; ring_nf
        _ ≤ (Real.log (H : ℝ)) ^ (1 - ε₁) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hH0_le : (pilatteH0 ε₁ H) ^ (-(1 / 3 : ℝ)) ≤ Real.exp (-((J' : ℝ) * V₀) / 3) := by
      unfold pilatteH0
      rw [← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      linarith
    have h3H_le : 3 / (H : ℝ) ≤ Real.exp (-((J' : ℝ) * V₀) / 3) := by
      have hlogH0_le : (Real.log (H : ℝ)) ^ (1 - ε₁) ≤ Real.log (H : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 1 - ε₁ ≤ 1)
      have h3_le : (3 : ℝ) ≤ Real.exp (Real.log (H : ℝ) / 2) := by
        have hXbig := pilatte_X_pos hε hε_le hH
        linarith [Real.add_one_le_exp (Real.log (H : ℝ) / 2)]
      rw [div_le_iff₀ hH_pos, ← Real.exp_log hH_pos, ← Real.exp_add]
      calc (3 : ℝ) ≤ Real.exp (Real.log (H : ℝ) / 2) := h3_le
        _ ≤ Real.exp (-((J' : ℝ) * V₀) / 3 + Real.log (H : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hN_nn : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
    have hY_le : ((I.filter fun n => n ∉ Y).card : ℝ) ≤ Real.exp (-((J' : ℝ) * V₀) / 3) * (I.card : ℝ) :=
      hY_dens.trans (mul_le_mul_of_nonneg_right hH0_le hN_nn)
    have hE_le : ((I \ E).card : ℝ) ≤ Real.exp (-((J' : ℝ) * V₀) / 3) * (I.card : ℝ) := by
      calc ((I \ E).card : ℝ) ≤ 3 * (I.card : ℝ) / (H : ℝ) := hE_dens
        _ = (3 / (H : ℝ)) * (I.card : ℝ) := by ring
        _ ≤ Real.exp (-((J' : ℝ) * V₀) / 3) * (I.card : ℝ) := mul_le_mul_of_nonneg_right h3H_le hN_nn
    linarith
  · -- Eigenvalue bound: on `X`, `(A_ℤ)|_X = (A_Y)|_X`, which is a principal submatrix of `A_Y|_{I_typ ∩ E}`
    let fX : {x // x ∈ X} → {x // x ∈ Ityp ∩ E} := fun x => ⟨x.1, hX_sub_IE x.2⟩
    have hfX : Function.Injective fX := fun x y h =>
      Subtype.ext (congrArg (Subtype.val : {x // x ∈ Ityp ∩ E} → ℤ) h)
    have hmat_eq :
        (adjMatrix I (centeredWeight c P Set.univ I)).submatrix
          (fun x : {x // x ∈ X} => (⟨x.1, hX_sub_I x.2⟩ : {x // x ∈ I}))
          (fun x : {x // x ∈ X} => (⟨x.1, hX_sub_I x.2⟩ : {x // x ∈ I})) =
        (((iharaB I (centeredWeight c P Y I) 0).submatrix inc inc).submatrix
          (fun x : {x // x ∈ Ityp ∩ E} => (⟨x.1, (Finset.mem_inter.mp x.2).1⟩ : {x // x ∈ Ityp}))
          (fun x : {x // x ∈ Ityp ∩ E} => (⟨x.1, (Finset.mem_inter.mp x.2).1⟩ : {x // x ∈ Ityp}))).submatrix
          fX fX := by
      ext x y
      have hxY : x.1 ∈ Y := (Finset.mem_filter.mp x.2).2
      have hyY : y.1 ∈ Y := (Finset.mem_filter.mp y.2).2
      simp only [Matrix.submatrix_apply, adjMatrix, iharaB, zero_smul, sub_zero, adjMatrixK,
        centeredWeight, Set.mem_univ, true_and, hxY, hyY, fX, inc]
    have hsub_bound := abs_eigenvalues₀_submatrix_le
      (isHermitian_submatrix hAtyp (fun x : {x // x ∈ Ityp ∩ E} => (⟨x.1, (Finset.mem_inter.mp x.2).1⟩ : {x // x ∈ Ityp})))
      hfX hE_eigs
    intro j
    have heig_eq :
        (isHermitian_submatrix (adjMatrix_centeredWeight_isHermitian c P Set.univ I)
          (fun x : {x // x ∈ X} => (⟨x.1, hX_sub_I x.2⟩ : {x // x ∈ I}))).eigenvalues₀ =
        (isHermitian_submatrix
          (isHermitian_submatrix hAtyp (fun x : {x // x ∈ Ityp ∩ E} => (⟨x.1, (Finset.mem_inter.mp x.2).1⟩ : {x // x ∈ Ityp})))
          fX).eigenvalues₀ := by
      have h1 := (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
        (isHermitian_submatrix (adjMatrix_centeredWeight_isHermitian c P Set.univ I)
          (fun x : {x // x ∈ X} => (⟨x.1, hX_sub_I x.2⟩ : {x // x ∈ I})))
        (isHermitian_submatrix
          (isHermitian_submatrix hAtyp (fun x : {x // x ∈ Ityp ∩ E} => (⟨x.1, (Finset.mem_inter.mp x.2).1⟩ : {x // x ∈ Ityp})))
          fX)).mpr (congrArg Matrix.charpoly hmat_eq)
      funext k
      have h2 := congrFun h1 ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card {x // x ∈ X}))) k)
      simpa [Matrix.IsHermitian.eigenvalues] using h2
    rw [heig_eq]
    simpa only [R, mul_assoc] using hsub_bound j

/-- Concrete non-vacuity witness for `adjMatrix_centeredWeight_isHermitian`. -/
example :
    (adjMatrix (Finset.Icc (1 : ℤ) 5)
      (centeredWeight (fun _ => 1) (J' := 1) (fun _ => {3}) Set.univ (Finset.Icc 1 5))).IsHermitian :=
  adjMatrix_centeredWeight_isHermitian _ _ _ _

end

end BallotBessel.PilatteDecoupling
