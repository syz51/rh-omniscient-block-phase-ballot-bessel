/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.ShortExpSum.SiftedRamareDecomp

/-!
# Sifted Small-Interval `L²` Bounds (`SiftedRamareSmall`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
sifted `𝒯₀` and `𝒯_j` gap-chain `L²` bounds (`small_first_interval_l2_bound_sifted` and
`small_next_interval_l2_bound_sifted`) for any predicate `G : ℕ → Prop` with zero `D`-truncation.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

private lemma norm_moebius_le_one_srs (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

/-- **Sifted First-Interval Small-Prime Bound (`small_first_interval_l2_bound_sifted`):**
Works for ANY predicate `G : ℕ → Prop` with zero `D`-truncation. -/
theorem small_first_interval_l2_bound_sifted :
    ∃ C_1 : ℝ, 0 < C_1 ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (G : ℕ → Prop) (P Q Δ : ℕ) (X T α : ℝ),
        2 ≤ P → P ≤ Q → 1 ≤ Δ → 16 ≤ X → 16 * (3 * (Q : ℝ)) ≤ X → 0 ≤ T → 0 < α →
        ∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) →
          (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
          (∀ t ∈ 𝒯, ∀ r ∈ Finset.range (bucketCount P Q Δ),
            ‖primeBucketPoly χ P Q Δ r t‖ ≤ (bucketLeft P Δ r) ^ (-α)) →
          ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range (bucketCount P Q Δ),
              primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 ≤
            C_1 * ((bucketCount P Q Δ : ℝ) ^ 2) * (P : ℝ) ^ (-2 * α) *
              ((T + 1) * (3 * (Q : ℝ)) / X + 2) := by
  obtain ⟨C_MV, hC_MV, hmv7⟩ := well_spaced_dirichlet_mean_value
  refine ⟨10 * C_MV, by positivity, fun {q} _ χ G P Q Δ X T α hP hPQ hΔ hX hQX hT hα 𝒯 h𝒯_bd h𝒯_sep hsmall => ?_⟩
  set R := bucketCount P Q Δ
  have hX_pos : 0 < X := by linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcs : ∀ t ∈ 𝒯,
      ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 ≤
        (R : ℝ) * ∑ r ∈ Finset.range R, (P : ℝ) ^ (-2 * α) * ‖siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 := fun t ht => by
    have h1 : ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ≤
        ∑ r ∈ Finset.range R, ‖primeBucketPoly χ P Q Δ r t‖ * ‖siftedCofactorPoly χ G P Q X Δ r t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_mul _ _).le)
    have h3 : (∑ r ∈ Finset.range R, ‖primeBucketPoly χ P Q Δ r t‖ * ‖siftedCofactorPoly χ G P Q X Δ r t‖) ^ 2 ≤
        (R : ℝ) * ∑ r ∈ Finset.range R, (‖primeBucketPoly χ P Q Δ r t‖ * ‖siftedCofactorPoly χ G P Q X Δ r t‖) ^ 2 := by
      simpa [Finset.card_range] using sq_sum_le_card_mul_sum_sq (s := Finset.range R)
        (f := fun r => ‖primeBucketPoly χ P Q Δ r t‖ * ‖siftedCofactorPoly χ G P Q X Δ r t‖)
    refine ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (Nat.cast_nonneg R))
    rw [mul_pow]
    have hL_geP : (P : ℝ) ≤ bucketLeft P Δ r := by
      unfold bucketLeft; exact le_mul_of_one_le_right hP_pos.le (Real.one_le_exp (by positivity))
    have hsm : ‖primeBucketPoly χ P Q Δ r t‖ ≤ (P : ℝ) ^ (-α) := (hsmall t ht r hr).trans (by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hP_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hP_pos α) (Real.rpow_le_rpow hP_pos.le hL_geP hα.le))
    have hsq : ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 ≤ (P : ℝ) ^ (-2 * α) := by
      calc _ ≤ ((P : ℝ) ^ (-α)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsm 2
        _ = (P : ℝ) ^ (-2 * α) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; push_cast; ring
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hbucket : ∀ r ∈ Finset.range R,
      ∑ t ∈ 𝒯, ‖siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 ≤ 10 * C_MV * ((T + 1) * (3 * (Q : ℝ)) / X + 2) := fun r hr => by
    set L := bucketLeft P Δ r
    have hL_pos : 0 < L := by unfold L bucketLeft; positivity
    have hL_le3Q : L ≤ 3 * (Q : ℝ) := bucketLeft_le_three_mul hP hPQ hΔ (Finset.mem_range.mp hr)
    set M : ℝ := X / L
    have hM_ge16 : 16 ≤ M := (le_div_iff₀ hL_pos).mpr (by linarith)
    have hM_pos : 0 < M := by linarith
    set M₁ : ℕ := ⌊M⌋₊ + 1
    set M₂ : ℕ := ⌊2 * M⌋₊
    have hM1_ge1 : 1 ≤ M₁ := by omega
    have hM1_le_M2 : M₁ ≤ M₂ := by
      have h1 : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM_pos.le
      have h2 : 2 * M < (⌊2 * M⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
      exact_mod_cast (show (M₁ : ℝ) ≤ (M₂ : ℝ) by dsimp only [M₁, M₂]; push_cast; linarith)
    let b : ℕ → ℂ := fun m =>
      if G m then (ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ) else 0
    have hpoly : ∀ t : ℝ, siftedCofactorPoly χ G P Q X Δ r t = ∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I) := fun t => by
      unfold siftedCofactorPoly
      rw [show 2 * X / bucketLeft P Δ r = 2 * M by dsimp only [M, L]; ring]
      have hsub : (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun m => G m) ⊆ Finset.Icc M₁ M₂ := fun m hm => by
        have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1; exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun m hm => by simp [b, (Finset.mem_filter.mp hm).2]
      · intro m hm hnot
        have hng : ¬ G m := fun h => hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩, h⟩)
        simp [b, hng]
    simp_rw [hpoly]
    have hmv := hmv7 M₁ M₂ hM1_ge1 hM1_le_M2 b T hT 𝒯 h𝒯_bd h𝒯_sep
    have hl2 : ∑ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ^ 2 ≤ 2 / M := by
      have hpt : ∀ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ^ 2 ≤ 1 / M ^ 2 := fun m hm => by
        have hm_gt : M < (m : ℝ) := by
          have : (⌊M⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          linarith [Nat.lt_floor_add_one M]
        dsimp only [b]; split_ifs
        · rw [norm_div, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have h1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖χ m‖ / ((1 + omegaIcc P Q m : ℕ) : ℝ) ≤ 1 :=
            (div_le_one (by positivity)).mpr (((mul_le_mul (norm_moebius_le_one_srs m) (norm_dirichletChar_le_one χ m)
              (norm_nonneg _) zero_le_one).trans (by norm_num : (1 : ℝ) * 1 ≤ 1)).trans
              (show (1 : ℝ) ≤ ((1 + omegaIcc P Q m : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ 1 + omegaIcc P Q m)))
          calc _ ≤ (1 / M) ^ 2 := pow_le_pow_left₀ (by positivity) (div_le_div₀ zero_le_one h1 hM_pos hm_gt.le) 2
            _ = 1 / M ^ 2 := by ring
        · simp; positivity
      calc ∑ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ^ 2 ≤ ((Finset.Icc M₁ M₂).card : ℝ) * (1 / M ^ 2) :=
            (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (2 * M) * (1 / M ^ 2) := mul_le_mul_of_nonneg_right (by
            rw [Nat.card_Icc]; exact (Nat.cast_le.mpr (by omega : M₂ + 1 - M₁ ≤ M₂)).trans (Nat.floor_le (by positivity))) (by positivity)
        _ = 2 / M := by field_simp [hM_pos.ne']
    have hM1_gt : M < (M₁ : ℝ) := by dsimp only [M₁]; push_cast; linarith [Nat.lt_floor_add_one M]
    have hM2_le : (M₂ : ℝ) ≤ 2 * M := Nat.floor_le (by positivity)
    have hlog_bd : 2 + (Real.log ((M₂ : ℝ) / (M₁ : ℝ))) ^ 2 ≤ 5 := by
      have hge1 : (1 : ℝ) ≤ (M₂ : ℝ) / (M₁ : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hM1_le_M2)
      have hle2 : (M₂ : ℝ) / (M₁ : ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hln : 0 ≤ Real.log ((M₂ : ℝ) / (M₁ : ℝ)) ∧ Real.log ((M₂ : ℝ) / (M₁ : ℝ)) ≤ 1 :=
        ⟨Real.log_nonneg hge1, (Real.log_le_log (by positivity) hle2).trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])⟩
      nlinarith
    have hfac : (T + 1 + (M₂ : ℝ)) * (2 / M) ≤ 2 * ((T + 1) * (3 * (Q : ℝ)) / X + 2) := by
      have h1 : (T + 1 + (M₂ : ℝ)) * (2 / M) ≤ 2 * ((T + 1) / M + 2) := by
        have hM2 : (M₂ : ℝ) / M ≤ 2 := (div_le_iff₀ hM_pos).mpr hM2_le
        linarith [show (T + 1 + (M₂ : ℝ)) * (2 / M) = 2 * ((T + 1) / M + (M₂ : ℝ) / M) by ring]
      have h2 : (T + 1) / M ≤ (T + 1) * (3 * (Q : ℝ)) / X := by
        dsimp only [M]; rw [div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le3Q (by linarith)) hX_pos.le
      linarith
    calc ∑ t ∈ 𝒯, ‖∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
        ≤ C_MV * (T + 1 + (M₂ : ℝ)) * (2 + (Real.log ((M₂ : ℝ) / (M₁ : ℝ))) ^ 2) * ∑ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ^ 2 := hmv
      _ ≤ C_MV * (T + 1 + (M₂ : ℝ)) * 5 * (2 / M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_bd (by positivity)) hl2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 5 * C_MV * ((T + 1 + (M₂ : ℝ)) * (2 / M)) := by ring
      _ ≤ 5 * C_MV * (2 * ((T + 1) * (3 * (Q : ℝ)) / X + 2)) := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = 10 * C_MV * ((T + 1) * (3 * (Q : ℝ)) / X + 2) := by ring
  calc ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2
      ≤ ∑ t ∈ 𝒯, ((R : ℝ) * ∑ r ∈ Finset.range R, (P : ℝ) ^ (-2 * α) * ‖siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2) :=
        Finset.sum_le_sum hcs
    _ = (R : ℝ) * (P : ℝ) ^ (-2 * α) * ∑ r ∈ Finset.range R, ∑ t ∈ 𝒯, ‖siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]; congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (R : ℝ) * (P : ℝ) ^ (-2 * α) * ∑ _r ∈ Finset.range R, (10 * C_MV * ((T + 1) * (3 * (Q : ℝ)) / X + 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbucket) (by positivity)
    _ = 10 * C_MV * ((R : ℝ) ^ 2) * (P : ℝ) ^ (-2 * α) * ((T + 1) * (3 * (Q : ℝ)) / X + 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

set_option maxHeartbeats 600000 in
/-- **Sifted Step-`j` Gap-Chain Bound (`small_next_interval_l2_bound_sifted`):**
Works for ANY predicate `G : ℕ → Prop` with zero `D`-truncation, reusing `prime_power_cofactor_l2_bound`. -/
theorem small_next_interval_l2_bound_sifted :
    ∃ C_step : ℝ, 0 < C_step ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (G : ℕ → Prop)
        (P₁ Q₁ P₂ Q₂ Δ₁ Δ₂ : ℕ) (X T α₁ α₂ : ℝ),
        4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ → 3 * Q₁ ≤ P₂ →
        1 ≤ Δ₁ → 1 ≤ Δ₂ → 16 ≤ X → 16 * (3 * (Q₂ : ℝ)) ≤ X → 0 ≤ T → T ≤ X →
        0 < α₁ → α₁ < α₂ →
        ∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) →
          (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
          (∀ t ∈ 𝒯, ∀ r ∈ Finset.range (bucketCount P₂ Q₂ Δ₂),
            ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ≤ (bucketLeft P₂ Δ₂ r) ^ (-α₂)) →
          (∀ t ∈ 𝒯, ∃ r' ∈ Finset.range (bucketCount P₁ Q₁ Δ₁),
            (bucketLeft P₁ Δ₁ r') ^ (-α₁) < ‖primeBucketPoly χ P₁ Q₁ Δ₁ r' t‖) →
          let Lmax : ℕ := ⌈Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ)⌉₊ + 1
          ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range (bucketCount P₂ Q₂ Δ₂),
              primeBucketPoly χ P₂ Q₂ Δ₂ r t * siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 ≤
            C_step * ((bucketCount P₂ Q₂ Δ₂ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ₁ : ℝ) *
              ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
              (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) *
              (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) := by
  obtain ⟨C_MV, hC_MV, hprod⟩ := prime_power_cofactor_l2_bound
  refine ⟨100 * C_MV, by positivity, fun {q} _ χ G P₁ Q₁ P₂ Q₂ Δ₁ Δ₂ X T α₁ α₂
      hP₁ hPQ₁ hP₂ hPQ₂ hgap hΔ₁ hΔ₂ hX hQX hT hTX hα₁ hα₁₂ 𝒯 h𝒯_bd h𝒯_sep hsmall hlarge => ?_⟩
  intro Lmax
  set R₁ := bucketCount P₁ Q₁ Δ₁
  set R₂ := bucketCount P₂ Q₂ Δ₂
  have hX_pos : 0 < X := by linarith
  have hP₁_pos : (0 : ℝ) < (P₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP₂_pos : (0 : ℝ) < (P₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ₁_pos : (0 : ℝ) < (Q₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogP₁_pos : 0 < Real.log (P₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P₁))
  have hpair : ∀ r ∈ Finset.range R₂, ∀ r' ∈ Finset.range R₁,
      let L := bucketLeft P₂ Δ₂ r
      let L' := bucketLeft P₁ Δ₁ r'
      let ℓ := ⌊Real.log L / Real.log L'⌋₊
      L ^ (-2 * α₂) * L' ^ (2 * α₁ * (ℓ : ℝ)) *
        ∑ t ∈ 𝒯, ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r' t) ^ ℓ * siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 ≤
        100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
          (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) *
          (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) := fun r hr r' hr' => by
    intro L L' ℓ
    have hL_geP₂ : (P₂ : ℝ) ≤ L := by unfold L bucketLeft; exact le_mul_of_one_le_right hP₂_pos.le (Real.one_le_exp (by positivity))
    have hL_le3Q₂ : L ≤ 3 * (Q₂ : ℝ) := bucketLeft_le_three_mul (by omega) hPQ₂ hΔ₂ (Finset.mem_range.mp hr)
    have hL'_geP₁ : (P₁ : ℝ) ≤ L' := by unfold L' bucketLeft; exact le_mul_of_one_le_right hP₁_pos.le (Real.one_le_exp (by positivity))
    have hL'_le3Q₁ : L' ≤ 3 * (Q₁ : ℝ) := bucketLeft_le_three_mul (by omega) hPQ₁ hΔ₁ (Finset.mem_range.mp hr')
    have hL'_le_L : L' ≤ L := hL'_le3Q₁.trans ((by exact_mod_cast hgap : 3 * (Q₁ : ℝ) ≤ (P₂ : ℝ)).trans hL_geP₂)
    have hL_pos : 0 < L := lt_of_lt_of_le hP₂_pos hL_geP₂
    have hL'_pos : 0 < L' := lt_of_lt_of_le hP₁_pos hL'_geP₁
    have hP1_4 : (4 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP₁
    have hlogL'_pos : 0 < Real.log L' := Real.log_pos (by linarith)
    have hlog_ge1 : 1 ≤ Real.log L / Real.log L' := (one_le_div hlogL'_pos).mpr (Real.log_le_log hL'_pos hL'_le_L)
    have hℓ_ge1 : 1 ≤ ℓ := Nat.le_floor hlog_ge1
    have hℓ_le_Lmax : ℓ ≤ Lmax := by
      have hrat_le : Real.log L / Real.log L' ≤ Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ) :=
        div_le_div₀ (Real.log_nonneg (by linarith)) (Real.log_le_log hL_pos hL_le3Q₂)
          hlogP₁_pos (Real.log_le_log hP₁_pos hL'_geP₁)
      have h1 : (ℓ : ℝ) ≤ Real.log L / Real.log L' := Nat.floor_le (by linarith)
      have h2 := Nat.le_ceil (Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ))
      exact_mod_cast (show (ℓ : ℝ) ≤ (Lmax : ℝ) by dsimp only [Lmax]; push_cast; linarith)
    have hL'_pow_le : L' ^ ℓ ≤ L := by
      have h1 : (ℓ : ℝ) * Real.log L' ≤ Real.log L := (le_div_iff₀ hlogL'_pos).mp (Nat.floor_le (by linarith))
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL'_pos]
      exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hL_pos)
    have hL_div_le : L / L' ≤ L' ^ ℓ := by
      have h2 : Real.log L - Real.log L' < (ℓ : ℝ) * Real.log L' := by
        have := (div_lt_iff₀ hlogL'_pos).mp (Nat.lt_floor_add_one (Real.log L / Real.log L')); linarith
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL'_pos, ← Real.exp_log (div_pos hL_pos hL'_pos),
        Real.log_div hL_pos.ne' hL'_pos.ne']
      exact Real.exp_le_exp.mpr (by linarith)
    have hpref : L ^ (-2 * α₂) * L' ^ (2 * α₁ * (ℓ : ℝ)) ≤ (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) := by
      have h1 : L' ^ (2 * α₁ * (ℓ : ℝ)) ≤ L ^ (2 * α₁) := by
        have hpow := Real.rpow_le_rpow (by positivity) hL'_pow_le (show 0 ≤ 2 * α₁ by positivity)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL'_pos.le] at hpow; simpa [mul_comm] using hpow
      calc L ^ (-2 * α₂) * L' ^ (2 * α₁ * (ℓ : ℝ)) ≤ L ^ (-2 * α₂) * L ^ (2 * α₁) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = L ^ (-2 * (α₂ - α₁)) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
        _ ≤ (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) := by
            rw [show (-2 * (α₂ - α₁) : ℝ) = -(2 * (α₂ - α₁)) by ring, Real.rpow_neg hL_pos.le, Real.rpow_neg hP₂_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hP₂_pos _) (Real.rpow_le_rpow hP₂_pos.le hL_geP₂ (by linarith))
    by_cases hemp : (primeBucket P₁ Q₁ Δ₁ r').Nonempty
    · set N₁ : ℕ := ⌈L'⌉₊
      set N₂ : ℕ := ⌊Real.exp (1 / (Δ₁ : ℝ)) * L'⌋₊
      have hN1_ge2 : 2 ≤ N₁ := by
        exact_mod_cast (show (2 : ℝ) ≤ (N₁ : ℝ) by linarith [hP1_4, hL'_geP₁, Nat.le_ceil L'])
      have hN1_le_N2 : N₁ ≤ N₂ := by
        obtain ⟨p, hp⟩ := hemp
        have hI := Finset.mem_Icc.mp (primeBucket_subset_Icc (by omega) hp); exact hI.1.trans hI.2
      set M : ℝ := X / L
      have hM_ge16 : 16 ≤ M := (le_div_iff₀ hL_pos).mpr (by linarith)
      have hM_pos : 0 < M := by linarith
      set M₁ : ℕ := ⌊M⌋₊ + 1
      set M₂ : ℕ := ⌊2 * M⌋₊
      have hM1_ge1 : 1 ≤ M₁ := by omega
      have hM1_le_M2 : M₁ ≤ M₂ := by
        have h1 : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM_pos.le
        have h2 : 2 * M < (⌊2 * M⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
        exact_mod_cast (show (M₁ : ℝ) ≤ (M₂ : ℝ) by dsimp only [M₁, M₂]; push_cast; linarith)
      let a : ℕ → ℂ := fun p => (ArithmeticFunction.moebius p : ℂ) * χ p / (p : ℂ)
      let b : ℕ → ℂ := fun m =>
        if G m then (ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P₂ Q₂ m : ℕ) : ℝ) : ℂ) / (m : ℂ) else 0
      have ha_bd : ∀ p ∈ primeBucket P₁ Q₁ Δ₁ r', ‖a p‖ ≤ 1 / (p : ℝ) := fun p _ => by
        dsimp only [a]; rw [norm_div, norm_mul, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right
          ((mul_le_mul (norm_moebius_le_one_srs p) (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans (by norm_num))
          (Nat.cast_nonneg p)
      have hb_bd : ∀ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ≤ 1 / (m : ℝ) := fun m _ => by
        dsimp only [b]; split_ifs
        · rw [norm_div, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right
            ((div_le_one (by positivity)).mpr (((mul_le_mul (norm_moebius_le_one_srs m) (norm_dirichletChar_le_one χ m)
              (norm_nonneg _) zero_le_one).trans (by norm_num : (1 : ℝ) * 1 ≤ 1)).trans
              (show (1 : ℝ) ≤ ((1 + omegaIcc P₂ Q₂ m : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ 1 + omegaIcc P₂ Q₂ m))))
            (Nat.cast_nonneg m)
        · simp
      have hQ_eq : ∀ t : ℝ, siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t = ∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I) := fun t => by
        unfold siftedCofactorPoly
        rw [show 2 * X / bucketLeft P₂ Δ₂ r = 2 * M by dsimp only [M, L]; ring]
        have hsub : (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun m => G m) ⊆ Finset.Icc M₁ M₂ := fun m hm => by
          have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1; exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
        rw [← Finset.sum_subset hsub]
        · exact Finset.sum_congr rfl fun m hm => by simp [b, (Finset.mem_filter.mp hm).2]
        · intro m hm hnot
          have hng : ¬ G m := fun h => hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩, h⟩)
          simp [b, hng]
      have hP_eq : ∀ t : ℝ, primeBucketPoly χ P₁ Q₁ Δ₁ r' t = ∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', a p * (p : ℂ) ^ (-(t : ℂ) * I) := fun _ => rfl
      have hsum_eq : ∑ t ∈ 𝒯, ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r' t) ^ ℓ * siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 =
          ∑ t ∈ 𝒯, ‖(∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', a p * (p : ℂ) ^ (-(t : ℂ) * I)) ^ ℓ *
            ∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 :=
        Finset.sum_congr rfl fun t _ => by rw [hP_eq t, hQ_eq t]
      rw [hsum_eq]
      have hmv := hprod N₁ N₂ M₁ M₂ ℓ hN1_ge2 hN1_le_N2 hM1_ge1 hM1_le_M2 hℓ_ge1
        (primeBucket P₁ Q₁ Δ₁ r') (fun p hp => (Finset.mem_filter.mp hp).2.1)
        (primeBucket_subset_Icc (by omega)) a b ha_bd hb_bd T hT 𝒯 h𝒯_bd h𝒯_sep
      have hK1_ge : X / (3 * (Q₁ : ℝ)) ≤ ((N₁ ^ ℓ * M₁ : ℕ) : ℝ) := by
        have hN1_ge : L' ≤ (N₁ : ℝ) := Nat.le_ceil L'
        have hM1_ge : M ≤ (M₁ : ℝ) := by dsimp only [M₁]; push_cast; linarith [Nat.lt_floor_add_one M]
        have h1 : (L / L') * M ≤ (N₁ : ℝ) ^ ℓ * (M₁ : ℝ) :=
          mul_le_mul (hL_div_le.trans (pow_le_pow_left₀ hL'_pos.le hN1_ge ℓ)) hM1_ge hM_pos.le (by positivity)
        have h2 : X / (3 * (Q₁ : ℝ)) ≤ (L / L') * M := by
          dsimp only [M]; rw [show (L / L') * (X / L) = X / L' by field_simp [hL_pos.ne', hL'_pos.ne']]
          exact div_le_div_of_nonneg_left hX_pos.le hL'_pos hL'_le3Q₁
        push_cast; linarith
      have hK2_le : ((N₂ ^ ℓ * M₂ : ℕ) : ℝ) ≤ 2 * Real.exp (ℓ : ℝ) * X := by
        have hN2_le : (N₂ : ℝ) ≤ Real.exp 1 * L' := (Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (div_le_one_of_le₀ (by exact_mod_cast hΔ₁) (by positivity))) hL'_pos.le)
        have hM2_le : (M₂ : ℝ) ≤ 2 * M := Nat.floor_le (by positivity)
        have hN2_pow : (N₂ : ℝ) ^ ℓ ≤ Real.exp (ℓ : ℝ) * L := by
          calc (N₂ : ℝ) ^ ℓ ≤ (Real.exp 1 * L') ^ ℓ := pow_le_pow_left₀ (Nat.cast_nonneg N₂) hN2_le ℓ
            _ = (Real.exp 1) ^ ℓ * L' ^ ℓ := mul_pow _ _ _
            _ = Real.exp (ℓ : ℝ) * L' ^ ℓ := by rw [← Real.exp_nat_mul, mul_one]
            _ ≤ Real.exp (ℓ : ℝ) * L := mul_le_mul_of_nonneg_left hL'_pow_le (by positivity)
        push_cast
        calc (N₂ : ℝ) ^ ℓ * (M₂ : ℝ) ≤ (Real.exp (ℓ : ℝ) * L) * (2 * M) :=
              mul_le_mul hN2_pow hM2_le (Nat.cast_nonneg M₂) (by positivity)
          _ = 2 * Real.exp (ℓ : ℝ) * X := by dsimp only [M]; field_simp [hL_pos.ne']
      have hK1_pos : (0 : ℝ) < ((N₁ ^ ℓ * M₁ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hK1_ge
      have hrat_le : ((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ) ≤ 6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ) := by
        calc _ ≤ (2 * Real.exp (ℓ : ℝ) * X) / (X / (3 * (Q₁ : ℝ))) :=
              div_le_div₀ (by positivity) hK2_le (by positivity) hK1_ge
          _ = 6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ) := by field_simp [hX_pos.ne', hQ₁_pos.ne']; ring
      have hT_div : (T + 1 + ((N₂ ^ ℓ * M₂ : ℕ) : ℝ)) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ) ≤ 12 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ) := by
        have hexp_ge1 : 1 ≤ Real.exp (ℓ : ℝ) := Real.one_le_exp (Nat.cast_nonneg ℓ)
        calc _ ≤ (4 * Real.exp (ℓ : ℝ) * X) / (X / (3 * (Q₁ : ℝ))) :=
              div_le_div₀ (by positivity) (by nlinarith) (by positivity) hK1_ge
          _ = 12 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ) := by field_simp [hX_pos.ne', hQ₁_pos.ne']; ring
      have hlog_le : 2 + (Real.log (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ))) ^ 2 ≤
          2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2 := by
        have hge1 : (1 : ℝ) ≤ ((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ) :=
          (one_le_div hK1_pos).mpr (by exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hN1_le_N2 ℓ) hM1_le_M2)
        have h1 : Real.log (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ)) ≤ (Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ)) := by
          calc _ ≤ Real.log (6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) := Real.log_le_log (by positivity) hrat_le
            _ = (ℓ : ℝ) + Real.log (6 * (Q₁ : ℝ)) := by
                rw [show 6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ) = Real.exp (ℓ : ℝ) * (6 * (Q₁ : ℝ)) by ring,
                  Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
            _ ≤ (Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ)) := by gcongr
        nlinarith [pow_le_pow_left₀ (Real.log_nonneg hge1) h1 2]
      have hsum_inv : ∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ) ≤ 3 :=
        sum_inv_primeBucket_le_three (by omega) hΔ₁
      have hpow_fac : (∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ *
            (2 * (ℓ : ℝ) + ∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ ≤
          (6 * (Lmax : ℝ) + 9) ^ Lmax := by
        have h1 : (∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ *
              (2 * (ℓ : ℝ) + ∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ ≤ (3 * (2 * (ℓ : ℝ) + 3)) ^ ℓ := by
          rw [mul_pow]
          exact mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_inv ℓ)
            (pow_le_pow_left₀ (by positivity) (by linarith) ℓ) (by positivity) (by positivity)
        have h2 : (3 * (2 * (ℓ : ℝ) + 3)) ^ ℓ ≤ (6 * (Lmax : ℝ) + 9) ^ ℓ :=
          pow_le_pow_left₀ (by positivity) (by have hle : (ℓ : ℝ) ≤ (Lmax : ℝ) := Nat.cast_le.mpr hℓ_le_Lmax; linarith only [hle]) ℓ
        exact (h1.trans h2).trans (pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) Lmax]) hℓ_le_Lmax)
      have hmv_clean : ∑ t ∈ 𝒯, ‖(∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', a p * (p : ℂ) ^ (-(t : ℂ) * I)) ^ ℓ *
            (∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 ≤
          100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
            (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) := by
        set K₁ : ℝ := ((N₁ ^ ℓ * M₁ : ℕ) : ℝ)
        set K₂ : ℝ := ((N₂ ^ ℓ * M₂ : ℕ) : ℝ)
        have hrew : C_MV * (T + 1 + K₂) * (2 + (Real.log (K₂ / K₁)) ^ 2) * (K₂ / K₁ ^ 2) =
            C_MV * ((T + 1 + K₂) / K₁) * (K₂ / K₁) * (2 + (Real.log (K₂ / K₁)) ^ 2) := by
          field_simp [hK1_pos.ne']
        have hexp2 : Real.exp (ℓ : ℝ) * Real.exp (ℓ : ℝ) ≤ Real.exp (2 * (Lmax : ℝ)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by have hle : (ℓ : ℝ) ≤ (Lmax : ℝ) := Nat.cast_le.mpr hℓ_le_Lmax; linarith only [hle])
        refine hmv.trans ?_
        rw [mul_assoc (C_MV * (T + 1 + K₂) * (2 + (Real.log (K₂ / K₁)) ^ 2) * (K₂ / K₁ ^ 2)), hrew]
        have hf1 : C_MV * ((T + 1 + K₂) / K₁) * (K₂ / K₁) * (2 + (Real.log (K₂ / K₁)) ^ 2) ≤
            C_MV * (12 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) * (6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) *
              (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) := by
          have ha : C_MV * ((T + 1 + K₂) / K₁) ≤ C_MV * (12 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left hT_div hC_MV.le
          have hb : C_MV * ((T + 1 + K₂) / K₁) * (K₂ / K₁) ≤
              C_MV * (12 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) * (6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) :=
            mul_le_mul ha hrat_le (by positivity) (by positivity)
          exact mul_le_mul hb hlog_le (by positivity) (by positivity)
        have hf2 : C_MV * ((T + 1 + K₂) / K₁) * (K₂ / K₁) * (2 + (Real.log (K₂ / K₁)) ^ 2) *
              ((∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ *
                (2 * (ℓ : ℝ) + ∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ) ≤
            (C_MV * (12 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) * (6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) *
              (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2)) * (6 * (Lmax : ℝ) + 9) ^ Lmax :=
          mul_le_mul hf1 hpow_fac (by positivity) (by positivity)
        have hf3 : (C_MV * (12 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) * (6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) *
              (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2)) * (6 * (Lmax : ℝ) + 9) ^ Lmax =
            72 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
              ((Real.exp (ℓ : ℝ) * Real.exp (ℓ : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) := by ring
        have hf4 : 72 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
              ((Real.exp (ℓ : ℝ) * Real.exp (ℓ : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) ≤
            100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
              (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) := by
          have ha : 72 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) ≤
              100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) := by
            have hnn : 0 ≤ C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) := by positivity
            linarith [show 72 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) =
              72 * (C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2)) by ring,
              show 100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) =
              100 * (C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2)) by ring]
          exact mul_le_mul ha (mul_le_mul_of_nonneg_right hexp2 (by positivity)) (by positivity) (by positivity)
        exact hf2.trans (hf3.le.trans hf4)
      calc _ ≤ (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) *
              (100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
                (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax)) :=
            mul_le_mul hpref hmv_clean (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = _ := by ring
    · have hemp' : primeBucket P₁ Q₁ Δ₁ r' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      have hzero : ∀ t : ℝ, primeBucketPoly χ P₁ Q₁ Δ₁ r' t = 0 := fun t => by unfold primeBucketPoly; rw [hemp']; simp
      simp_rw [hzero, zero_pow (by omega : ℓ ≠ 0), zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
      have hsq_nn : 0 ≤ 2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2 := by linarith [sq_nonneg ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ)))]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hsq_nn) (by positivity)) (Real.rpow_nonneg hP₂_pos.le _)
  have hpt : ∀ t ∈ 𝒯,
      ‖∑ r ∈ Finset.range R₂, primeBucketPoly χ P₂ Q₂ Δ₂ r t * siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 ≤
        (R₂ : ℝ) * ∑ r ∈ Finset.range R₂, ∑ r' ∈ Finset.range R₁,
          (bucketLeft P₂ Δ₂ r) ^ (-2 * α₂) *
            (bucketLeft P₁ Δ₁ r') ^ (2 * α₁ * (⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ : ℝ)) *
            ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r' t) ^ ⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ *
              siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 := fun t ht => by
    obtain ⟨r₀, hr₀, hbig⟩ := hlarge t ht
    have h1 : ‖∑ r ∈ Finset.range R₂, primeBucketPoly χ P₂ Q₂ Δ₂ r t * siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 ≤
        (R₂ : ℝ) * ∑ r ∈ Finset.range R₂, ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ^ 2 * ‖siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 := by
      have h0 : ‖∑ r ∈ Finset.range R₂, primeBucketPoly χ P₂ Q₂ Δ₂ r t * siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ≤
          ∑ r ∈ Finset.range R₂, ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ * ‖siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_mul _ _).le)
      have hb := sq_sum_le_card_mul_sum_sq (s := Finset.range R₂)
        (f := fun r => ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ * ‖siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖)
      rw [Finset.card_range] at hb
      refine ((pow_le_pow_left₀ (norm_nonneg _) h0 2).trans hb).trans_eq ?_
      congr 1; exact Finset.sum_congr rfl fun r _ => mul_pow _ _ 2
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (Nat.cast_nonneg R₂))
    set L := bucketLeft P₂ Δ₂ r
    set L' := bucketLeft P₁ Δ₁ r₀
    set ℓ := ⌊Real.log L / Real.log L'⌋₊
    have hL_pos : 0 < L := by unfold L bucketLeft; positivity
    have hL'_pos : 0 < L' := by unfold L' bucketLeft; positivity
    have hsm2 : ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ^ 2 ≤ L ^ (-2 * α₂) := by
      calc _ ≤ (L ^ (-α₂)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hsmall t ht r hr) 2
        _ = L ^ (-2 * α₂) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
    have hbig2 : 1 ≤ L' ^ (2 * α₁ * (ℓ : ℝ)) * ‖primeBucketPoly χ P₁ Q₁ Δ₁ r₀ t‖ ^ (2 * ℓ) := by
      have h1' : 1 ≤ L' ^ α₁ * ‖primeBucketPoly χ P₁ Q₁ Δ₁ r₀ t‖ := by
        calc (1 : ℝ) = L' ^ α₁ * L' ^ (-α₁) := by rw [← Real.rpow_add hL'_pos, add_neg_cancel, Real.rpow_zero]
          _ ≤ L' ^ α₁ * ‖primeBucketPoly χ P₁ Q₁ Δ₁ r₀ t‖ := mul_le_mul_of_nonneg_left hbig.le (Real.rpow_pos_of_pos hL'_pos α₁).le
      have h2' := pow_le_pow_left₀ zero_le_one h1' (2 * ℓ)
      rw [one_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL'_pos.le] at h2'
      simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h2'
    have hsingle : ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ^ 2 * ‖siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 ≤
        L ^ (-2 * α₂) * L' ^ (2 * α₁ * (ℓ : ℝ)) * ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r₀ t) ^ ℓ * siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 := by
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul]
      have hmul := mul_le_mul hsm2 hbig2 zero_le_one (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖)
      calc _ = (‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ^ 2 * 1) * ‖siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 := by ring
        _ ≤ (L ^ (-2 * α₂) * (L' ^ (2 * α₁ * (ℓ : ℝ)) * ‖primeBucketPoly χ P₁ Q₁ Δ₁ r₀ t‖ ^ (2 * ℓ))) *
              ‖siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 := hmul2
        _ = L ^ (-2 * α₂) * L' ^ (2 * α₁ * (ℓ : ℝ)) *
              (‖primeBucketPoly χ P₁ Q₁ Δ₁ r₀ t‖ ^ (ℓ * 2) * ‖siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2) := by
              rw [show ℓ * 2 = 2 * ℓ by ring]; ring
    refine hsingle.trans (Finset.single_le_sum
      (f := fun r' => (bucketLeft P₂ Δ₂ r) ^ (-2 * α₂) *
        (bucketLeft P₁ Δ₁ r') ^ (2 * α₁ * (⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ : ℝ)) *
        ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r' t) ^ ⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ *
          siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2)
      (fun r' _ =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg (by unfold bucketLeft; positivity) _))
          (sq_nonneg _)) hr₀)
  calc ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range R₂, primeBucketPoly χ P₂ Q₂ Δ₂ r t * siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2
      ≤ ∑ t ∈ 𝒯, ((R₂ : ℝ) * ∑ r ∈ Finset.range R₂, ∑ r' ∈ Finset.range R₁,
          (bucketLeft P₂ Δ₂ r) ^ (-2 * α₂) *
            (bucketLeft P₁ Δ₁ r') ^ (2 * α₁ * (⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ : ℝ)) *
            ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r' t) ^ ⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ *
              siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2) := Finset.sum_le_sum hpt
    _ = (R₂ : ℝ) * ∑ r ∈ Finset.range R₂, ∑ r' ∈ Finset.range R₁,
          (bucketLeft P₂ Δ₂ r) ^ (-2 * α₂) *
            (bucketLeft P₁ Δ₁ r') ^ (2 * α₁ * (⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ : ℝ)) *
            ∑ t ∈ 𝒯, ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r' t) ^ ⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ *
              siftedCofactorPoly χ G P₂ Q₂ X Δ₂ r t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (R₂ : ℝ) * ∑ _r ∈ Finset.range R₂, ∑ _r' ∈ Finset.range R₁,
          (100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
            (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) * (P₂ : ℝ) ^ (-2 * (α₂ - α₁))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => hpair r hr r' hr') (Nat.cast_nonneg R₂)
    _ = 100 * C_MV * ((R₂ : ℝ) ^ 2) * (R₁ : ℝ) * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
          (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) * (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Concrete non-vacuity witness for `SiftedRamareSmall` (`small_first_interval_l2_bound_sifted`). -/
example :
    ∃ C_1 : ℝ, 0 < C_1 ∧
      ∑ t ∈ (∅ : Finset ℝ), ‖∑ r ∈ Finset.range (bucketCount 2 2 1),
          primeBucketPoly (1 : DirichletCharacter ℂ 1) 2 2 1 r t *
          siftedCofactorPoly (1 : DirichletCharacter ℂ 1) (fun _ => True) 2 2 100 1 r t‖ ^ 2 ≤
        C_1 * ((bucketCount 2 2 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-2 * (1 : ℝ)) *
          (((0 : ℝ) + 1) * (3 * (2 : ℝ)) / 100 + 2) := by
  obtain ⟨C_1, hC₁, hmain⟩ := small_first_interval_l2_bound_sifted
  exact ⟨C_1, hC₁, hmain (1 : DirichletCharacter ℂ 1) (fun _ => True) 2 2 1 100 0 1
    le_rfl le_rfl le_rfl (by norm_num) (by norm_num) le_rfl zero_lt_one ∅ (by simp) (by simp) (by simp)⟩

end BallotBessel.ShortExpSum
