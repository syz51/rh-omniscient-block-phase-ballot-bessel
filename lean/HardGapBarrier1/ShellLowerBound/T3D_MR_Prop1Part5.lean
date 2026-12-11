/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part4
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValues
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart4

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Part 5: Discretization & Step-`j` Bounds)

Modular building blocks assembling MR16 Proposition 1 (`T3D_MR_Prop1`):
1. `integral_sq_le_two_well_spaced`: reduces `∫_{-T}^T ‖F t‖² dt` to a sum over two `1`-separated
   sets `𝒯₁, 𝒯₂ ⊆ [-(T + 2), T + 2]`.
2. `sum_primes_inv_Icc_le`: `4 ≤ P ≤ Q → ∑_{p ∈ [P, Q]} 1/p ≤ log(log Q / log P) + 45`.
3. `muChiSubPoly_l2_of_card_le`: MV mean-square bound for any subset `A ⊆ Ioc ⌊X⌋₊ ⌊2 * X⌋₊`.
4. `small_first_interval_l2_bound`: `𝒯₁`-regime bound when all buckets on `[P₁, Q₁]` are small.
5. `small_next_interval_l2_bound`: `𝒯_j`-regime bound when `[P_j, Q_j]` is small and `[P_{j-1}, Q_{j-1}]`
   has a large bucket, via `prime_power_cofactor_l2_bound`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- **Unit-Interval Discretization (`integral_sq_le_two_well_spaced`):**
For any continuous `F : ℝ → ℂ` and `T ≥ 1`, there exist two `1`-separated finite sets
`𝒯₁, 𝒯₂ ⊆ [-(T + 2), T + 2]` such that
`∫ t in Set.Icc (-T) T, ‖F t‖ ^ 2 ≤ (∑ t ∈ 𝒯₁, ‖F t‖ ^ 2) + (∑ t ∈ 𝒯₂, ‖F t‖ ^ 2)`. -/
theorem integral_sq_le_two_well_spaced (F : ℝ → ℂ) (hF : Continuous F) {T : ℝ} (hT : 1 ≤ T) :
    ∃ 𝒯₁ 𝒯₂ : Finset ℝ,
      (∀ t ∈ 𝒯₁, |t| ≤ T + 2) ∧ (∀ t₁ ∈ 𝒯₁, ∀ t₂ ∈ 𝒯₁, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) ∧
      (∀ t ∈ 𝒯₂, |t| ≤ T + 2) ∧ (∀ t₁ ∈ 𝒯₂, ∀ t₂ ∈ 𝒯₂, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) ∧
      ∫ t in Set.Icc (-T) T, ‖F t‖ ^ 2 ≤ (∑ t ∈ 𝒯₁, ‖F t‖ ^ 2) + (∑ t ∈ 𝒯₂, ‖F t‖ ^ 2) := by
  let K : ℕ := ⌈T⌉₊
  have hK_ge : T ≤ (K : ℝ) := Nat.le_ceil T
  have hK_le : (K : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  let I_k : ℤ → Set ℝ := fun k => Set.Icc (k : ℝ) ((k : ℝ) + 1)
  have hex_max : ∀ k : ℤ, ∃ t ∈ I_k k, ∀ x ∈ I_k k, ‖F x‖ ^ 2 ≤ ‖F t‖ ^ 2 := fun k =>
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith)) (hF.norm.pow 2).continuousOn
  let tMax : ℤ → ℝ := fun k => Classical.choose (hex_max k)
  have htMax_mem : ∀ k : ℤ, (k : ℝ) ≤ tMax k ∧ tMax k ≤ (k : ℝ) + 1 := fun k => (Classical.choose_spec (hex_max k)).1
  have htMax_ge : ∀ k : ℤ, ∀ x ∈ I_k k, ‖F x‖ ^ 2 ≤ ‖F (tMax k)‖ ^ 2 := fun k => (Classical.choose_spec (hex_max k)).2
  let J : Finset ℤ := Finset.Ico (-(K : ℤ)) (K : ℤ)
  let J₁ : Finset ℤ := J.filter (fun k => k % 2 = 0)
  let J₂ : Finset ℤ := J.filter (fun k => k % 2 ≠ 0)
  have hsep_of_parity : ∀ (A : Finset ℤ), A ⊆ J →
      (∀ k₁ ∈ A, ∀ k₂ ∈ A, k₁ ≠ k₂ → 2 ≤ |k₁ - k₂|) →
      (∀ t ∈ A.image tMax, |t| ≤ T + 2) ∧
      (∀ t₁ ∈ A.image tMax, ∀ t₂ ∈ A.image tMax, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) ∧
      ∑ k ∈ A, ‖F (tMax k)‖ ^ 2 = ∑ t ∈ A.image tMax, ‖F t‖ ^ 2 := fun A hAJ hA => by
    have hinj : Set.InjOn tMax (A : Set ℤ) := by
      intro k₁ h1 k₂ h2 heq
      by_contra hne
      have h2 := hA k₁ (Finset.mem_coe.mp h1) k₂ (Finset.mem_coe.mp h2) hne
      have hm1 := htMax_mem k₁; have hm2 := htMax_mem k₂
      have h2r : (2 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by exact_mod_cast h2
      rcases le_or_gt k₁ k₂ with hle | hgt
      · have : (k₂ : ℝ) - (k₁ : ℝ) ≥ 2 := by
          rw [abs_sub_comm, abs_of_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hle)] at h2r; exact h2r
        linarith
      · have : (k₁ : ℝ) - (k₂ : ℝ) ≥ 2 := by
          rw [abs_of_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hgt.le)] at h2r; exact h2r
        linarith
    refine ⟨?_, ?_, (Finset.sum_image (f := fun t => ‖F t‖ ^ 2) hinj).symm⟩
    · intro t ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
      have hJ := Finset.mem_Ico.mp (hAJ hk)
      have hm := htMax_mem k
      have hk_lo : -(K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hJ.1
      have hk_hi : (k : ℝ) ≤ (K : ℝ) - 1 := by
        have : k ≤ (K : ℤ) - 1 := by omega
        exact_mod_cast this
      rw [abs_le]; constructor <;> linarith
    · intro t₁ ht₁ t₂ ht₂ hne
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp ht₂
      have hkne : k₁ ≠ k₂ := fun h => hne (h ▸ rfl)
      have h2r : (2 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by exact_mod_cast hA k₁ hk₁ k₂ hk₂ hkne
      have hm1 := htMax_mem k₁; have hm2 := htMax_mem k₂
      rcases le_or_gt k₁ k₂ with hle | hgt
      · have : (k₂ : ℝ) - (k₁ : ℝ) ≥ 2 := by
          rw [abs_sub_comm, abs_of_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hle)] at h2r; exact h2r
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : (k₁ : ℝ) - (k₂ : ℝ) ≥ 2 := by
          rw [abs_of_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hgt.le)] at h2r; exact h2r
        rw [abs_of_nonneg (by linarith)]; linarith
  have hJ1 := hsep_of_parity J₁ (Finset.filter_subset _ _) fun k₁ h1 k₂ h2 hne => by
    have m1 := (Finset.mem_filter.mp h1).2; have m2 := (Finset.mem_filter.mp h2).2
    rcases le_or_gt k₁ k₂ with hle | hgt
    · rw [abs_sub_comm, abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have hJ2 := hsep_of_parity J₂ (Finset.filter_subset _ _) fun k₁ h1 k₂ h2 hne => by
    have m1 := (Finset.mem_filter.mp h1).2; have m2 := (Finset.mem_filter.mp h2).2
    rcases le_or_gt k₁ k₂ with hle | hgt
    · rw [abs_sub_comm, abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  refine ⟨J₁.image tMax, J₂.image tMax, hJ1.1, hJ1.2.1, hJ2.1, hJ2.2.1, ?_⟩
  have hint_union : ∫ t in Set.Icc (-T) T, ‖F t‖ ^ 2 ≤ ∑ k ∈ J, ∫ t in I_k k, ‖F t‖ ^ 2 := by
    have hK_le' : -(K : ℝ) ≤ (K : ℝ) := by linarith
    have hsub : Set.Icc (-T) T ⊆ Set.Icc (-(K : ℝ)) (K : ℝ) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : ∫ t in Set.Icc (-T) T, ‖F t‖ ^ 2 ≤ ∫ t in Set.Icc (-(K : ℝ)) (K : ℝ), ‖F t‖ ^ 2 :=
      setIntegral_mono_set ((hF.norm.pow 2).continuousOn.integrableOn_Icc)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
    let a : ℕ → ℝ := fun i => -(K : ℝ) + (i : ℝ)
    have h2 : ∫ t in Set.Icc (-(K : ℝ)) (K : ℝ), ‖F t‖ ^ 2 =
        ∑ i ∈ Finset.range (2 * K), ∫ t in a i..a (i + 1), ‖F t‖ ^ 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hK_le']
      have ha0 : a 0 = -(K : ℝ) := by simp [a]
      have haN : a (2 * K) = (K : ℝ) := by dsimp only [a]; push_cast; ring
      rw [← ha0, ← haN]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun i _ =>
        (hF.norm.pow 2).intervalIntegrable (a i) (a (i + 1))).symm
    have h3 : ∑ i ∈ Finset.range (2 * K), ∫ t in a i..a (i + 1), ‖F t‖ ^ 2 =
        ∑ k ∈ J, ∫ t in I_k k, ‖F t‖ ^ 2 := by
      refine Finset.sum_nbij (fun i => (i : ℤ) - (K : ℤ)) ?_ ?_ ?_ ?_
      · intro i hi; have := Finset.mem_range.mp hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i₁ _ i₂ _ h; dsimp only at h; omega
      · intro k hk
        have hI := Finset.mem_Ico.mp hk
        exact ⟨(k + (K : ℤ)).toNat, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro i _
        have ha1 : a i = (((i : ℤ) - (K : ℤ) : ℤ) : ℝ) := by dsimp only [a]; push_cast; ring
        have ha2 : a (i + 1) = (((i : ℤ) - (K : ℤ) : ℤ) : ℝ) + 1 := by dsimp only [a]; push_cast; ring
        rw [ha1, ha2, intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    linarith
  have hpiece : ∀ k ∈ J, ∫ t in I_k k, ‖F t‖ ^ 2 ≤ ‖F (tMax k)‖ ^ 2 := fun k _ => by
    calc ∫ t in I_k k, ‖F t‖ ^ 2
        ≤ ∫ _t in I_k k, ‖F (tMax k)‖ ^ 2 :=
          setIntegral_mono_on ((hF.norm.pow 2).continuousOn.integrableOn_Icc)
            (integrableOn_const (by simp [I_k])) measurableSet_Icc (htMax_ge k)
      _ = volume.real (I_k k) * ‖F (tMax k)‖ ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ = ‖F (tMax k)‖ ^ 2 := by
          dsimp only [I_k]; rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  calc ∫ t in Set.Icc (-T) T, ‖F t‖ ^ 2
      ≤ ∑ k ∈ J, ∫ t in I_k k, ‖F t‖ ^ 2 := hint_union
    _ ≤ ∑ k ∈ J, ‖F (tMax k)‖ ^ 2 := Finset.sum_le_sum hpiece
    _ = (∑ k ∈ J₁, ‖F (tMax k)‖ ^ 2) + ∑ k ∈ J₂, ‖F (tMax k)‖ ^ 2 :=
        (Finset.sum_filter_add_sum_filter_not J (fun k => k % 2 = 0) (fun k => ‖F (tMax k)‖ ^ 2)).symm
    _ = (∑ t ∈ J₁.image tMax, ‖F t‖ ^ 2) + ∑ t ∈ J₂.image tMax, ‖F t‖ ^ 2 := by rw [hJ1.2.2, hJ2.2.2]

/-- **Mertens Reciprocal-Prime Upper Bound on `[P, Q]` (`sum_primes_inv_Icc_le`):**
For `4 ≤ P ≤ Q`, `∑_{p ∈ [P, Q]} 1 / p ≤ log(log Q / log P) + 45`. -/
theorem sum_primes_inv_Icc_le {P Q : ℕ} (hP : 4 ≤ P) (hPQ : P ≤ Q) :
    ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45 := by
  have hP_r : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hQ_r : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (le_trans hP hPQ)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  have hmQ := mertens_second_approx hQ_r
  have hmP := mertens_second_approx hP_r
  rw [Nat.floor_natCast] at hmQ hmP
  have hsplit : ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      1 / (P : ℝ) + ((∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        ∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
    have hdisj : Disjoint ((Finset.Icc 1 P).filter Nat.Prime) ((Finset.Ioc P Q).filter Nat.Prime) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
    have hun : (Finset.Icc 1 Q).filter Nat.Prime =
        (Finset.Icc 1 P).filter Nat.Prime ∪ (Finset.Ioc P Q).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hpr⟩
        by_cases hpP : p ≤ P
        · exact Or.inl ⟨⟨h1, hpP⟩, hpr⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
      · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩)
        · exact ⟨⟨h1, by omega⟩, hpr⟩
        · exact ⟨⟨by omega, h2⟩, hpr⟩
    rw [hun, Finset.sum_union hdisj, add_sub_cancel_left]
    have hsub : (Finset.Icc P Q).filter Nat.Prime ⊆ insert P ((Finset.Ioc P Q).filter Nat.Prime) := fun p hp => by
      have ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
      have hI' := Finset.mem_Icc.mp hI
      by_cases heq : p = P
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hI'.2⟩, hpr⟩))
    calc ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ insert P ((Finset.Ioc P Q).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 / (P : ℝ) + ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_insert (by simp)
  have hinvP : (1 : ℝ) / (P : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hQ_ub := (abs_le.mp hmQ).2
  have hP_lb := (abs_le.mp hmP).1
  rw [Real.log_div hlogQ_pos.ne' hlogP_pos.ne']
  linarith

/-- **Subset Mean-Square Bound (`muChiSubPoly_l2_of_card_le`):**
For any `A ⊆ Ioc ⌊X⌋₊ ⌊2 * X⌋₊` (`16 ≤ X`), `T ≥ 0`, and `1`-separated `𝒯 ⊆ [-T, T]`,
`∑ t ∈ 𝒯, ‖muChiSubPoly χ A t‖² ≤ 10 * C_MV * ((T + 1) / X + 2) * (A.card / X)`. -/
theorem muChiSubPoly_l2_of_card_le :
    ∃ C_sub : ℝ, 0 < C_sub ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {X T : ℝ} (_hX : 16 ≤ X) (_hT : 0 ≤ T)
        (A : Finset ℕ) (_hA : A ⊆ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊)
        (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) →
        (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        ∑ t ∈ 𝒯, ‖muChiSubPoly χ A t‖ ^ 2 ≤
          C_sub * ((T + 1) / X + 2) * ((A.card : ℝ) / X) := by
  obtain ⟨C_MV, hC_MV, hmv7⟩ := well_spaced_dirichlet_mean_value
  refine ⟨10 * C_MV, by positivity, fun {q} _ χ {X T} hX hT A hA 𝒯 h𝒯_bd h𝒯_sep => ?_⟩
  have hX_pos : 0 < X := by linarith
  set N₁ : ℕ := ⌊X⌋₊ + 1
  set N₂ : ℕ := ⌊2 * X⌋₊
  have hN1_ge1 : 1 ≤ N₁ := by omega
  have hN1_le_N2 : N₁ ≤ N₂ := by
    have h1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_pos.le
    have h2 : 2 * X < (⌊2 * X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * X)
    have : (N₁ : ℝ) ≤ (N₂ : ℝ) := by dsimp only [N₁, N₂]; push_cast; linarith
    exact_mod_cast this
  let a : ℕ → ℂ := fun n => if n ∈ A then (ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ) else 0
  have hpoly_eq : ∀ t : ℝ, muChiSubPoly χ A t = ∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I) := fun t => by
    unfold muChiSubPoly
    have hA_Icc : A ⊆ Finset.Icc N₁ N₂ := fun n hn => by
      have hI := Finset.mem_Ioc.mp (hA hn); exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
    calc muChiSubPoly χ A t
        = ∑ n ∈ A, a n * (n : ℂ) ^ (-(t : ℂ) * I) :=
          Finset.sum_congr rfl fun n hn => by simp [a, hn]
      _ = ∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I) :=
          Finset.sum_subset hA_Icc fun n _ hnot => by simp [a, hnot]
  simp_rw [hpoly_eq]
  have hmv := hmv7 N₁ N₂ hN1_ge1 hN1_le_N2 a T hT 𝒯 h𝒯_bd h𝒯_sep
  have hl2 : ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 ≤ (A.card : ℝ) / X ^ 2 := by
    have hpt : ∀ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 ≤ if n ∈ A then (1 : ℝ) / X ^ 2 else 0 := fun n hn => by
      dsimp only [a]; split_ifs with hnA
      · have hn_gt : X < (n : ℝ) := by
          have : (⌊X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          linarith [Nat.lt_floor_add_one X]
        rw [norm_div, norm_mul, Complex.norm_natCast, div_pow]
        have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
          by_cases h : Squarefree n
          · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
        have hnum : (‖(ArithmeticFunction.moebius n : ℂ)‖ * ‖χ n‖) ^ 2 ≤ 1 := by
          have h1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ * ‖χ n‖ ≤ 1 :=
            (mul_le_mul hμ (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
          exact (pow_le_pow_left₀ (by positivity) h1 2).trans (by norm_num)
        exact div_le_div₀ zero_le_one hnum (sq_pos_of_pos hX_pos) (pow_le_pow_left₀ hX_pos.le hn_gt.le 2)
      · simp
    calc ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc N₁ N₂, (if n ∈ A then (1 : ℝ) / X ^ 2 else 0) := Finset.sum_le_sum hpt
      _ = ((Finset.Icc N₁ N₂ |>.filter (· ∈ A)).card : ℝ) * (1 / X ^ 2) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * (1 / X ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => (Finset.mem_filter.mp hn).2)) (by positivity)
      _ = (A.card : ℝ) / X ^ 2 := by ring
  have hN1_gt : X < (N₁ : ℝ) := by dsimp only [N₁]; push_cast; linarith [Nat.lt_floor_add_one X]
  have hN2_le : (N₂ : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
  have hlog_bd : 2 + (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2 ≤ 10 := by
    have hge1 : (1 : ℝ) ≤ (N₂ : ℝ) / (N₁ : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hN1_le_N2)
    have hle2 : (N₂ : ℝ) / (N₁ : ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hln : 0 ≤ Real.log ((N₂ : ℝ) / (N₁ : ℝ)) ∧ Real.log ((N₂ : ℝ) / (N₁ : ℝ)) ≤ 1 :=
      ⟨Real.log_nonneg hge1, (Real.log_le_log (by positivity) hle2).trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])⟩
    nlinarith
  have hfac : (T + 1 + (N₂ : ℝ)) * ((A.card : ℝ) / X ^ 2) ≤ ((T + 1) / X + 2) * ((A.card : ℝ) / X) := by
    have h1 : T + 1 + (N₂ : ℝ) ≤ T + 1 + 2 * X := by linarith
    calc (T + 1 + (N₂ : ℝ)) * ((A.card : ℝ) / X ^ 2)
        ≤ (T + 1 + 2 * X) * ((A.card : ℝ) / X ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((T + 1) / X + 2) * ((A.card : ℝ) / X) := by field_simp [hX_pos.ne']
  calc ∑ t ∈ 𝒯, ‖∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
      ≤ C_MV * (T + 1 + (N₂ : ℝ)) * (2 + (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) *
          ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := hmv
    _ ≤ C_MV * (T + 1 + (N₂ : ℝ)) * 10 * ((A.card : ℝ) / X ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hlog_bd (by positivity)) hl2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 10 * C_MV * ((T + 1 + (N₂ : ℝ)) * ((A.card : ℝ) / X ^ 2)) := by ring
    _ ≤ 10 * C_MV * (((T + 1) / X + 2) * ((A.card : ℝ) / X)) := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = 10 * C_MV * ((T + 1) / X + 2) * ((A.card : ℝ) / X) := by ring

/-- **First-Interval Small-Prime Bound (`small_first_interval_l2_bound`):**
On any `1`-separated `𝒯 ⊆ [-T, T]` where `∀ r < R, ‖primeBucketPoly χ P Q Δ r t‖ ≤ (bucketLeft P Δ r)^(-α)`:
`∑ t ∈ 𝒯, ‖∑ r < R, primeBucketPoly * cofactorBucketPoly‖² ≤ C_1 * R^2 * P^(-2α) * ((T + 1) * (3 * Q) / X + 2)`. -/
theorem small_first_interval_l2_bound :
    ∃ C_1 : ℝ, 0 < C_1 ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (P Q D Δ : ℕ) (X T α : ℝ),
        2 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X → 16 * (3 * (Q : ℝ)) ≤ X → 0 ≤ T → 0 < α →
        ∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) →
          (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
          (∀ t ∈ 𝒯, ∀ r ∈ Finset.range (bucketCount P Q Δ),
            ‖primeBucketPoly χ P Q Δ r t‖ ≤ (bucketLeft P Δ r) ^ (-α)) →
          ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range (bucketCount P Q Δ),
              primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 ≤
            C_1 * ((bucketCount P Q Δ : ℝ) ^ 2) * (P : ℝ) ^ (-2 * α) *
              ((T + 1) * (3 * (Q : ℝ)) / X + 2) := by
  obtain ⟨C_MV, hC_MV, hmv7⟩ := well_spaced_dirichlet_mean_value
  refine ⟨10 * C_MV, by positivity, fun {q} _ χ P Q D Δ X T α hP hPQ _hD hΔ hX hQX hT hα 𝒯 h𝒯_bd h𝒯_sep hsmall => ?_⟩
  set R := bucketCount P Q Δ
  have hX_pos : 0 < X := by linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Cauchy–Schwarz over `r ∈ range R`
  have hcs : ∀ t ∈ 𝒯,
      ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 ≤
        (R : ℝ) * ∑ r ∈ Finset.range R, (P : ℝ) ^ (-2 * α) * ‖cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 := fun t ht => by
    have h1 : ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ≤
        ∑ r ∈ Finset.range R, ‖primeBucketPoly χ P Q Δ r t‖ * ‖cofactorBucketPoly χ P Q D X Δ r t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_mul _ _).le)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (∑ r ∈ Finset.range R, ‖primeBucketPoly χ P Q Δ r t‖ * ‖cofactorBucketPoly χ P Q D X Δ r t‖) ^ 2 ≤
        (R : ℝ) * ∑ r ∈ Finset.range R, (‖primeBucketPoly χ P Q Δ r t‖ * ‖cofactorBucketPoly χ P Q D X Δ r t‖) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.range R)
        (f := fun r => ‖primeBucketPoly χ P Q Δ r t‖ * ‖cofactorBucketPoly χ P Q D X Δ r t‖)
      simpa [Finset.card_range] using this
    refine (h2.trans h3).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (Nat.cast_nonneg R))
    rw [mul_pow]
    have hL_geP : (P : ℝ) ≤ bucketLeft P Δ r := by
      unfold bucketLeft; exact le_mul_of_one_le_right hP_pos.le (Real.one_le_exp (by positivity))
    have hsm : ‖primeBucketPoly χ P Q Δ r t‖ ≤ (P : ℝ) ^ (-α) := by
      refine (hsmall t ht r hr).trans ?_
      rw [Real.rpow_neg (by linarith [hL_geP]), Real.rpow_neg hP_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hP_pos α) (Real.rpow_le_rpow hP_pos.le hL_geP hα.le)
    have hsq : ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 ≤ (P : ℝ) ^ (-2 * α) := by
      calc ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 ≤ ((P : ℝ) ^ (-α)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsm 2
        _ = (P : ℝ) ^ (-2 * α) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; push_cast; ring
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  -- Bound each bucket `r < R` via MV on `cofactorBucketPoly`
  have hbucket : ∀ r ∈ Finset.range R,
      ∑ t ∈ 𝒯, ‖cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 ≤
        10 * C_MV * ((T + 1) * (3 * (Q : ℝ)) / X + 2) := fun r hr => by
    set L := bucketLeft P Δ r
    have hL_pos : 0 < L := by unfold L bucketLeft; positivity
    have hL_le3Q : L ≤ 3 * (Q : ℝ) := by
      have hr_lt : r < bucketCount P Q Δ := Finset.mem_range.mp hr
      have hceil : (r : ℝ) ≤ (Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ)) + 1 := by
        unfold bucketCount at hr_lt
        have : (r : ℝ) ≤ (⌈(Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ))⌉₊ : ℝ) := by exact_mod_cast (by omega : r ≤ ⌈(Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ))⌉₊)
        have hnn : 0 ≤ (Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ)) :=
          mul_nonneg hΔ_pos.le (Real.log_nonneg ((one_le_div hP_pos).mpr (by exact_mod_cast hPQ)))
        linarith [(Nat.ceil_lt_add_one hnn).le]
      unfold L bucketLeft
      have hexp_le : Real.exp ((r : ℝ) / (Δ : ℝ)) ≤ ((Q : ℝ) / (P : ℝ)) * Real.exp 1 := by
        have hdiv : (r : ℝ) / (Δ : ℝ) ≤ Real.log ((Q : ℝ) / (P : ℝ)) + 1 := by
          rw [div_le_iff₀ hΔ_pos]
          have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
          nlinarith
        calc Real.exp ((r : ℝ) / (Δ : ℝ)) ≤ Real.exp (Real.log ((Q : ℝ) / (P : ℝ)) + 1) := Real.exp_le_exp.mpr hdiv
          _ = ((Q : ℝ) / (P : ℝ)) * Real.exp 1 := by
              rw [Real.exp_add, Real.exp_log (div_pos (by exact_mod_cast (by omega : 0 < Q)) hP_pos)]
      calc (P : ℝ) * Real.exp ((r : ℝ) / (Δ : ℝ)) ≤ (P : ℝ) * (((Q : ℝ) / (P : ℝ)) * Real.exp 1) :=
            mul_le_mul_of_nonneg_left hexp_le hP_pos.le
        _ = (Q : ℝ) * Real.exp 1 := by field_simp [hP_pos.ne']
        _ ≤ 3 * (Q : ℝ) := by nlinarith [Real.exp_one_lt_d9]
    set M : ℝ := X / L
    have hM_ge16 : 16 ≤ M := by
      dsimp only [M]; rw [le_div_iff₀ hL_pos]; linarith
    have hM_pos : 0 < M := by linarith
    set M₁ : ℕ := ⌊M⌋₊ + 1
    set M₂ : ℕ := ⌊2 * M⌋₊
    have hM1_ge1 : 1 ≤ M₁ := by omega
    have hM1_le_M2 : M₁ ≤ M₂ := by
      have h1 : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM_pos.le
      have h2 : 2 * M < (⌊2 * M⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
      have : (M₁ : ℝ) ≤ (M₂ : ℝ) := by dsimp only [M₁, M₂]; push_cast; linarith
      exact_mod_cast this
    let b : ℕ → ℂ := fun m =>
      if omegaIcc P Q m < D then (ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ) else 0
    have hpoly : ∀ t : ℝ, cofactorBucketPoly χ P Q D X Δ r t = ∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I) := fun t => by
      unfold cofactorBucketPoly
      have h2M : 2 * X / bucketLeft P Δ r = 2 * M := by dsimp only [M, L]; ring
      rw [h2M]
      have hsub : (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun m => omegaIcc P Q m < D) ⊆ Finset.Icc M₁ M₂ := fun m hm => by
        have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1; exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
      calc ∑ m ∈ (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun m => omegaIcc P Q m < D),
              ((ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * I)
          = ∑ m ∈ (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun m => omegaIcc P Q m < D), b m * (m : ℂ) ^ (-(t : ℂ) * I) :=
            Finset.sum_congr rfl fun m hm => by simp [b, (Finset.mem_filter.mp hm).2]
        _ = ∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I) :=
            Finset.sum_subset hsub fun m hm hnot => by
              have hlt : ¬ omegaIcc P Q m < D := fun h => hnot (Finset.mem_filter.mpr
                ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩, h⟩)
              simp [b, hlt]
    simp_rw [hpoly]
    have hmv := hmv7 M₁ M₂ hM1_ge1 hM1_le_M2 b T hT 𝒯 h𝒯_bd h𝒯_sep
    have hl2 : ∑ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ^ 2 ≤ 2 / M := by
      have hpt : ∀ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ^ 2 ≤ 1 / M ^ 2 := fun m hm => by
        have hm_gt : M < (m : ℝ) := by
          have : (⌊M⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          linarith [Nat.lt_floor_add_one M]
        dsimp only [b]; split_ifs
        · rw [norm_div, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hμ : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
            by_cases h : Squarefree m
            · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
          have h1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖χ m‖ / ((1 + omegaIcc P Q m : ℕ) : ℝ) ≤ 1 := by
            have hnum : ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖χ m‖ ≤ 1 :=
              (mul_le_mul hμ (norm_dirichletChar_le_one χ m) (norm_nonneg _) zero_le_one).trans (by norm_num)
            exact (div_le_one (by positivity)).mpr (hnum.trans (by exact_mod_cast (by omega : 1 ≤ 1 + omegaIcc P Q m)))
          have h2 : ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖χ m‖ / ((1 + omegaIcc P Q m : ℕ) : ℝ) / (m : ℝ) ≤ 1 / M :=
            div_le_div₀ zero_le_one h1 hM_pos hm_gt.le
          calc _ ≤ (1 / M) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
            _ = 1 / M ^ 2 := by ring
        · simp; positivity
      calc ∑ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ^ 2 ≤ ∑ _m ∈ Finset.Icc M₁ M₂, (1 / M ^ 2) := Finset.sum_le_sum hpt
        _ = ((Finset.Icc M₁ M₂).card : ℝ) * (1 / M ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * M) * (1 / M ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Icc]
            have hle : M₁ ≤ M₂ + 1 := by omega
            have : (M₂ + 1 - M₁ : ℕ) ≤ M₂ := by omega
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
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
        have hrew : (T + 1 + (M₂ : ℝ)) * (2 / M) = 2 * ((T + 1) / M + (M₂ : ℝ) / M) := by ring
        linarith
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
  calc ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2
      ≤ ∑ t ∈ 𝒯, ((R : ℝ) * ∑ r ∈ Finset.range R, (P : ℝ) ^ (-2 * α) * ‖cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2) :=
        Finset.sum_le_sum hcs
    _ = (R : ℝ) * (P : ℝ) ^ (-2 * α) * ∑ r ∈ Finset.range R, ∑ t ∈ 𝒯, ‖cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
        congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (R : ℝ) * (P : ℝ) ^ (-2 * α) * ∑ _r ∈ Finset.range R, (10 * C_MV * ((T + 1) * (3 * (Q : ℝ)) / X + 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbucket) (by positivity)
    _ = 10 * C_MV * ((R : ℝ) ^ 2) * (P : ℝ) ^ (-2 * α) * ((T + 1) * (3 * (Q : ℝ)) / X + 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Non-vacuity witness for `T3D_MR_Prop1Part5`. -/
example : ∑ p ∈ (Finset.Icc 4 4).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
    Real.log (Real.log (4 : ℝ) / Real.log (4 : ℝ)) + 45 :=
  sum_primes_inv_Icc_le le_rfl le_rfl

end HardGapBarrier1.ShellLowerBound
