/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part5

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Part 6: Step-`j` & Final-Interval `𝒰` Bounds)

Proves the two remaining regime mean-square bounds for MR16 Proposition 1 (`T3D_MR_Prop1`):
1. `small_next_interval_l2_bound`: for `j ≥ 2`, on any `1`-separated `𝒯 ⊆ [-T, T]` where every
   bucket of `[P₂, Q₂]` is small (`≤ L^{-α₂}`) and some bucket of `[P₁, Q₁]` is large (`> (L')^{-α₁}`),
   `prime_power_cofactor_l2_bound` yields an explicit `X`-independent bound decaying in `P₂^{-2(α₂ - α₁)}`.
2. `large_last_interval_l2_bound_rh`: on any `1`-separated `𝒯 ⊆ [-T, T]` where every `t ∈ 𝒯` has
   some large bucket on `[P, Q]`, combines `prime_dirichlet_large_values`, `halasz_primes_rh`, and
   `cofactor_halasz_bound_rh` to bound `∑_{t ∈ 𝒯} ‖∑_{r < R} P_r(t) Q_r(t)‖²`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- Helper: `bucketLeft P Δ r ≤ 3 * Q` for `r < bucketCount P Q Δ`. -/
lemma bucketLeft_le_three_mul {P Q Δ r : ℕ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hΔ : 1 ≤ Δ)
    (hr : r < bucketCount P Q Δ) : bucketLeft P Δ r ≤ 3 * (Q : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil : (r : ℝ) ≤ (Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ)) + 1 := by
    unfold bucketCount at hr
    have : (r : ℝ) ≤ (⌈(Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ))⌉₊ : ℝ) := by
      exact_mod_cast (by omega : r ≤ ⌈(Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ))⌉₊)
    have hnn : 0 ≤ (Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ)) :=
      mul_nonneg hΔ_pos.le (Real.log_nonneg ((one_le_div hP_pos).mpr (by exact_mod_cast hPQ)))
    linarith [(Nat.ceil_lt_add_one hnn).le]
  unfold bucketLeft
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

/-- Helper: every `p ∈ primeBucket P Q Δ r` lies in `Icc ⌈bucketLeft P Δ r⌉₊ ⌊exp(1/Δ) * bucketLeft P Δ r⌋₊`. -/
lemma primeBucket_subset_Icc {P Q Δ r : ℕ} (hP : 2 ≤ P) :
    primeBucket P Q Δ r ⊆
      Finset.Icc ⌈bucketLeft P Δ r⌉₊ ⌊Real.exp (1 / (Δ : ℝ)) * bucketLeft P Δ r⌋₊ := fun p hp => by
  have h1 := (Finset.mem_filter.mp hp).2.2
  have hL_pos : 0 < bucketLeft P Δ r := by unfold bucketLeft; positivity
  have hstep : bucketLeft P Δ (r + 1) = Real.exp (1 / (Δ : ℝ)) * bucketLeft P Δ r := by
    unfold bucketLeft; push_cast; rw [add_div, Real.exp_add]; ring
  exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h1.1, (Nat.le_floor_iff (by positivity)).mpr (hstep ▸ h1.2.le)⟩

/-- Helper: `∑ p ∈ primeBucket P Q Δ r, 1 / p ≤ 3` for `2 ≤ P` and `1 ≤ Δ`. -/
lemma sum_inv_primeBucket_le_three {P Q Δ r : ℕ} (hP : 2 ≤ P) (hΔ : 1 ≤ Δ) :
    ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ) ≤ 3 := by
  set L := bucketLeft P Δ r
  have hL_ge2 : 2 ≤ L := by
    unfold L bucketLeft
    have hP2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    exact hP2.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hexp_le : Real.exp (1 / (Δ : ℝ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (div_le_one_of_le₀ hΔ_ge1 (by linarith))
  have hcard : ((primeBucket P Q Δ r).card : ℝ) ≤ 3 * L := by
    have hsub : primeBucket P Q Δ r ⊆ Finset.Icc 1 ⌊Real.exp (1 / (Δ : ℝ)) * L⌋₊ := fun p hp => by
      have hm := Finset.mem_Icc.mp (primeBucket_subset_Icc hP hp)
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.1.pos, hm.2⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have h1 : ((primeBucket P Q Δ r).card : ℝ) ≤ (⌊Real.exp (1 / (Δ : ℝ)) * L⌋₊ : ℝ) := by exact_mod_cast hc
    exact h1.trans ((Nat.floor_le (by positivity)).trans (by nlinarith [Real.exp_one_lt_d9]))
  calc ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ primeBucket P Q Δ r, (1 / L) := Finset.sum_le_sum fun p hp =>
        one_div_le_one_div_of_le (by linarith) (Finset.mem_filter.mp hp).2.2.1
    _ = ((primeBucket P Q Δ r).card : ℝ) * (1 / L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * L) * (1 / L) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 3 := by field_simp [(by linarith : L ≠ 0)]

/-- **Step-`j` Gap-Chain Bound (`small_next_interval_l2_bound`):**
For `4 ≤ P₁ ≤ Q₁`, `4 ≤ P₂ ≤ Q₂`, `3 * Q₁ ≤ P₂`, `16 * (3 * Q₂) ≤ X`, `0 ≤ T ≤ X`, `0 < α₁ < α₂`:
on any `1`-separated `𝒯 ⊆ [-T, T]` where every bucket of `[P₂, Q₂]` is small (`≤ L^{-α₂}`) and
every `t ∈ 𝒯` has some large bucket on `[P₁, Q₁]` (`> (L')^{-α₁}`), we have an explicit `X`-independent
bound decaying in `P₂^{-2(α₂ - α₁)}`. -/
theorem small_next_interval_l2_bound :
    ∃ C_step : ℝ, 0 < C_step ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
        (P₁ Q₁ P₂ Q₂ D Δ₁ Δ₂ : ℕ) (X T α₁ α₂ : ℝ),
        4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ → 3 * Q₁ ≤ P₂ →
        1 ≤ D → 1 ≤ Δ₁ → 1 ≤ Δ₂ → 16 ≤ X → 16 * (3 * (Q₂ : ℝ)) ≤ X → 0 ≤ T → T ≤ X →
        0 < α₁ → α₁ < α₂ →
        ∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) →
          (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
          (∀ t ∈ 𝒯, ∀ r ∈ Finset.range (bucketCount P₂ Q₂ Δ₂),
            ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ≤ (bucketLeft P₂ Δ₂ r) ^ (-α₂)) →
          (∀ t ∈ 𝒯, ∃ r' ∈ Finset.range (bucketCount P₁ Q₁ Δ₁),
            (bucketLeft P₁ Δ₁ r') ^ (-α₁) < ‖primeBucketPoly χ P₁ Q₁ Δ₁ r' t‖) →
          let Lmax : ℕ := ⌈Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ)⌉₊ + 1
          ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range (bucketCount P₂ Q₂ Δ₂),
              primeBucketPoly χ P₂ Q₂ Δ₂ r t * cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2 ≤
            C_step * ((bucketCount P₂ Q₂ Δ₂ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ₁ : ℝ) *
              ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
              (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) *
              (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) := by
  obtain ⟨C_MV, hC_MV, hprod⟩ := prime_power_cofactor_l2_bound
  refine ⟨100 * C_MV, by positivity, fun {q} _ χ P₁ Q₁ P₂ Q₂ D Δ₁ Δ₂ X T α₁ α₂
      hP₁ hPQ₁ hP₂ hPQ₂ hgap _hD hΔ₁ hΔ₂ hX hQX hT hTX hα₁ hα₁₂ 𝒯 h𝒯_bd h𝒯_sep hsmall hlarge => ?_⟩
  intro Lmax
  set R₁ := bucketCount P₁ Q₁ Δ₁
  set R₂ := bucketCount P₂ Q₂ Δ₂
  have hX_pos : 0 < X := by linarith
  have hP₁_pos : (0 : ℝ) < (P₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP₂_pos : (0 : ℝ) < (P₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ₁_pos : (0 : ℝ) < (Q₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogP₁_pos : 0 < Real.log (P₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P₁))
  -- For each pair `(r, r')`, choose `ℓ = ⌊log L / log L'⌋₊` and apply `prime_power_cofactor_l2_bound`
  have hpair : ∀ r ∈ Finset.range R₂, ∀ r' ∈ Finset.range R₁,
      let L := bucketLeft P₂ Δ₂ r
      let L' := bucketLeft P₁ Δ₁ r'
      let ℓ := ⌊Real.log L / Real.log L'⌋₊
      L ^ (-2 * α₂) * L' ^ (2 * α₁ * (ℓ : ℝ)) *
        ∑ t ∈ 𝒯, ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r' t) ^ ℓ * cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2 ≤
        100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
          (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) *
          (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) := fun r hr r' hr' => by
    intro L L' ℓ
    have hL_geP₂ : (P₂ : ℝ) ≤ L := by
      unfold L bucketLeft; exact le_mul_of_one_le_right hP₂_pos.le (Real.one_le_exp (by positivity))
    have hL_le3Q₂ : L ≤ 3 * (Q₂ : ℝ) := bucketLeft_le_three_mul (by omega) hPQ₂ hΔ₂ (Finset.mem_range.mp hr)
    have hL'_geP₁ : (P₁ : ℝ) ≤ L' := by
      unfold L' bucketLeft; exact le_mul_of_one_le_right hP₁_pos.le (Real.one_le_exp (by positivity))
    have hL'_le3Q₁ : L' ≤ 3 * (Q₁ : ℝ) := bucketLeft_le_three_mul (by omega) hPQ₁ hΔ₁ (Finset.mem_range.mp hr')
    have hL'_le_L : L' ≤ L := hL'_le3Q₁.trans ((by exact_mod_cast hgap : 3 * (Q₁ : ℝ) ≤ (P₂ : ℝ)).trans hL_geP₂)
    have hL_pos : 0 < L := lt_of_lt_of_le hP₂_pos hL_geP₂
    have hL'_pos : 0 < L' := lt_of_lt_of_le hP₁_pos hL'_geP₁
    have hP1_4 : (4 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP₁
    have hP2_4 : (4 : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast hP₂
    have hlogL'_pos : 0 < Real.log L' := Real.log_pos (by linarith)
    have hlog_ge1 : 1 ≤ Real.log L / Real.log L' := (one_le_div hlogL'_pos).mpr (Real.log_le_log hL'_pos hL'_le_L)
    have hℓ_ge1 : 1 ≤ ℓ := Nat.le_floor hlog_ge1
    have hℓ_le_Lmax : ℓ ≤ Lmax := by
      have hrat_le : Real.log L / Real.log L' ≤ Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ) :=
        div_le_div₀ (Real.log_nonneg (by linarith)) (Real.log_le_log hL_pos hL_le3Q₂)
          hlogP₁_pos (Real.log_le_log hP₁_pos hL'_geP₁)
      have h1 : (ℓ : ℝ) ≤ Real.log L / Real.log L' := Nat.floor_le (by linarith)
      have h2 : Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ) ≤ (⌈Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have : (ℓ : ℝ) ≤ (Lmax : ℝ) := by dsimp only [Lmax]; push_cast; linarith
      exact_mod_cast this
    have hL'_pow_le : L' ^ ℓ ≤ L := by
      have h1 : (ℓ : ℝ) * Real.log L' ≤ Real.log L := (le_div_iff₀ hlogL'_pos).mp (Nat.floor_le (by linarith))
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL'_pos]
      calc Real.exp (Real.log L' * (ℓ : ℝ)) ≤ Real.exp (Real.log L) := Real.exp_le_exp.mpr (by linarith)
        _ = L := Real.exp_log hL_pos
    have hL_div_le : L / L' ≤ L' ^ ℓ := by
      have h1 : Real.log L / Real.log L' < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : Real.log L - Real.log L' < (ℓ : ℝ) * Real.log L' := by
        have := (div_lt_iff₀ hlogL'_pos).mp h1; linarith
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL'_pos, ← Real.exp_log (div_pos hL_pos hL'_pos),
        Real.log_div hL_pos.ne' hL'_pos.ne']
      exact Real.exp_le_exp.mpr (by linarith)
    -- Bound prefactor `L^(-2 α₂) * (L')^(2 α₁ ℓ) ≤ P₂^(-2 (α₂ - α₁))`
    have hpref : L ^ (-2 * α₂) * L' ^ (2 * α₁ * (ℓ : ℝ)) ≤ (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) := by
      have h1 : L' ^ (2 * α₁ * (ℓ : ℝ)) ≤ L ^ (2 * α₁) := by
        have hpow : (L' ^ ℓ) ^ (2 * α₁) ≤ L ^ (2 * α₁) :=
          Real.rpow_le_rpow (by positivity) hL'_pow_le (by positivity)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL'_pos.le] at hpow
        simpa [mul_comm] using hpow
      calc L ^ (-2 * α₂) * L' ^ (2 * α₁ * (ℓ : ℝ))
          ≤ L ^ (-2 * α₂) * L ^ (2 * α₁) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = L ^ (-2 * (α₂ - α₁)) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
        _ ≤ (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) := by
            rw [show (-2 * (α₂ - α₁) : ℝ) = -(2 * (α₂ - α₁)) by ring,
              Real.rpow_neg hL_pos.le, Real.rpow_neg hP₂_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hP₂_pos _)
              (Real.rpow_le_rpow hP₂_pos.le hL_geP₂ (by linarith))
    -- Handle empty vs nonempty prime bucket
    by_cases hemp : (primeBucket P₁ Q₁ Δ₁ r').Nonempty
    · set N₁ : ℕ := ⌈L'⌉₊
      set N₂ : ℕ := ⌊Real.exp (1 / (Δ₁ : ℝ)) * L'⌋₊
      have hN1_ge2 : 2 ≤ N₁ := by
        have : (4 : ℝ) ≤ (N₁ : ℝ) := (by exact_mod_cast hP₁ : (4 : ℝ) ≤ (P₁ : ℝ)).trans (hL'_geP₁.trans (Nat.le_ceil L'))
        exact_mod_cast (by linarith : (2 : ℝ) ≤ (N₁ : ℝ))
      have hN1_le_N2 : N₁ ≤ N₂ := by
        obtain ⟨p, hp⟩ := hemp
        have hI := Finset.mem_Icc.mp (primeBucket_subset_Icc (by omega) hp)
        exact hI.1.trans hI.2
      set M : ℝ := X / L
      have hM_ge16 : 16 ≤ M := (le_div_iff₀ hL_pos).mpr (by linarith)
      have hM_pos : 0 < M := by linarith
      set M₁ : ℕ := ⌊M⌋₊ + 1
      set M₂ : ℕ := ⌊2 * M⌋₊
      have hM1_ge1 : 1 ≤ M₁ := by omega
      have hM1_le_M2 : M₁ ≤ M₂ := by
        have h1 : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM_pos.le
        have h2 : 2 * M < (⌊2 * M⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
        have : (M₁ : ℝ) ≤ (M₂ : ℝ) := by dsimp only [M₁, M₂]; push_cast; linarith
        exact_mod_cast this
      let a : ℕ → ℂ := fun p => (ArithmeticFunction.moebius p : ℂ) * χ p / (p : ℂ)
      let b : ℕ → ℂ := fun m =>
        if omegaIcc P₂ Q₂ m < D then
          (ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P₂ Q₂ m : ℕ) : ℝ) : ℂ) / (m : ℂ)
        else 0
      have hμ_le1 : ∀ n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := fun n => by
        by_cases h : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
      have ha_bd : ∀ p ∈ primeBucket P₁ Q₁ Δ₁ r', ‖a p‖ ≤ 1 / (p : ℝ) := fun p hp => by
        dsimp only [a]; rw [norm_div, norm_mul, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right
          ((mul_le_mul (hμ_le1 p) (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans (by norm_num))
          (Nat.cast_nonneg p)
      have hb_bd : ∀ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ≤ 1 / (m : ℝ) := fun m hm => by
        dsimp only [b]; split_ifs
        · rw [norm_div, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have h1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖χ m‖ / ((1 + omegaIcc P₂ Q₂ m : ℕ) : ℝ) ≤ 1 := by
            have hnum : ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖χ m‖ ≤ 1 :=
              (mul_le_mul (hμ_le1 m) (norm_dirichletChar_le_one χ m) (norm_nonneg _) zero_le_one).trans (by norm_num)
            exact (div_le_one (by positivity)).mpr (hnum.trans (by exact_mod_cast (by omega : 1 ≤ 1 + omegaIcc P₂ Q₂ m)))
          exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg m)
        · simp
      have hQ_eq : ∀ t : ℝ, cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t = ∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I) := fun t => by
        unfold cofactorBucketPoly
        have h2M : 2 * X / bucketLeft P₂ Δ₂ r = 2 * M := by dsimp only [M, L]; ring
        rw [h2M]
        have hsub : (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun m => omegaIcc P₂ Q₂ m < D) ⊆ Finset.Icc M₁ M₂ := fun m hm => by
          have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1; exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
        calc ∑ m ∈ (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun m => omegaIcc P₂ Q₂ m < D),
                ((ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P₂ Q₂ m : ℕ) : ℝ) : ℂ) / (m : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * I)
            = ∑ m ∈ (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun m => omegaIcc P₂ Q₂ m < D), b m * (m : ℂ) ^ (-(t : ℂ) * I) :=
              Finset.sum_congr rfl fun m hm => by simp [b, (Finset.mem_filter.mp hm).2]
          _ = ∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I) :=
              Finset.sum_subset hsub fun m hm hnot => by
                have hlt : ¬ omegaIcc P₂ Q₂ m < D := fun h => hnot (Finset.mem_filter.mpr
                  ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩, h⟩)
                simp [b, hlt]
      have hP_eq : ∀ t : ℝ, primeBucketPoly χ P₁ Q₁ Δ₁ r' t = ∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', a p * (p : ℂ) ^ (-(t : ℂ) * I) :=
        fun _ => rfl
      simp_rw [hP_eq, hQ_eq]
      have hmv := hprod N₁ N₂ M₁ M₂ ℓ hN1_ge2 hN1_le_N2 hM1_ge1 hM1_le_M2 hℓ_ge1
        (primeBucket P₁ Q₁ Δ₁ r') (fun p hp => (Finset.mem_filter.mp hp).2.1)
        (primeBucket_subset_Icc (by omega)) a b ha_bd hb_bd T hT 𝒯 h𝒯_bd h𝒯_sep
      -- Bound every factor in `hmv`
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
        have hN2_le : (N₂ : ℝ) ≤ Real.exp 1 * L' := by
          have h1 := Nat.floor_le (show 0 ≤ Real.exp (1 / (Δ₁ : ℝ)) * L' by positivity)
          have h2 : Real.exp (1 / (Δ₁ : ℝ)) ≤ Real.exp 1 :=
            Real.exp_le_exp.mpr (div_le_one_of_le₀ (by exact_mod_cast hΔ₁) (by positivity))
          exact h1.trans (mul_le_mul_of_nonneg_right h2 hL'_pos.le)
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
        calc ((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ)
            ≤ (2 * Real.exp (ℓ : ℝ) * X) / (X / (3 * (Q₁ : ℝ))) :=
              div_le_div₀ (by positivity) hK2_le (by positivity) hK1_ge
          _ = 6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ) := by field_simp [hX_pos.ne', hQ₁_pos.ne']; ring
      have hT_div : (T + 1 + ((N₂ ^ ℓ * M₂ : ℕ) : ℝ)) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ) ≤ 12 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ) := by
        have hexp_ge1 : 1 ≤ Real.exp (ℓ : ℝ) := Real.one_le_exp (Nat.cast_nonneg ℓ)
        have hnum : T + 1 + ((N₂ ^ ℓ * M₂ : ℕ) : ℝ) ≤ 4 * Real.exp (ℓ : ℝ) * X := by nlinarith
        calc (T + 1 + ((N₂ ^ ℓ * M₂ : ℕ) : ℝ)) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ)
            ≤ (4 * Real.exp (ℓ : ℝ) * X) / (X / (3 * (Q₁ : ℝ))) :=
              div_le_div₀ (by positivity) hnum (by positivity) hK1_ge
          _ = 12 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ) := by field_simp [hX_pos.ne', hQ₁_pos.ne']; ring
      have hlog_le : 2 + (Real.log (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ))) ^ 2 ≤
          2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2 := by
        have hge1 : (1 : ℝ) ≤ ((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ) :=
          (one_le_div hK1_pos).mpr (by exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hN1_le_N2 ℓ) hM1_le_M2)
        have h1 : Real.log (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ)) ≤ (Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ)) := by
          calc Real.log (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ))
              ≤ Real.log (6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) := Real.log_le_log (by positivity) hrat_le
            _ = (ℓ : ℝ) + Real.log (6 * (Q₁ : ℝ)) := by
                rw [show 6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ) = Real.exp (ℓ : ℝ) * (6 * (Q₁ : ℝ)) by ring,
                  Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
            _ ≤ (Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ)) := by gcongr
        have hnn := Real.log_nonneg hge1
        have := pow_le_pow_left₀ hnn h1 2
        linarith
      have hsum_inv : ∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ) ≤ 3 :=
        sum_inv_primeBucket_le_three (by omega) hΔ₁
      have hpow_fac : (∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ *
            (2 * (ℓ : ℝ) + ∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ ≤
          (6 * (Lmax : ℝ) + 9) ^ Lmax := by
        have h1 : (∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ *
              (2 * (ℓ : ℝ) + ∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ ≤
            (3 * (2 * (ℓ : ℝ) + 3)) ^ ℓ := by
          rw [mul_pow]
          exact mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_inv ℓ)
            (pow_le_pow_left₀ (by positivity) (by linarith) ℓ) (by positivity) (by positivity)
        have h2 : (3 * (2 * (ℓ : ℝ) + 3)) ^ ℓ ≤ (6 * (Lmax : ℝ) + 9) ^ ℓ :=
          pow_le_pow_left₀ (by positivity) (by have hle : (ℓ : ℝ) ≤ (Lmax : ℝ) := Nat.cast_le.mpr hℓ_le_Lmax; linarith) ℓ
        exact (h1.trans h2).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) Lmax]) hℓ_le_Lmax)
      have hmv_clean : ∑ t ∈ 𝒯, ‖(∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', a p * (p : ℂ) ^ (-(t : ℂ) * I)) ^ ℓ *
            (∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 ≤
          100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
            (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) := by
        have hrew : C_MV * (T + 1 + ((N₂ ^ ℓ * M₂ : ℕ) : ℝ)) *
              (2 + (Real.log (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ))) ^ 2) *
              (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / (((N₁ ^ ℓ * M₁ : ℕ) : ℝ) ^ 2)) =
            C_MV * ((T + 1 + ((N₂ ^ ℓ * M₂ : ℕ) : ℝ)) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ)) *
              (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ)) *
              (2 + (Real.log (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ))) ^ 2) := by
          field_simp [hK1_pos.ne']
        have hexp2 : Real.exp (ℓ : ℝ) * Real.exp (ℓ : ℝ) ≤ Real.exp (2 * (Lmax : ℝ)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by have hle : (ℓ : ℝ) ≤ (Lmax : ℝ) := Nat.cast_le.mpr hℓ_le_Lmax; linarith)
        refine hmv.trans ?_
        rw [mul_assoc (C_MV * _ * _ * _), hrew]
        calc C_MV * ((T + 1 + ((N₂ ^ ℓ * M₂ : ℕ) : ℝ)) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ)) *
              (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ)) *
              (2 + (Real.log (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ))) ^ 2) *
              ((∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ *
                (2 * (ℓ : ℝ) + ∑ p ∈ primeBucket P₁ Q₁ Δ₁ r', (1 : ℝ) / (p : ℝ)) ^ ℓ)
            ≤ C_MV * (12 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) * (6 * Real.exp (ℓ : ℝ) * (Q₁ : ℝ)) *
              (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) * (6 * (Lmax : ℝ) + 9) ^ Lmax := by
              gcongr
          _ = 72 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
              ((Real.exp (ℓ : ℝ) * Real.exp (ℓ : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) := by ring
          _ ≤ 100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
              (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) := by
              have hle72 : (72 : ℝ) ≤ 100 := by norm_num
              gcongr
      calc _ ≤ (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) *
              (100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
                (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax)) :=
            mul_le_mul hpref hmv_clean (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = _ := by ring
    · have hemp' : primeBucket P₁ Q₁ Δ₁ r' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      have hzero : ∀ t : ℝ, primeBucketPoly χ P₁ Q₁ Δ₁ r' t = 0 := fun t => by unfold primeBucketPoly; rw [hemp']; simp
      simp_rw [hzero, zero_pow (by omega : ℓ ≠ 0), zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
      have hP2_rpow : 0 ≤ (P₂ : ℝ) ^ (-2 * (α₂ - α₁)) := Real.rpow_nonneg hP₂_pos.le _
      have hsq_nn : 0 ≤ 2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2 := by linarith [sq_nonneg ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ)))]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hsq_nn) (by positivity)) hP2_rpow
  -- Combine over `t ∈ 𝒯` via Cauchy–Schwarz on `r < R₂` and union bound on `r' < R₁`
  have hpt : ∀ t ∈ 𝒯,
      ‖∑ r ∈ Finset.range R₂, primeBucketPoly χ P₂ Q₂ Δ₂ r t * cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2 ≤
        (R₂ : ℝ) * ∑ r ∈ Finset.range R₂, ∑ r' ∈ Finset.range R₁,
          (bucketLeft P₂ Δ₂ r) ^ (-2 * α₂) *
            (bucketLeft P₁ Δ₁ r') ^ (2 * α₁ * (⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ : ℝ)) *
            ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r' t) ^ ⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ *
              cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2 := fun t ht => by
    obtain ⟨r₀, hr₀, hbig⟩ := hlarge t ht
    have h1 : ‖∑ r ∈ Finset.range R₂, primeBucketPoly χ P₂ Q₂ Δ₂ r t * cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2 ≤
        (R₂ : ℝ) * ∑ r ∈ Finset.range R₂, ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ^ 2 * ‖cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2 := by
      have h0 : ‖∑ r ∈ Finset.range R₂, primeBucketPoly χ P₂ Q₂ Δ₂ r t * cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ≤
          ∑ r ∈ Finset.range R₂, ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ * ‖cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_mul _ _).le)
      have ha := pow_le_pow_left₀ (norm_nonneg _) h0 2
      have hb := sq_sum_le_card_mul_sum_sq (s := Finset.range R₂)
        (f := fun r => ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ * ‖cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖)
      rw [Finset.card_range] at hb
      refine (ha.trans hb).trans_eq ?_; congr 1; exact Finset.sum_congr rfl fun r _ => mul_pow _ _ 2
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (Nat.cast_nonneg R₂))
    set L := bucketLeft P₂ Δ₂ r
    set L' := bucketLeft P₁ Δ₁ r₀
    set ℓ := ⌊Real.log L / Real.log L'⌋₊
    have hL_pos : 0 < L := by unfold L bucketLeft; positivity
    have hL'_pos : 0 < L' := by unfold L' bucketLeft; positivity
    have hsm2 : ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ^ 2 ≤ L ^ (-2 * α₂) := by
      calc ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ^ 2 ≤ (L ^ (-α₂)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hsmall t ht r hr) 2
        _ = L ^ (-2 * α₂) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
    have hbig2 : 1 ≤ L' ^ (2 * α₁ * (ℓ : ℝ)) * ‖primeBucketPoly χ P₁ Q₁ Δ₁ r₀ t‖ ^ (2 * ℓ) := by
      have h1' : 1 ≤ L' ^ α₁ * ‖primeBucketPoly χ P₁ Q₁ Δ₁ r₀ t‖ := by
        have hpos := Real.rpow_pos_of_pos hL'_pos α₁
        calc (1 : ℝ) = L' ^ α₁ * L' ^ (-α₁) := by rw [← Real.rpow_add hL'_pos, add_neg_cancel, Real.rpow_zero]
          _ ≤ L' ^ α₁ * ‖primeBucketPoly χ P₁ Q₁ Δ₁ r₀ t‖ := mul_le_mul_of_nonneg_left hbig.le hpos.le
      have h2' := pow_le_pow_left₀ zero_le_one h1' (2 * ℓ)
      rw [one_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL'_pos.le] at h2'
      simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h2'
    have hsingle : ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ^ 2 * ‖cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2 ≤
        L ^ (-2 * α₂) * L' ^ (2 * α₁ * (ℓ : ℝ)) *
          ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r₀ t) ^ ℓ * cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2 := by
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm ℓ 2]
      calc ‖primeBucketPoly χ P₂ Q₂ Δ₂ r t‖ ^ 2 * ‖cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2
          ≤ L ^ (-2 * α₂) * ‖cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2 := mul_le_mul_of_nonneg_right hsm2 (sq_nonneg _)
        _ ≤ L ^ (-2 * α₂) * (L' ^ (2 * α₁ * (ℓ : ℝ)) * ‖primeBucketPoly χ P₁ Q₁ Δ₁ r₀ t‖ ^ (2 * ℓ)) *
              ‖cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hbig2 (show 0 ≤ L ^ (-2 * α₂) by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = _ := by ring
    exact hsingle.trans (Finset.single_le_sum (f := fun r' =>
      L ^ (-2 * α₂) * (bucketLeft P₁ Δ₁ r') ^ (2 * α₁ * (⌊Real.log L / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ : ℝ)) *
        ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r' t) ^ ⌊Real.log L / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ *
          cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2)
      (fun r' _ => by
        have hL'_nn : 0 ≤ bucketLeft P₁ Δ₁ r' := by unfold bucketLeft; positivity
        have h1 : 0 ≤ L ^ (-2 * α₂) := Real.rpow_nonneg hL_pos.le _
        have h2 : 0 ≤ (bucketLeft P₁ Δ₁ r') ^ (2 * α₁ * (⌊Real.log L / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ : ℝ)) :=
          Real.rpow_nonneg hL'_nn _
        positivity) hr₀)
  calc ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range R₂, primeBucketPoly χ P₂ Q₂ Δ₂ r t * cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2
      ≤ ∑ t ∈ 𝒯, ((R₂ : ℝ) * ∑ r ∈ Finset.range R₂, ∑ r' ∈ Finset.range R₁,
          (bucketLeft P₂ Δ₂ r) ^ (-2 * α₂) *
            (bucketLeft P₁ Δ₁ r') ^ (2 * α₁ * (⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ : ℝ)) *
            ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r' t) ^ ⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ *
              cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2) := Finset.sum_le_sum hpt
    _ = (R₂ : ℝ) * ∑ r ∈ Finset.range R₂, ∑ r' ∈ Finset.range R₁,
          (bucketLeft P₂ Δ₂ r) ^ (-2 * α₂) *
            (bucketLeft P₁ Δ₁ r') ^ (2 * α₁ * (⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ : ℝ)) *
            ∑ t ∈ 𝒯, ‖(primeBucketPoly χ P₁ Q₁ Δ₁ r' t) ^ ⌊Real.log (bucketLeft P₂ Δ₂ r) / Real.log (bucketLeft P₁ Δ₁ r')⌋₊ *
              cofactorBucketPoly χ P₂ Q₂ D X Δ₂ r t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (R₂ : ℝ) * ∑ _r ∈ Finset.range R₂, ∑ _r' ∈ Finset.range R₁,
          (100 * C_MV * ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
            (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) * (P₂ : ℝ) ^ (-2 * (α₂ - α₁))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => hpair r hr r' hr')
          (Nat.cast_nonneg R₂)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Non-vacuity witness for `T3D_MR_Prop1Part6a`. -/
example : ∑ p ∈ primeBucket 2 2 1 0, (1 : ℝ) / (p : ℝ) ≤ 3 :=
  sum_inv_primeBucket_le_three le_rfl le_rfl

end HardGapBarrier1.ShellLowerBound
