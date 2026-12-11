/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part6a

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Part 6: Final-Interval `𝒰` Bound)

Proves `large_last_interval_l2_bound_rh`: on any `1`-separated `𝒯 ⊆ [-T, T]` where every `t ∈ 𝒯`
has some large bucket on `[P, Q]`, combines `prime_dirichlet_large_values`, `halasz_primes_rh`,
and `cofactor_halasz_bound_rh` to bound `∑_{t ∈ 𝒯} ‖∑_{r < R} P_r(t) Q_r(t)‖²`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- **Final-Interval Large-Prime Bound (`large_last_interval_l2_bound_rh`):**
Under `RiemannHypothesis`, for any `χ : DirichletCharacter ℂ q`, on any `1`-separated `𝒯 ⊆ [-T, T]`
where every `t ∈ 𝒯` has some large bucket `r < R` on `[P, Q]`: combines `prime_dirichlet_large_values`,
`halasz_primes_rh`, and `cofactor_halasz_bound_rh`. -/
theorem large_last_interval_l2_bound_rh (hRH : RiemannHypothesis) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∃ C_last c_h C_h : ℝ, 0 < C_last ∧ 0 < c_h ∧ 0 < C_h ∧
      ∀ (P Q D Δ : ℕ) (X T α : ℝ),
        4 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X →
        16 * (3 * (Q : ℝ)) * (Q : ℝ) ^ (D - 1) ≤ X →
        0 ≤ T → T ≤ X → T ≤ (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D - 1)) ^ 2 →
        0 < α →
        ∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) →
          (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
          (∀ t ∈ 𝒯, ∃ r ∈ Finset.range (bucketCount P Q Δ),
            (bucketLeft P Δ r) ^ (-α) < ‖primeBucketPoly χ P Q Δ r t‖) →
          let R := bucketCount P Q Δ
          let M_P := ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
          let kmax := ⌊Real.log X / Real.log (P : ℝ)⌋₊ + 1
          let E_cof := (D : ℝ) * (1 + M_P) ^ D *
              (C_h * (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D - 1))) ^ (-c_h) + 2 * (D : ℝ) / (P : ℝ)) +
              2 * (D : ℝ) * (4 : ℝ) ^ D * M_P ^ D / (D.factorial : ℝ)
          let U_bd := (R : ℝ) * ((3 * (Q : ℝ) * X) ^ (2 * α)) *
              (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * (18 : ℝ) ^ kmax
          ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range R,
              primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 ≤
            C_last * ((R : ℝ) / Real.log (P : ℝ)) * M_P * E_cof ^ 2 *
              (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C_MV, hC_MV, hlv⟩ := prime_dirichlet_large_values
  obtain ⟨C₁₁, hC₁₁, hhal_p⟩ := halasz_primes_rh hRH
  obtain ⟨c_h, C_h, hch_pos, hCh_pos, hcof⟩ := cofactor_halasz_bound_rh hRH χ
  refine ⟨100 * C₁₁ * (C_MV + 1), c_h, C_h, by positivity, hch_pos, hCh_pos,
    fun P Q D Δ X T α hP hPQ hD hΔ hX hQX hT hTX hT_cof hα 𝒯 h𝒯_bd h𝒯_sep hlarge => ?_⟩
  intro R M_P kmax E_cof U_bd
  have hX_pos : 0 < X := by linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  -- Step 1: Bound `𝒯.card ≤ C_MV * U_bd` via `prime_dirichlet_large_values`
  have hcard_𝒯 : (𝒯.card : ℝ) ≤ C_MV * U_bd := by
    have hcov : 𝒯 ⊆ (Finset.range R).biUnion (fun r => 𝒯.filter (fun t => (bucketLeft P Δ r) ^ (-α) < ‖primeBucketPoly χ P Q Δ r t‖)) := by
      intro t ht; obtain ⟨r, hr, hbig⟩ := hlarge t ht
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨ht, hbig⟩⟩
    have hper_r : ∀ r ∈ Finset.range R,
        ((𝒯.filter (fun t => (bucketLeft P Δ r) ^ (-α) < ‖primeBucketPoly χ P Q Δ r t‖)).card : ℝ) ≤
          C_MV * ((3 * (Q : ℝ) * X) ^ (2 * α)) * (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * (18 : ℝ) ^ kmax := fun r hr => by
      set 𝒯_r := 𝒯.filter (fun t => (bucketLeft P Δ r) ^ (-α) < ‖primeBucketPoly χ P Q Δ r t‖)
      set L := bucketLeft P Δ r
      have hL_geP : (P : ℝ) ≤ L := by unfold L bucketLeft; exact le_mul_of_one_le_right hP_pos.le (Real.one_le_exp (by positivity))
      have hL_le3Q : L ≤ 3 * (Q : ℝ) := bucketLeft_le_three_mul (by omega) hPQ hΔ (Finset.mem_range.mp hr)
      have hL_pos : 0 < L := lt_of_lt_of_le hP_pos hL_geP
      have hP_4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
      by_cases hemp : (primeBucket P Q Δ r).Nonempty
      · set k : ℕ := ⌊Real.log X / Real.log L⌋₊ + 1
        have hk_ge1 : 1 ≤ k := by omega
        have hk_le : k ≤ kmax := by
          dsimp only [k, kmax]
          have h1 : Real.log X / Real.log L ≤ Real.log X / Real.log (P : ℝ) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hlogP_pos (Real.log_le_log hP_pos hL_geP)
          exact Nat.succ_le_succ (Nat.floor_mono h1)
        have hX_le_Lk : X ≤ L ^ k := by
          have h1 : Real.log X < (k : ℝ) * Real.log L := by
            have := Nat.lt_floor_add_one (Real.log X / Real.log L)
            dsimp only [k]; push_cast; exact (div_lt_iff₀ hlogL_pos).mp this
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos, ← Real.exp_log hX_pos]
          exact Real.exp_le_exp.mpr (by linarith)
        have hLk_le : L ^ k ≤ 3 * (Q : ℝ) * X := by
          have h1 : (⌊Real.log X / Real.log L⌋₊ : ℝ) * Real.log L ≤ Real.log X :=
            (le_div_iff₀ hlogL_pos).mp (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlogL_pos.le))
          have h2 : L ^ ⌊Real.log X / Real.log L⌋₊ ≤ X := by
            calc L ^ ⌊Real.log X / Real.log L⌋₊
                = Real.exp ((⌊Real.log X / Real.log L⌋₊ : ℝ) * Real.log L) := by
                    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos, mul_comm]
              _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr h1
              _ = X := Real.exp_log hX_pos
          dsimp only [k]; rw [pow_succ']
          exact mul_le_mul hL_le3Q h2 (by positivity) (by positivity)
        set N₁ : ℕ := ⌈L⌉₊
        set N₂ : ℕ := ⌊Real.exp (1 / (Δ : ℝ)) * L⌋₊
        have hN1_ge2 : 2 ≤ N₁ := by
          have : (4 : ℝ) ≤ (N₁ : ℝ) := (by exact_mod_cast hP : (4 : ℝ) ≤ (P : ℝ)).trans (hL_geP.trans (Nat.le_ceil L))
          exact_mod_cast (by linarith : (2 : ℝ) ≤ (N₁ : ℝ))
        have hN1_le_N2 : N₁ ≤ N₂ := by
          obtain ⟨p, hp⟩ := hemp
          have hI := Finset.mem_Icc.mp (primeBucket_subset_Icc (by omega) hp)
          exact hI.1.trans hI.2
        let a : ℕ → ℂ := fun p => (ArithmeticFunction.moebius p : ℂ) * χ p / (p : ℂ)
        have hlv_r := hlv N₁ N₂ (by omega) hN1_le_N2 (primeBucket P Q Δ r)
          (fun p hp => (Finset.mem_filter.mp hp).2.1) (primeBucket_subset_Icc (by omega)) a T (L ^ (-α)) hT
          (Real.rpow_pos_of_pos hL_pos _) 𝒯_r (fun t ht => h𝒯_bd t (Finset.mem_filter.mp ht).1)
          (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne)
          (fun t ht => (Finset.mem_filter.mp ht).2.le) k hk_ge1
        have hV_inv : ((L ^ (-α)) ^ (2 * k))⁻¹ = L ^ (2 * α * (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, ← Real.rpow_neg hL_pos.le]
          congr 1; push_cast; ring
        have hsum_sq : ∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2 ≤ 3 / L := by
          have hμ_le1 : ∀ n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := fun n => by
            by_cases h : Squarefree n
            · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
          have h1 : ∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2 ≤ (1 / L) * ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_geL : L ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.1
            dsimp only [a]; rw [norm_div, norm_mul, Complex.norm_natCast, div_pow]
            have hnum : (‖(ArithmeticFunction.moebius p : ℂ)‖ * ‖χ p‖) ^ 2 ≤ 1 := by
              have hle1 : ‖(ArithmeticFunction.moebius p : ℂ)‖ * ‖χ p‖ ≤ 1 :=
                (mul_le_mul (hμ_le1 p) (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans (by norm_num)
              exact (pow_le_pow_left₀ (by positivity) hle1 2).trans (by norm_num)
            calc (‖(ArithmeticFunction.moebius p : ℂ)‖ * ‖χ p‖) ^ 2 / (p : ℝ) ^ 2
                ≤ 1 / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
              _ = (1 / (p : ℝ)) * (1 / (p : ℝ)) := by ring
              _ ≤ (1 / L) * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hL_pos hp_geL) (by positivity)
          calc ∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2
              ≤ (1 / L) * ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ) := h1
            _ ≤ (1 / L) * 3 := mul_le_mul_of_nonneg_left (sum_inv_primeBucket_le_three (by omega) hΔ) (by positivity)
            _ = 3 / L := by ring
        have hN2_le : (N₂ : ℝ) ≤ 3 * L := by
          have h1 := Nat.floor_le (show 0 ≤ Real.exp (1 / (Δ : ℝ)) * L by positivity)
          have h2 : Real.exp (1 / (Δ : ℝ)) ≤ 3 :=
            (Real.exp_le_exp.mpr (div_le_one_of_le₀ (by exact_mod_cast hΔ) (by positivity))).trans (by linarith [Real.exp_one_lt_d9])
          exact h1.trans (mul_le_mul_of_nonneg_right h2 hL_pos.le)
        have hlog_N : Real.log ((N₂ : ℝ) / (N₁ : ℝ)) ≤ 2 := by
          have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
          have hN2_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (by omega : 0 < N₂)
          have h1 : (N₂ : ℝ) / (N₁ : ℝ) ≤ 3 := (div_le_iff₀ hN1_pos).mpr (hN2_le.trans (by linarith [Nat.le_ceil L]))
          exact (Real.log_le_log (div_pos hN2_pos hN1_pos) h1).trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)])
        have hcomb : (T + 1 + (N₂ : ℝ) ^ k) * (3 / L) ^ k ≤ 18 ^ k := by
          have h1 : T + 1 + (N₂ : ℝ) ^ k ≤ (2 + 3 ^ k) * L ^ k := by
            have hN2p : (N₂ : ℝ) ^ k ≤ 3 ^ k * L ^ k := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg N₂) hN2_le k
            nlinarith
          have h2 : (2 + (3 : ℝ) ^ k) * 3 ^ k ≤ 18 ^ k := by
            have h23 : (2 : ℝ) + 3 ^ k ≤ 2 * 3 ^ k := by
              have : (3 : ℝ) ≤ 3 ^ k := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk_ge1
              linarith
            calc (2 + (3 : ℝ) ^ k) * 3 ^ k ≤ (2 * 3 ^ k) * 3 ^ k := mul_le_mul_of_nonneg_right h23 (by positivity)
              _ = 2 * 9 ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
              _ ≤ 2 ^ k * 9 ^ k := mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_ge1) (by positivity)
              _ = 18 ^ k := by rw [← mul_pow]; norm_num
          calc (T + 1 + (N₂ : ℝ) ^ k) * (3 / L) ^ k
              ≤ ((2 + 3 ^ k) * L ^ k) * (3 ^ k / L ^ k) := by rw [div_pow]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (2 + 3 ^ k) * 3 ^ k := by field_simp [(pow_pos hL_pos k).ne']
            _ ≤ 18 ^ k := h2
        have hLk_alpha : L ^ (2 * α * (k : ℝ)) ≤ (3 * (Q : ℝ) * X) ^ (2 * α) := by
          have h1 := Real.rpow_le_rpow (by positivity) hLk_le (show 0 ≤ 2 * α by positivity)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le] at h1
          simpa [mul_comm] using h1
        have hVpos : 0 < (L ^ (-α)) ^ (2 * k) := pow_pos (Real.rpow_pos_of_pos hL_pos _) _
        rw [← le_div_iff₀ hVpos, div_eq_mul_inv, hV_inv] at hlv_r
        refine hlv_r.trans ?_
        have h1 : C_MV * (T + 1 + (N₂ : ℝ) ^ k) * (2 + ((k : ℝ) * Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) *
              (k.factorial : ℝ) * (∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2) ^ k * L ^ (2 * α * (k : ℝ)) ≤
            C_MV * ((T + 1 + (N₂ : ℝ) ^ k) * (3 / L) ^ k) * (2 + ((kmax : ℝ) * 2) ^ 2) *
              (kmax.factorial : ℝ) * (3 * (Q : ℝ) * X) ^ (2 * α) := by
          have hsp := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum_sq k
          have hlog_sq : 2 + ((k : ℝ) * Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2 ≤ 2 + ((kmax : ℝ) * 2) ^ 2 := by
            have hge1 : (1 : ℝ) ≤ (N₂ : ℝ) / (N₁ : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hN1_le_N2)
            have hk_r : (k : ℝ) ≤ (kmax : ℝ) := by exact_mod_cast hk_le
            have hmul : (k : ℝ) * Real.log ((N₂ : ℝ) / (N₁ : ℝ)) ≤ (kmax : ℝ) * 2 :=
              mul_le_mul hk_r hlog_N (Real.log_nonneg hge1) (Nat.cast_nonneg kmax)
            have := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hge1)) hmul 2
            linarith
          have hfac : (k.factorial : ℝ) ≤ (kmax.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hk_le
          calc C_MV * (T + 1 + (N₂ : ℝ) ^ k) * (2 + ((k : ℝ) * Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) *
                (k.factorial : ℝ) * (∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2) ^ k * L ^ (2 * α * (k : ℝ))
              = C_MV * ((T + 1 + (N₂ : ℝ) ^ k) * (∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2) ^ k) *
                (2 + ((k : ℝ) * Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) * (k.factorial : ℝ) * L ^ (2 * α * (k : ℝ)) := by ring
            _ ≤ C_MV * ((T + 1 + (N₂ : ℝ) ^ k) * (3 / L) ^ k) * (2 + ((kmax : ℝ) * 2) ^ 2) *
                (kmax.factorial : ℝ) * (3 * (Q : ℝ) * X) ^ (2 * α) := by gcongr
        refine h1.trans ?_
        have h18 : (18 : ℝ) ^ k ≤ (18 : ℝ) ^ kmax := pow_le_pow_right₀ (by norm_num) hk_le
        calc C_MV * ((T + 1 + (N₂ : ℝ) ^ k) * (3 / L) ^ k) * (2 + ((kmax : ℝ) * 2) ^ 2) *
              (kmax.factorial : ℝ) * (3 * (Q : ℝ) * X) ^ (2 * α)
            ≤ C_MV * (18 : ℝ) ^ k * (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * (3 * (Q : ℝ) * X) ^ (2 * α) := by gcongr
          _ ≤ C_MV * (18 : ℝ) ^ kmax * (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * (3 * (Q : ℝ) * X) ^ (2 * α) := by gcongr
          _ = _ := by ring
      · have hemp' : primeBucket P Q Δ r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        have hzero : ∀ t : ℝ, primeBucketPoly χ P Q Δ r t = 0 := fun t => by unfold primeBucketPoly; rw [hemp']; simp
        have hfilt : 𝒯_r = ∅ := Finset.filter_eq_empty_iff.mpr fun t _ => by
          rw [hzero t, norm_zero]; exact not_lt.mpr (Real.rpow_pos_of_pos hL_pos _).le
        rw [hfilt, Finset.card_empty, Nat.cast_zero]; positivity
    calc (𝒯.card : ℝ)
        ≤ (((Finset.range R).biUnion (fun r => 𝒯.filter (fun t => (bucketLeft P Δ r) ^ (-α) < ‖primeBucketPoly χ P Q Δ r t‖))).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hcov)
      _ ≤ ∑ r ∈ Finset.range R, ((𝒯.filter (fun t => (bucketLeft P Δ r) ^ (-α) < ‖primeBucketPoly χ P Q Δ r t‖)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range R, (C_MV * ((3 * (Q : ℝ) * X) ^ (2 * α)) * (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * (18 : ℝ) ^ kmax) :=
          Finset.sum_le_sum hper_r
      _ = C_MV * U_bd := by dsimp only [U_bd]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Step 2: Uniform cofactor bound + `halasz_primes_rh` summed over `r < R`
  have hcof_all : ∀ r ∈ Finset.range R, ∀ t ∈ 𝒯, ‖cofactorBucketPoly χ P Q D X Δ r t‖ ≤ E_cof := fun r hr t ht => by
    have hL_le3Q : bucketLeft P Δ r ≤ 3 * (Q : ℝ) := bucketLeft_le_three_mul (by omega) hPQ hΔ (Finset.mem_range.mp hr)
    have hL_pos : 0 < bucketLeft P Δ r := by unfold bucketLeft; positivity
    have hM_ge_base : X / (3 * (Q : ℝ)) ≤ X / bucketLeft P Δ r := div_le_div_of_nonneg_left hX_pos.le hL_pos hL_le3Q
    have hM_ge16Q : 16 * (Q : ℝ) ^ (D - 1) ≤ X / bucketLeft P Δ r := by
      have : 16 * (Q : ℝ) ^ (D - 1) ≤ X / (3 * (Q : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have ht_le : |t| ≤ (X / bucketLeft P Δ r / (Q : ℝ) ^ (D - 1)) ^ 2 := by
      have h1 : X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D - 1) ≤ X / bucketLeft P Δ r / (Q : ℝ) ^ (D - 1) :=
        div_le_div_of_nonneg_right hM_ge_base (by positivity)
      exact (h𝒯_bd t ht).trans (hT_cof.trans (pow_le_pow_left₀ (by positivity) h1 2))
    have hbd := hcof P Q D Δ r X t (by omega) hPQ hD hΔ hX hM_ge16Q ht_le
    refine hbd.trans ?_
    dsimp only [E_cof]
    have hbase_ge16 : 16 ≤ X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D - 1) := by
      rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]; linarith
    have hlog_mono : (Real.log (X / bucketLeft P Δ r / (Q : ℝ) ^ (D - 1))) ^ (-c_h) ≤
        (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D - 1))) ^ (-c_h) := by
      have h1 : X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D - 1) ≤ X / bucketLeft P Δ r / (Q : ℝ) ^ (D - 1) :=
        div_le_div_of_nonneg_right hM_ge_base (by positivity)
      have hlp : 0 < Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D - 1)) := Real.log_pos (by linarith)
      rw [Real.rpow_neg (Real.log_pos (by linarith)).le, Real.rpow_neg hlp.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlp c_h)
        (Real.rpow_le_rpow hlp.le (Real.log_le_log (by linarith) h1) hch_pos.le)
    have hMP_nn : 0 ≤ M_P := Finset.sum_nonneg fun _ _ => by positivity
    gcongr
  have hprime_sum : ∑ r ∈ Finset.range R, ∑ t ∈ 𝒯, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 ≤
      3 * C₁₁ * (C_MV + 1) * (1 / Real.log (P : ℝ)) * M_P *
        (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) := by
    have hper : ∀ r ∈ Finset.range R, ∑ t ∈ 𝒯, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 ≤
        (3 * C₁₁ * (C_MV + 1) * (1 / Real.log (P : ℝ)) * (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ))) *
          ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ) := fun r _ => by
      set L := bucketLeft P Δ r
      have hL_geP : (P : ℝ) ≤ L := by unfold L bucketLeft; exact le_mul_of_one_le_right hP_pos.le (Real.one_le_exp (by positivity))
      have hL_pos : 0 < L := lt_of_lt_of_le hP_pos hL_geP
      by_cases hemp : (primeBucket P Q Δ r).Nonempty
      · set N₁ : ℕ := ⌈L⌉₊
        set N₂ : ℕ := ⌊Real.exp (1 / (Δ : ℝ)) * L⌋₊
        have hN1_ge2 : 2 ≤ N₁ := by
          have : (4 : ℝ) ≤ (N₁ : ℝ) := (by exact_mod_cast hP : (4 : ℝ) ≤ (P : ℝ)).trans (hL_geP.trans (Nat.le_ceil L))
          exact_mod_cast (by linarith : (2 : ℝ) ≤ (N₁ : ℝ))
        have hN1_le_N2 : N₁ ≤ N₂ := by
          obtain ⟨p, hp⟩ := hemp
          have hI := Finset.mem_Icc.mp (primeBucket_subset_Icc (by omega) hp)
          exact hI.1.trans hI.2
        let a : ℕ → ℂ := fun p => (ArithmeticFunction.moebius p : ℂ) * χ p / (p : ℂ)
        have hhal := hhal_p N₁ N₂ hN1_ge2 hN1_le_N2 (primeBucket P Q Δ r)
          (fun p hp => (Finset.mem_filter.mp hp).2.1) (primeBucket_subset_Icc (by omega)) a T hT 𝒯 h𝒯_bd h𝒯_sep
        have hl2 : ∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2 ≤ (1 / L) * ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_geL : L ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.1
          have hμ_le1 : ‖(ArithmeticFunction.moebius p : ℂ)‖ ≤ 1 := by
            by_cases h : Squarefree p
            · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
          dsimp only [a]; rw [norm_div, norm_mul, Complex.norm_natCast, div_pow]
          have hnum : (‖(ArithmeticFunction.moebius p : ℂ)‖ * ‖χ p‖) ^ 2 ≤ 1 := by
            have hle1 : ‖(ArithmeticFunction.moebius p : ℂ)‖ * ‖χ p‖ ≤ 1 :=
              (mul_le_mul hμ_le1 (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans (by norm_num)
            exact (pow_le_pow_left₀ (by positivity) hle1 2).trans (by norm_num)
          calc (‖(ArithmeticFunction.moebius p : ℂ)‖ * ‖χ p‖) ^ 2 / (p : ℝ) ^ 2
              ≤ 1 / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = (1 / (p : ℝ)) * (1 / (p : ℝ)) := by ring
            _ ≤ (1 / L) * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hL_pos hp_geL) (by positivity)
        have hN2_le : (N₂ : ℝ) ≤ 3 * L := by
          have h1 := Nat.floor_le (show 0 ≤ Real.exp (1 / (Δ : ℝ)) * L by positivity)
          have h2 : Real.exp (1 / (Δ : ℝ)) ≤ 3 :=
            (Real.exp_le_exp.mpr (div_le_one_of_le₀ (by exact_mod_cast hΔ) (by positivity))).trans (by linarith [Real.exp_one_lt_d9])
          exact h1.trans (mul_le_mul_of_nonneg_right h2 hL_pos.le)
        have hlogN1 : Real.log (P : ℝ) ≤ Real.log (N₁ : ℝ) := Real.log_le_log hP_pos (hL_geP.trans (Nat.le_ceil L))
        have hN2_34 : (N₂ : ℝ) ^ (3 / 4 : ℝ) / L ≤ 3 / (P : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : (N₂ : ℝ) ^ (3 / 4 : ℝ) ≤ (3 * L) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg N₂) hN2_le (by norm_num)
          have h3 : (3 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 := by
            calc (3 : ℝ) ^ (3 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 3 := Real.rpow_one 3
          have hL4 : L ^ (3 / 4 : ℝ) / L = 1 / L ^ (1 / 4 : ℝ) := by
            rw [div_eq_div_iff hL_pos.ne' (Real.rpow_pos_of_pos hL_pos _).ne', one_mul, ← Real.rpow_add hL_pos]
            norm_num
          calc (N₂ : ℝ) ^ (3 / 4 : ℝ) / L ≤ ((3 : ℝ) ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ)) / L := by
                rw [← Real.mul_rpow (by norm_num) hL_pos.le]; exact div_le_div_of_nonneg_right h1 hL_pos.le
            _ ≤ (3 * L ^ (3 / 4 : ℝ)) / L := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) hL_pos.le
            _ = 3 * (L ^ (3 / 4 : ℝ) / L) := by ring
            _ = 3 / L ^ (1 / 4 : ℝ) := by rw [hL4]; ring
            _ ≤ 3 / (P : ℝ) ^ (1 / 4 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hP_pos _)
                (Real.rpow_le_rpow hP_pos.le hL_geP (by norm_num))
        have hfac : ((N₂ : ℝ) / Real.log (N₁ : ℝ) + (𝒯.card : ℝ) * (N₂ : ℝ) ^ (3 / 4 : ℝ) * Real.log (T + 2) / Real.log (N₁ : ℝ)) * (1 / L) ≤
            3 * (C_MV + 1) * (1 / Real.log (P : ℝ)) * (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) := by
          have h1 : (N₂ : ℝ) / Real.log (N₁ : ℝ) * (1 / L) ≤ 3 / Real.log (P : ℝ) := by
            calc (N₂ : ℝ) / Real.log (N₁ : ℝ) * (1 / L) = ((N₂ : ℝ) / L) / Real.log (N₁ : ℝ) := by ring
              _ ≤ 3 / Real.log (P : ℝ) := div_le_div₀ (by norm_num) ((div_le_iff₀ hL_pos).mpr hN2_le) hlogP_pos hlogN1
          have h2 : (𝒯.card : ℝ) * (N₂ : ℝ) ^ (3 / 4 : ℝ) * Real.log (T + 2) / Real.log (N₁ : ℝ) * (1 / L) ≤
              3 * C_MV * (1 / Real.log (P : ℝ)) * (U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) := by
            have hlogT : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
            calc (𝒯.card : ℝ) * (N₂ : ℝ) ^ (3 / 4 : ℝ) * Real.log (T + 2) / Real.log (N₁ : ℝ) * (1 / L)
                = ((𝒯.card : ℝ) * ((N₂ : ℝ) ^ (3 / 4 : ℝ) / L) * Real.log (T + 2)) / Real.log (N₁ : ℝ) := by ring
              _ ≤ ((C_MV * U_bd) * (3 / (P : ℝ) ^ (1 / 4 : ℝ)) * Real.log (T + 2)) / Real.log (P : ℝ) := by
                  refine div_le_div₀ (by positivity) ?_ hlogP_pos hlogN1
                  gcongr
              _ = _ := by ring
          have hU_nn : 0 ≤ U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ) := by
            have : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith); positivity
          have hrew1 : 3 / Real.log (P : ℝ) = 3 * (1 / Real.log (P : ℝ)) := by ring
          have hrew2 : 3 * (C_MV + 1) * (1 / Real.log (P : ℝ)) * (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) =
              3 * (1 / Real.log (P : ℝ)) + 3 * C_MV * (1 / Real.log (P : ℝ)) +
                3 * C_MV * (1 / Real.log (P : ℝ)) * (U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) +
                3 * (1 / Real.log (P : ℝ)) * (U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) := by ring
          rw [add_mul, hrew2]; nlinarith [show 0 ≤ 3 * C_MV * (1 / Real.log (P : ℝ)) by positivity,
            show 0 ≤ 3 * (1 / Real.log (P : ℝ)) * (U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) by positivity]
        have hlogT_nn : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
        calc ∑ t ∈ 𝒯, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2
            ≤ C₁₁ * ((N₂ : ℝ) / Real.log (N₁ : ℝ) +
                (𝒯.card : ℝ) * (N₂ : ℝ) ^ (3 / 4 : ℝ) * Real.log (T + 2) / Real.log (N₁ : ℝ)) *
                ((1 / L) * ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ)) :=
              hhal.trans (mul_le_mul_of_nonneg_left hl2 (by positivity))
          _ = C₁₁ * (((N₂ : ℝ) / Real.log (N₁ : ℝ) +
                (𝒯.card : ℝ) * (N₂ : ℝ) ^ (3 / 4 : ℝ) * Real.log (T + 2) / Real.log (N₁ : ℝ)) * (1 / L)) *
                ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ) := by ring
          _ ≤ C₁₁ * (3 * (C_MV + 1) * (1 / Real.log (P : ℝ)) * (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ))) *
                ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ) := by gcongr
          _ = _ := by ring
      · have hemp' : primeBucket P Q Δ r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        have hzero : ∀ t : ℝ, primeBucketPoly χ P Q Δ r t = 0 := fun t => by unfold primeBucketPoly; rw [hemp']; simp
        simp_rw [hzero, norm_zero, sq, mul_zero, Finset.sum_const_zero]
        have : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith); positivity
    have hpart := primeBucket_partition (by omega : 2 ≤ P) hPQ hΔ
    have hsum_part : ∑ r ∈ Finset.range R, ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ) = M_P := by
      dsimp only [M_P, R]; rw [← Finset.sum_biUnion hpart.2, hpart.1]
    calc ∑ r ∈ Finset.range R, ∑ t ∈ 𝒯, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2
        ≤ ∑ r ∈ Finset.range R, ((3 * C₁₁ * (C_MV + 1) * (1 / Real.log (P : ℝ)) *
            (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ))) *
            ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hper
      _ = (3 * C₁₁ * (C_MV + 1) * (1 / Real.log (P : ℝ)) * (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ))) *
            ∑ r ∈ Finset.range R, ∑ p ∈ primeBucket P Q Δ r, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [hsum_part]; ring
  -- Step 3: Cauchy–Schwarz over `r < R` and multiply by `E_cof ^ 2`
  have hcs : ∀ t ∈ 𝒯,
      ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 ≤
        (R : ℝ) * E_cof ^ 2 * ∑ r ∈ Finset.range R, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 := fun t ht => by
    have h0 : ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ≤
        ∑ r ∈ Finset.range R, ‖primeBucketPoly χ P Q Δ r t‖ * ‖cofactorBucketPoly χ P Q D X Δ r t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_mul _ _).le)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range R)
      (f := fun r => ‖primeBucketPoly χ P Q Δ r t‖ * ‖cofactorBucketPoly χ P Q D X Δ r t‖)
    rw [Finset.card_range] at h2
    refine (h1.trans h2).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg R)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [mul_pow, mul_comm (E_cof ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hcof_all r hr t ht) 2) (sq_nonneg _)
  calc ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2
      ≤ ∑ t ∈ 𝒯, ((R : ℝ) * E_cof ^ 2 * ∑ r ∈ Finset.range R, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2) := Finset.sum_le_sum hcs
    _ = (R : ℝ) * E_cof ^ 2 * ∑ r ∈ Finset.range R, ∑ t ∈ 𝒯, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (R : ℝ) * E_cof ^ 2 * (3 * C₁₁ * (C_MV + 1) * (1 / Real.log (P : ℝ)) * M_P *
          (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hprime_sum (by positivity)
    _ ≤ 100 * C₁₁ * (C_MV + 1) * ((R : ℝ) / Real.log (P : ℝ)) * M_P * E_cof ^ 2 *
          (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) := by
        have h1 : (R : ℝ) * E_cof ^ 2 * (3 * C₁₁ * (C_MV + 1) * (1 / Real.log (P : ℝ)) * M_P *
            (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ))) =
          3 * C₁₁ * (C_MV + 1) * ((R : ℝ) / Real.log (P : ℝ)) * M_P * E_cof ^ 2 *
            (1 + U_bd * Real.log (T + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) := by ring
        rw [h1]
        have hMP_nn : 0 ≤ M_P := Finset.sum_nonneg fun _ _ => by positivity
        have hlogT : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
        have h3_100 : (3 : ℝ) ≤ 100 := by norm_num
        gcongr

/-- Non-vacuity witness for `T3D_MR_Prop1Part6`. -/
example : ∑ p ∈ primeBucket 2 2 1 0, (1 : ℝ) / (p : ℝ) ≤ 3 :=
  sum_inv_primeBucket_le_three le_rfl le_rfl

end HardGapBarrier1.ShellLowerBound
