/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_ParsevalPart2

set_option autoImplicit false

/-!
# Track 3D — Parseval Additive-to-Multiplicative Block Comparison (`T3D_MR_ParsevalPart3`)

Compares the additive short-interval sum `(1/H) ∑_{x < n ≤ x + H} a_n` to the logarithmic
boxcar sum `∑_{n ∈ (X, 4X]} (a_n / n) * boxInd δ (log n - log x)` on a sub-block `[X_m, X_m + X/M]`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- Elementary exponential upper bound `exp δ ≤ 1 + δ + 2 * δ ^ 2` for `0 ≤ δ ≤ 1 / 2`. -/
lemma exp_le_one_add_add_two_sq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    Real.exp δ ≤ 1 + δ + 2 * δ ^ 2 := by
  have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have h2 : Real.exp δ ≤ (1 - δ)⁻¹ := by
    rw [← inv_inv (Real.exp δ), ← Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : (1 - δ)⁻¹ ≤ 1 + δ + 2 * δ ^ 2 := by
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    have h4 : 1 ≤ (1 - δ) * (1 + δ + 2 * δ ^ 2) := by
      have : (1 - δ) * (1 + δ + 2 * δ ^ 2) - 1 = δ ^ 2 * (1 - 2 * δ) := by ring
      nlinarith [sq_nonneg δ]
    exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr (by linarith)
  exact h2.trans h3

/-- Pointwise comparison between the additive short sum `(1/H) ∑_{x < n ≤ x + H} a_n` and the
logarithmic boxcar sum `∑_{n ∈ (X, 4X]} (a_n / n) * boxInd δ (log n - log x)` on `[X_m, X_m + X/M]`. -/
lemma additive_to_mult_block_err {X H X_m x : ℝ} {M : ℕ} (a : ℕ → ℂ)
    (hX : 16 ≤ X) (hH : 4 ≤ H) (hHX : 16 * H ≤ X) (hM : 1 ≤ M)
    (hXm_lo : X ≤ X_m) (hXm_hi : X_m + X / (M : ℝ) ≤ 2 * X)
    (hx_lo : X_m ≤ x) (hx_hi : x ≤ X_m + X / (M : ℝ))
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1) :
    let δ : ℝ := H / X_m
    ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n -
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (a n / (n : ℂ)) * (boxInd δ (Real.log (n : ℝ) - Real.log x) : ℂ)‖ ≤
      4 / (M : ℝ) + 16 * H / X + 1 / H := by
  intro δ
  have hX_pos : 0 < X := by linarith
  have hH_pos : 0 < H := by linarith
  have hXm_pos : 0 < X_m := by linarith
  have hx_pos : 0 < x := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hδ_pos : 0 < δ := div_pos hH_pos hXm_pos
  have hδ_le : δ ≤ 1 / 16 := by
    dsimp only [δ]; rw [div_le_iff₀ hXm_pos]; linarith
  have hexp_le : Real.exp δ ≤ 1 + δ + 2 * δ ^ 2 := exp_le_one_add_add_two_sq hδ_pos.le (by linarith)
  have h1_le_exp : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have hxH_le_xexp : x + H ≤ x * Real.exp δ := by
    have h1 : H ≤ x * δ := by dsimp only [δ]; rw [mul_div_assoc', le_div_iff₀ hXm_pos]; nlinarith
    nlinarith
  have hxexp_le_4X : x * Real.exp δ ≤ 4 * X := by
    have h2 : Real.exp δ ≤ 2 := by nlinarith
    nlinarith
  -- Step 1: Identify the boxcar sum as `(1/δ) ∑_{n ∈ Ioc ⌊x⌋₊ ⌊x * exp δ⌋₊} a_n / n`
  have hbox_eq : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (a n / (n : ℂ)) * (boxInd δ (Real.log (n : ℝ) - Real.log x) : ℂ) =
      ((1 / δ : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊, (a n / (n : ℂ)) := by
    have hsub : Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊ ⊆ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊ := fun n hn => by
      have hI := Finset.mem_Ioc.mp hn
      have h1 : ⌊X⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
      have h2 : ⌊x * Real.exp δ⌋₊ ≤ ⌊4 * X⌋₊ := Nat.floor_mono hxexp_le_4X
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    rw [Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hI := Finset.mem_Ioc.mp hn
      have hn_gt : x < (n : ℝ) := Nat.lt_of_floor_lt hI.1
      have hn_le : (n : ℝ) ≤ x * Real.exp δ := (Nat.cast_le.mpr hI.2).trans (Nat.floor_le (by positivity))
      have hlog_gt : 0 < Real.log (n : ℝ) - Real.log x := sub_pos.mpr (Real.log_lt_log hx_pos hn_gt)
      have hlog_le : Real.log (n : ℝ) - Real.log x ≤ δ := by
        have h1 := Real.log_le_log (by linarith) hn_le
        rw [Real.log_mul hx_pos.ne' (Real.exp_pos δ).ne', Real.log_exp] at h1; linarith
      unfold boxInd; rw [ite_eq_left_iff.mpr fun h => (h ⟨hlog_gt, hlog_le⟩).elim]; ring
    · intro n hn hnot
      have hI := Finset.mem_Ioc.mp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by have := Nat.lt_of_floor_lt hI.1; linarith
      have hcond : ¬ (0 < Real.log (n : ℝ) - Real.log x ∧ Real.log (n : ℝ) - Real.log x ≤ δ) := by
        rintro ⟨h1, h2⟩
        apply hnot; refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
        · have hgt : x < (n : ℝ) := (Real.log_lt_log_iff hx_pos hn_pos).mp (by linarith)
          exact (Nat.floor_lt hx_pos.le).mpr hgt
        · have hle : (n : ℝ) ≤ x * Real.exp δ := by
            have h3 : Real.log (n : ℝ) ≤ Real.log (x * Real.exp δ) := by
              rw [Real.log_mul hx_pos.ne' (Real.exp_pos δ).ne', Real.log_exp]; linarith
            exact (Real.log_le_log_iff hn_pos (by positivity)).mp h3
          exact Nat.le_floor hle
      unfold boxInd; rw [ite_eq_right_iff.mpr fun h => (hcond h).elim]; simp
  rw [hbox_eq]
  -- Step 2: Split via intermediate `(1/H) ∑_{n ∈ Ioc ⌊x⌋₊ ⌊x * exp δ⌋₊} a_n`
  let S1 : ℂ := ((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n
  let S2 : ℂ := ((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊, a n
  let S3 : ℂ := ((1 / δ : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊, (a n / (n : ℂ))
  have htri : ‖S1 - S3‖ ≤ ‖S1 - S2‖ + ‖S2 - S3‖ := by
    have : S1 - S3 = (S1 - S2) + (S2 - S3) := by ring
    rw [this]; exact norm_add_le _ _
  have h12 : ‖S1 - S2‖ ≤ 1 / (M : ℝ) + 4 * H / X + 1 / H := by
    have hfl_le : ⌊x + H⌋₊ ≤ ⌊x * Real.exp δ⌋₊ := Nat.floor_mono hxH_le_xexp
    have hfl_x : ⌊x⌋₊ ≤ ⌊x + H⌋₊ := Nat.floor_mono (by linarith)
    have hdiff_set : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊, a n - ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n =
        ∑ n ∈ Finset.Ioc ⌊x + H⌋₊ ⌊x * Real.exp δ⌋₊, a n := by
      have hun : Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊ ∪ Finset.Ioc ⌊x + H⌋₊ ⌊x * Real.exp δ⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊ := by
        ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊) (Finset.Ioc ⌊x + H⌋₊ ⌊x * Real.exp δ⌋₊) :=
        Finset.disjoint_left.mpr fun n h1 h2 => by have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [← hun, Finset.sum_union hdisj]; ring
    have hS12 : ‖S1 - S2‖ = (1 / H) * ‖∑ n ∈ Finset.Ioc ⌊x + H⌋₊ ⌊x * Real.exp δ⌋₊, a n‖ := by
      dsimp only [S1, S2]
      rw [show ((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n -
          ((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊, a n =
        -(((1 / H : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊, a n -
          ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n)) by ring,
        norm_neg, hdiff_set, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hS12]
    have hcard : ((Finset.Ioc ⌊x + H⌋₊ ⌊x * Real.exp δ⌋₊).card : ℝ) ≤ H / (M : ℝ) + 4 * H ^ 2 / X + 1 := by
      rw [Nat.card_Ioc, Nat.cast_sub hfl_le]
      have h1 := Nat.floor_le (show 0 ≤ x * Real.exp δ by positivity)
      have h2 := Nat.lt_floor_add_one (x + H)
      have hgap : x * Real.exp δ - (x + H) ≤ H / (M : ℝ) + 4 * H ^ 2 / X := by
        have hstep1 : x * Real.exp δ - (x + H) ≤ (x - X_m) * δ + 2 * x * δ ^ 2 := by
          have hXmδ : X_m * δ = H := mul_div_cancel₀ H hXm_pos.ne'
          nlinarith
        have hstep2 : (x - X_m) * δ ≤ H / (M : ℝ) := by
          have : (x - X_m) * δ ≤ (X / (M : ℝ)) * (H / X_m) :=
            mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
          have hdiv : (X / (M : ℝ)) * (H / X_m) ≤ H / (M : ℝ) := by
            rw [show (X / (M : ℝ)) * (H / X_m) = (H / (M : ℝ)) * (X / X_m) by ring]
            exact mul_le_of_le_one_right (by positivity) ((div_le_one hXm_pos).mpr hXm_lo)
          linarith
        have hstep3 : 2 * x * δ ^ 2 ≤ 4 * H ^ 2 / X := by
          have hδ_le_HX : δ ≤ H / X := div_le_div_of_nonneg_left hH_pos.le hX_pos hXm_lo
          have hδ2 : δ ^ 2 ≤ (H / X) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le_HX 2
          calc 2 * x * δ ^ 2 ≤ 2 * (2 * X) * (H / X) ^ 2 :=
                mul_le_mul (by linarith) hδ2 (sq_nonneg _) (by positivity)
            _ = 4 * H ^ 2 / X := by field_simp [hX_pos.ne']; ring
        linarith
      linarith
    have hsum_bd : ‖∑ n ∈ Finset.Ioc ⌊x + H⌋₊ ⌊x * Real.exp δ⌋₊, a n‖ ≤ ((Finset.Ioc ⌊x + H⌋₊ ⌊x * Real.exp δ⌋₊).card : ℝ) := by
      calc ‖∑ n ∈ Finset.Ioc ⌊x + H⌋₊ ⌊x * Real.exp δ⌋₊, a n‖
          ≤ ∑ n ∈ Finset.Ioc ⌊x + H⌋₊ ⌊x * Real.exp δ⌋₊, ‖a n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ioc ⌊x + H⌋₊ ⌊x * Real.exp δ⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => ha n
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    calc (1 / H) * ‖∑ n ∈ Finset.Ioc ⌊x + H⌋₊ ⌊x * Real.exp δ⌋₊, a n‖
        ≤ (1 / H) * (H / (M : ℝ) + 4 * H ^ 2 / X + 1) := mul_le_mul_of_nonneg_left (hsum_bd.trans hcard) (by positivity)
      _ = 1 / (M : ℝ) + 4 * H / X + 1 / H := by field_simp [hH_pos.ne', hX_pos.ne', hM_pos.ne']
  have h23 : ‖S2 - S3‖ ≤ 3 / (M : ℝ) + 12 * H / X := by
    have hdiff : S2 - S3 = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊,
        a n * (((1 / H - 1 / (δ * (n : ℝ)) : ℝ) : ℂ)) := by
      dsimp only [S2, S3]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast; ring
    rw [hdiff]
    have hterm : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊,
        ‖a n * (((1 / H - 1 / (δ * (n : ℝ)) : ℝ) : ℂ))‖ ≤ (1 / H) * (1 / (M : ℝ) + 4 * H / X) := fun n hn => by
      have hI := Finset.mem_Ioc.mp hn
      have hn_gt : x < (n : ℝ) := Nat.lt_of_floor_lt hI.1
      have hn_le : (n : ℝ) ≤ x * Real.exp δ := (Nat.cast_le.mpr hI.2).trans (Nat.floor_le (by positivity))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have h1H : 1 / H = 1 / (δ * X_m) := by dsimp only [δ]; field_simp [hH_pos.ne', hXm_pos.ne']
      have hsub_nn : 0 ≤ 1 / H - 1 / (δ * (n : ℝ)) := by
        rw [h1H]; exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le))
      have hsub_le : 1 / H - 1 / (δ * (n : ℝ)) ≤ (1 / H) * (1 / (M : ℝ) + 4 * H / X) := by
        rw [h1H]
        have hrew : 1 / (δ * X_m) - 1 / (δ * (n : ℝ)) = (1 / (δ * X_m)) * (((n : ℝ) - X_m) / (n : ℝ)) := by
          field_simp [hδ_pos.ne', hXm_pos.ne', hn_pos.ne']
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hnum : (n : ℝ) - X_m ≤ X / (M : ℝ) + 4 * X * δ := by
          have : x * Real.exp δ - X_m ≤ (x - X_m) + x * (δ + 2 * δ ^ 2) := by nlinarith
          have h2 : x * (δ + 2 * δ ^ 2) ≤ 4 * X * δ := by nlinarith
          linarith
        have hδ_le_HX : δ ≤ H / X := div_le_div_of_nonneg_left hH_pos.le hX_pos hXm_lo
        calc ((n : ℝ) - X_m) / (n : ℝ) ≤ (X / (M : ℝ) + 4 * X * δ) / X :=
              div_le_div₀ (by positivity) hnum hX_pos (by linarith)
          _ = 1 / (M : ℝ) + 4 * δ := by field_simp [hX_pos.ne', hM_pos.ne']
          _ ≤ 1 / (M : ℝ) + 4 * H / X := by
              have h4δ : 4 * δ ≤ 4 * H / X := by
                have := mul_le_mul_of_nonneg_left hδ_le_HX (by norm_num : (0 : ℝ) ≤ 4)
                linarith [show 4 * (H / X) = 4 * H / X by ring]
              linarith only [h4δ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsub_nn]
      calc ‖a n‖ * (1 / H - 1 / (δ * (n : ℝ))) ≤ 1 * (1 / H - 1 / (δ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (ha n) hsub_nn
        _ ≤ (1 / H) * (1 / (M : ℝ) + 4 * H / X) := by linarith
    have hcard : ((Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊).card : ℝ) ≤ 3 * H := by
      rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
      have h1 := Nat.floor_le (show 0 ≤ x * Real.exp δ by positivity)
      have h2 := Nat.lt_floor_add_one x
      have hgap : x * Real.exp δ - x ≤ (5 / 2 : ℝ) * H := by
        have h3 : x * (Real.exp δ - 1) ≤ (2 * X_m) * (δ + 2 * δ ^ 2) := by nlinarith
        have h4 : X_m * δ = H := mul_div_cancel₀ H hXm_pos.ne'
        have h5 : (2 * X_m) * (δ + 2 * δ ^ 2) = 2 * H + 4 * H * δ := by rw [← h4]; ring
        nlinarith
      linarith
    calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊, a n * (((1 / H - 1 / (δ * (n : ℝ)) : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊, ‖a n * (((1 / H - 1 / (δ * (n : ℝ)) : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊, ((1 / H) * (1 / (M : ℝ) + 4 * H / X)) := Finset.sum_le_sum hterm
      _ = ((Finset.Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊).card : ℝ) * ((1 / H) * (1 / (M : ℝ) + 4 * H / X)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * H) * ((1 / H) * (1 / (M : ℝ) + 4 * H / X)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 / (M : ℝ) + 12 * H / X := by field_simp [hH_pos.ne', hX_pos.ne', hM_pos.ne']; ring
  change ‖S1 - S3‖ ≤ 4 / (M : ℝ) + 16 * H / X + 1 / H
  have hsum : 1 / (M : ℝ) + 4 * H / X + 1 / H + (3 / (M : ℝ) + 12 * H / X) = 4 / (M : ℝ) + 16 * H / X + 1 / H := by ring
  linarith only [htri, h12, h23, hsum]

/-- Non-vacuity witness for `T3D_MR_ParsevalPart3`. -/
example : Real.exp (1 / 4 : ℝ) ≤ 1 + (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2 :=
  exp_le_one_add_add_two_sq (by norm_num) (by norm_num)

end HardGapBarrier1.ShellLowerBound
