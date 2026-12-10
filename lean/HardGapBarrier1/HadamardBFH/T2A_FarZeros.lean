/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import FormalMath.Zeta23.RvM.LocalCount
import FormalMath.Zeta23.RvM.NcountWindow

/-!
# Track 2A — Elementary Far-Zero Hadamard Tail Bound (`T2A_FarZeros`)

Pure-Mathlib far-zero tail bound for `T2A_HadamardShift`:
For `T₀ > 4π`, `t ∈ [T₀, 2 T₀]`, `0 ≤ α`, `0 < δ`, all nontrivial zeros with ordinate
`γ ∉ [T₀ / 2, 3 * T₀]` satisfy `|t - γ| ≥ T₀ / 2` and contribute at most
`C_far * δ * (2 α + δ) * (log T₀ / T₀)` to the Hadamard ratio sum, proved directly from
`Zeta23.RvM.zetaZeroConfig_local_count` and elementary telescoping of `∑_{k ≥ M} log k / k²`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Filter Topology

namespace HardGapBarrier1.HadamardBFH

noncomputable section

/-- Elementary telescoping tail sum: for `M ≥ 5`,
`∑' k : ℕ, Real.log (k + M) / ((k + M : ℝ) ^ 2) ≤ 10 * Real.log M / M`. -/
lemma tsum_log_div_sq_tail {M : ℕ} (hM : 5 ≤ M) :
    Summable (fun k : ℕ => Real.log ((k + M : ℕ) : ℝ) / (((k + M : ℕ) : ℝ) ^ 2)) ∧
    (∑' k : ℕ, Real.log ((k + M : ℕ) : ℝ) / (((k + M : ℕ) : ℝ) ^ 2)) ≤
      10 * Real.log (M : ℝ) / (M : ℝ) := by
  have hM5 : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have hlogM_ge1 : (1 : ℝ) ≤ Real.log (M : ℝ) := by
    rw [Real.le_log_iff_exp_le hM_pos]
    linarith [Real.exp_one_lt_d9]
  have hT1_hasSum : HasSum (fun k : ℕ => 1 / ((k + M : ℝ) - 1) - 1 / (k + M : ℝ)) (1 / ((M : ℝ) - 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((k + M : ℝ) - 1) - 1 / (k + M : ℝ)) =
          1 / ((M : ℝ) - 1) - 1 / ((N : ℝ) + (M : ℝ) - 1) := by
        intro N
        have h := Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + (M : ℝ) - 1)) N
        simpa [Nat.cast_zero, zero_add, add_sub_assoc] using h
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + (M : ℝ) - 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => (N : ℝ) + ((M : ℝ) - 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa only [add_sub_assoc] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
      simpa using tendsto_const_nhds.sub h0
    · intro k
      have hk1 : (0 : ℝ) < (k : ℝ) + (M : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hk1 (by linarith))
  have hT2_hasSum : HasSum (fun k : ℕ => 1 / Real.sqrt ((k + M : ℝ) - 1) - 1 / Real.sqrt (k + M : ℝ))
      (1 / Real.sqrt ((M : ℝ) - 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          (1 / Real.sqrt ((k + M : ℝ) - 1) - 1 / Real.sqrt (k + M : ℝ)) =
          1 / Real.sqrt ((M : ℝ) - 1) - 1 / Real.sqrt ((N : ℝ) + (M : ℝ) - 1) := by
        intro N
        have h := Finset.sum_range_sub' (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + (M : ℝ) - 1)) N
        simpa [Nat.cast_zero, zero_add, add_sub_assoc] using h
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => 1 / Real.sqrt ((N : ℝ) + (M : ℝ) - 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) + ((M : ℝ) - 1))) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [add_sub_assoc] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
      simpa using tendsto_const_nhds.sub h0
    · intro k
      have hk1 : (0 : ℝ) < (k : ℝ) + (M : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk1)
        (Real.sqrt_le_sqrt (by linarith)))
  let dom : ℕ → ℝ := fun k =>
    Real.log (M : ℝ) * (1 / ((k + M : ℝ) - 1) - 1 / (k + M : ℝ)) +
    (4 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt ((k + M : ℝ) - 1) - 1 / Real.sqrt (k + M : ℝ))
  have hdom_hasSum : HasSum dom
      (Real.log (M : ℝ) * (1 / ((M : ℝ) - 1)) +
        (4 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt ((M : ℝ) - 1))) :=
    (hT1_hasSum.mul_left _).add (hT2_hasSum.mul_left _)
  have hle : ∀ k : ℕ, Real.log ((k + M : ℕ) : ℝ) / (((k + M : ℕ) : ℝ) ^ 2) ≤ dom k := by
    intro k
    set x : ℝ := ((k + M : ℕ) : ℝ) with hx_def
    have hx_ge : (M : ℝ) ≤ x := by simp only [hx_def]; exact_mod_cast Nat.le_add_left M k
    have hx_pos : 0 < x := lt_of_lt_of_le hM_pos hx_ge
    have hx1_pos : 0 < x - 1 := by linarith
    have hlog_split : Real.log x ≤ Real.log (M : ℝ) + 2 * Real.sqrt (x / (M : ℝ)) := by
      have hdiv : Real.log x - Real.log (M : ℝ) = Real.log (x / (M : ℝ)) :=
        (Real.log_div hx_pos.ne' hM_pos.ne').symm
      have hsqrt_le : Real.log (x / (M : ℝ)) ≤ 2 * Real.sqrt (x / (M : ℝ)) := by
        have h1 : Real.log (Real.sqrt (x / (M : ℝ))) ≤ Real.sqrt (x / (M : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hx_pos hM_pos))
        rw [Real.log_sqrt (div_pos hx_pos hM_pos).le] at h1
        linarith
      linarith
    have hinv_sq : 1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
      have hsub : 1 / (x - 1) - 1 / x = 1 / ((x - 1) * x) := by
        field_simp [hx1_pos.ne', hx_pos.ne']; ring
      rw [hsub]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hx1_pos hx_pos) (by nlinarith)
    have hinv_32 : Real.sqrt x / x ^ 2 ≤ 2 * (1 / Real.sqrt (x - 1) - 1 / Real.sqrt x) := by
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
      have hsx1 : 0 < Real.sqrt (x - 1) := Real.sqrt_pos.mpr hx1_pos
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
      have hsqx1 : Real.sqrt (x - 1) ^ 2 = x - 1 := Real.sq_sqrt hx1_pos.le
      have hdiff : Real.sqrt x - Real.sqrt (x - 1) = 1 / (Real.sqrt x + Real.sqrt (x - 1)) := by
        rw [eq_div_iff (by positivity)]
        nlinarith [hsqx, hsqx1]
      have htele : 1 / Real.sqrt (x - 1) - 1 / Real.sqrt x =
          1 / (Real.sqrt (x - 1) * Real.sqrt x * (Real.sqrt x + Real.sqrt (x - 1))) := by
        have h1 : 1 / Real.sqrt (x - 1) - 1 / Real.sqrt x =
            (Real.sqrt x - Real.sqrt (x - 1)) / (Real.sqrt (x - 1) * Real.sqrt x) := by
          field_simp [hsx1.ne', hsx.ne']
        rw [h1, hdiff]; field_simp [hsx.ne', hsx1.ne']
      rw [htele]
      have hden_le : Real.sqrt (x - 1) * Real.sqrt x * (Real.sqrt x + Real.sqrt (x - 1)) ≤
          2 * (x * Real.sqrt x) := by
        have hle1 : Real.sqrt (x - 1) ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
        have hle2 : Real.sqrt (x - 1) * Real.sqrt x ≤ x := by
          calc Real.sqrt (x - 1) * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
                mul_le_mul_of_nonneg_right hle1 hsx.le
            _ = x := Real.mul_self_sqrt hx_pos.le
        nlinarith
      have hrew : Real.sqrt x / x ^ 2 = 1 / (x * Real.sqrt x) := by
        rw [div_eq_div_iff (pow_pos hx_pos 2).ne' (by positivity)]
        nlinarith [hsqx]
      rw [hrew]
      have h2 := one_div_le_one_div_of_le (by positivity) hden_le
      calc 1 / (x * Real.sqrt x) = 2 * (1 / (2 * (x * Real.sqrt x))) := by ring
        _ ≤ 2 * (1 / (Real.sqrt (x - 1) * Real.sqrt x * (Real.sqrt x + Real.sqrt (x - 1)))) :=
              mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hcast : ((k : ℝ) + (M : ℝ)) = x := by simp [hx_def]
    dsimp only [dom]
    rw [hcast]
    calc Real.log x / x ^ 2
        ≤ (Real.log (M : ℝ) + 2 * Real.sqrt (x / (M : ℝ))) / x ^ 2 :=
          div_le_div_of_nonneg_right hlog_split (sq_nonneg x)
      _ = Real.log (M : ℝ) * (1 / x ^ 2) + (2 / Real.sqrt (M : ℝ)) * (Real.sqrt x / x ^ 2) := by
          rw [Real.sqrt_div hx_pos.le]; ring
      _ ≤ Real.log (M : ℝ) * (1 / (x - 1) - 1 / x) +
            (2 / Real.sqrt (M : ℝ)) * (2 * (1 / Real.sqrt (x - 1) - 1 / Real.sqrt x)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hinv_sq (by linarith)
          · exact mul_le_mul_of_nonneg_left hinv_32 (by positivity)
      _ = Real.log (M : ℝ) * (1 / (x - 1) - 1 / x) +
            (4 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (x - 1) - 1 / Real.sqrt x) := by ring
  have hnn : ∀ k : ℕ, 0 ≤ Real.log ((k + M : ℕ) : ℝ) / (((k + M : ℕ) : ℝ) ^ 2) := by
    intro k
    have hk : (1 : ℝ) ≤ ((k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + M)
    exact div_nonneg (Real.log_nonneg hk) (sq_nonneg _)
  have hsumm := Summable.of_nonneg_of_le hnn hle hdom_hasSum.summable
  refine ⟨hsumm, ?_⟩
  have hts := hsumm.tsum_le_tsum hle hdom_hasSum.summable
  rw [hdom_hasSum.tsum_eq] at hts
  have h1 : 1 / ((M : ℝ) - 1) ≤ 2 / (M : ℝ) := by
    rw [div_le_div_iff₀ hM1_pos hM_pos]; linarith
  have h2 : 1 / (Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) - 1)) ≤ 2 / (M : ℝ) := by
    have hsq_ge : ((M : ℝ) / 2) ^ 2 ≤ (M : ℝ) * ((M : ℝ) - 1) := by nlinarith
    have hprod_ge : (M : ℝ) / 2 ≤ Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) - 1) := by
      rw [← Real.sqrt_mul hM_pos.le]
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq_ge
    rw [div_le_div_iff₀ (by positivity) hM_pos]
    linarith
  have h3 : 4 * (2 / (M : ℝ)) ≤ 8 * (Real.log (M : ℝ) / (M : ℝ)) := by
    rw [show (4 : ℝ) * (2 / (M : ℝ)) = 8 / (M : ℝ) by ring, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
  calc ∑' k : ℕ, Real.log ((k + M : ℕ) : ℝ) / (((k + M : ℕ) : ℝ) ^ 2)
      ≤ Real.log (M : ℝ) * (1 / ((M : ℝ) - 1)) +
          (4 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt ((M : ℝ) - 1)) := hts
    _ = Real.log (M : ℝ) * (1 / ((M : ℝ) - 1)) +
          4 * (1 / (Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) - 1))) := by ring
    _ ≤ Real.log (M : ℝ) * (2 / (M : ℝ)) + 4 * (2 / (M : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
            (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ ≤ Real.log (M : ℝ) * (2 / (M : ℝ)) + 8 * (Real.log (M : ℝ) / (M : ℝ)) := by linarith
    _ = 10 * Real.log (M : ℝ) / (M : ℝ) := by ring

/-- **Far-Zero Tail Bound:** For `T₀ > 4π`, `t ∈ [T₀, 2 T₀]`, `0 ≤ α`, `0 < δ`,
the contribution of all zeros `γ ∉ [T₀ / 2, 3 * T₀]` to the Hadamard ratio is
`≤ C_far * δ * (2 α + δ) * (log T₀ / T₀)`. -/
theorem far_zeros_log_sum_le :
    ∃ C_far : ℝ, 0 < C_far ∧
      ∀ {T₀ t α δ : ℝ}, 4 * Real.pi < T₀ → T₀ ≤ t → t ≤ 2 * T₀ → 0 ≤ α → 0 < δ →
        Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
          if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then (0 : ℝ)
          else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
            ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
              (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)))) ∧
        (∑' ρ : Zeta23.zetaZeroConfig.carrier,
          if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then (0 : ℝ)
          else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
            ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
              (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)))) ≤
        C_far * (δ * (2 * α + δ)) * (Real.log T₀ / T₀) := by
  classical
  obtain ⟨A₀, hA₀, hcnt⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  refine ⟨135 * A₀, by positivity, fun {T₀ t α δ} hT₀ ht1 ht2 hα hδ => ?_⟩
  have hT₀_gt12 : (12 : ℝ) < T₀ := by linarith [Real.pi_gt_three]
  set M₀ : ℕ := Nat.floor (T₀ / 2) - 1 with hM₀_def
  have hfl_ge : 6 ≤ Nat.floor (T₀ / 2) := Nat.le_floor (by linarith)
  have hM₀_ge5 : 5 ≤ M₀ := by omega
  have hM₀_lt : (M₀ : ℝ) < T₀ / 2 := by
    have h1 : (Nat.floor (T₀ / 2) : ℝ) ≤ T₀ / 2 := Nat.floor_le (by linarith)
    have h2 : (M₀ : ℝ) = (Nat.floor (T₀ / 2) : ℝ) - 1 := by
      rw [hM₀_def, Nat.cast_sub (by omega)]; norm_num
    linarith
  have hM₀_ge_third : T₀ / 3 ≤ (M₀ : ℝ) := by
    have h1 : T₀ / 2 < (Nat.floor (T₀ / 2) : ℝ) + 1 := Nat.lt_floor_add_one (T₀ / 2)
    have h2 : (M₀ : ℝ) = (Nat.floor (T₀ / 2) : ℝ) - 1 := by
      rw [hM₀_def, Nat.cast_sub (by omega)]; norm_num
    linarith
  have hfar_dist : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (ρ : ℂ).im ∉ Set.Icc (T₀ / 2) (3 * T₀) → T₀ / 2 ≤ |t - (ρ : ℂ).im| := by
    intro ρ hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  let f : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then (0 : ℝ)
    else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
        (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)))
  let g : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then (0 : ℝ)
    else (Zeta23.zeroMult (ρ : ℂ) : ℝ) / (t - (ρ : ℂ).im) ^ 2
  have hf_nn : ∀ ρ, 0 ≤ f ρ := by
    intro ρ; dsimp only [f]
    split_ifs with hmem
    · exact le_rfl
    · have hd_pos : 0 < |t - (ρ : ℂ).im| := lt_of_lt_of_le (by linarith) (hfar_dist ρ hmem)
      have hsq_t : 0 < (t - (ρ : ℂ).im) ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hd_pos
      have hsq : 0 < α ^ 2 + (t - (ρ : ℂ).im) ^ 2 := by linarith [sq_nonneg α]
      have hge1 : 1 ≤ ((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
        rw [one_le_div hsq]; nlinarith
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg hge1))
  have hg_nn : ∀ ρ, 0 ≤ g ρ := by
    intro ρ; dsimp only [g]; split_ifs <;> positivity
  have hf_le_g : ∀ ρ, f ρ ≤ (δ * (2 * α + δ) / 2) * g ρ := by
    intro ρ; dsimp only [f, g]
    split_ifs with hmem
    · simp
    · have hd_pos : 0 < |t - (ρ : ℂ).im| := lt_of_lt_of_le (by linarith) (hfar_dist ρ hmem)
      have hsq_t : 0 < (t - (ρ : ℂ).im) ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hd_pos
      have hsq : 0 < α ^ 2 + (t - (ρ : ℂ).im) ^ 2 := by linarith [sq_nonneg α]
      have hratio : ((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2) =
          1 + δ * (2 * α + δ) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
        field_simp [hsq.ne']; ring
      have hlog : Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)) ≤
          δ * (2 * α + δ) / (t - (ρ : ℂ).im) ^ 2 := by
        rw [hratio]
        have h1 := Real.log_le_sub_one_of_pos
          (by positivity : (0 : ℝ) < 1 + δ * (2 * α + δ) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2))
        have h2 : δ * (2 * α + δ) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2) ≤
            δ * (2 * α + δ) / (t - (ρ : ℂ).im) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hsq_t (by linarith [sq_nonneg α])
        linarith
      calc (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
            ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
              (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)))
          ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
              ((1 / 2 : ℝ) * (δ * (2 * α + δ) / (t - (ρ : ℂ).im) ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); linarith
        _ = (δ * (2 * α + δ) / 2) * ((Zeta23.zeroMult (ρ : ℂ) : ℝ) / (t - (ρ : ℂ).im) ^ 2) := by ring
  have htail := tsum_log_div_sq_tail hM₀_ge5
  have hfin_bound : ∀ S : Finset Zeta23.zetaZeroConfig.carrier,
      ∑ ρ ∈ S, g ρ ≤ 270 * A₀ * (Real.log T₀ / T₀) := by
    intro S
    let ceilFn : Zeta23.zetaZeroConfig.carrier → ℕ := fun ρ => Nat.ceil |t - (ρ : ℂ).im|
    set K : ℕ := S.sup ceilFn + 2
    let idx : Zeta23.zetaZeroConfig.carrier → ℕ := fun ρ => Nat.floor |t - (ρ : ℂ).im| - M₀
    have hdecomp : ∑ ρ ∈ S, g ρ =
        ∑ k ∈ Finset.range K, ∑ ρ ∈ S.filter (fun ρ => idx ρ = k), g ρ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.range K)]
      intro ρ hρ
      rw [Finset.mem_range]
      dsimp only [idx]
      have hle1 : Nat.floor |t - (ρ : ℂ).im| ≤ ceilFn ρ := Nat.floor_le_ceil _
      have hle2 : ceilFn ρ ≤ S.sup ceilFn := Finset.le_sup (f := ceilFn) hρ
      omega
    have hshell : ∀ k ∈ Finset.range K,
        ∑ ρ ∈ S.filter (fun ρ => idx ρ = k), g ρ ≤
          9 * A₀ * (Real.log ((k + M₀ : ℕ) : ℝ) / (((k + M₀ : ℕ) : ℝ) ^ 2)) := by
      intro k _
      set n : ℕ := k + M₀
      have hn5 : 5 ≤ n := by omega
      have hn_ge5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      let Fk : Finset Zeta23.zetaZeroConfig.carrier :=
        (S.filter (fun ρ => idx ρ = k)).filter
          (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im ∉ Set.Icc (T₀ / 2) (3 * T₀))
      have hsum_Fk : ∑ ρ ∈ S.filter (fun ρ => idx ρ = k), g ρ =
          ∑ ρ ∈ Fk, (Zeta23.zeroMult (ρ : ℂ) : ℝ) / (t - (ρ : ℂ).im) ^ 2 := by
        dsimp only [Fk]
        rw [Finset.sum_filter (s := S.filter (fun ρ => idx ρ = k))]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        dsimp only [g]; split_ifs <;> rfl
      rw [hsum_Fk]
      have hfl_eq : ∀ ρ ∈ Fk, (n : ℝ) ≤ |t - (ρ : ℂ).im| ∧ |t - (ρ : ℂ).im| < (n : ℝ) + 1 := by
        intro ρ hρ
        have hmem1 := Finset.mem_filter.mp hρ
        have hmem2 := Finset.mem_filter.mp hmem1.1
        have hd := hfar_dist ρ hmem1.2
        have hfl_ge' : M₀ ≤ Nat.floor |t - (ρ : ℂ).im| := Nat.le_floor (by linarith)
        have hfe : Nat.floor |t - (ρ : ℂ).im| = n := by
          have : Nat.floor |t - (ρ : ℂ).im| - M₀ = k := hmem2.2
          omega
        refine ⟨?_, ?_⟩
        · rw [← hfe]; exact Nat.floor_le (abs_nonneg _)
        · rw [← hfe]; exact Nat.lt_floor_add_one _
      have hstep1 : ∑ ρ ∈ Fk, (Zeta23.zeroMult (ρ : ℂ) : ℝ) / (t - (ρ : ℂ).im) ^ 2 ≤
          (∑ ρ ∈ Fk, (Zeta23.zeroMult (ρ : ℂ) : ℝ)) / ((n : ℝ) ^ 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have hsq_le : (n : ℝ) ^ 2 ≤ (t - (ρ : ℂ).im) ^ 2 := by
          rw [← sq_abs (t - (ρ : ℂ).im)]
          exact pow_le_pow_left₀ hn_pos.le (hfl_eq ρ hρ).1 2
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hn_pos 2) hsq_le
      have hW1 := Zeta23.zetaZeroConfig.window_finite (t + (n : ℝ) - 1) (t + (n : ℝ))
      have hW2 := Zeta23.zetaZeroConfig.window_finite (t + (n : ℝ)) (t + (n : ℝ) + 1)
      have hW3 := Zeta23.zetaZeroConfig.window_finite (t - (n : ℝ) - 1) (t - (n : ℝ))
      have hsub : Fk.image (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ)) ⊆
          hW1.toFinset ∪ (hW2.toFinset ∪ hW3.toFinset) := by
        intro z hz
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hlo, hhi⟩ := hfl_eq ρ hρ
        simp only [Finset.mem_union, Set.Finite.mem_toFinset]
        rcases lt_or_ge t (ρ : ℂ).im with hgt | hle
        · have habs : |t - (ρ : ℂ).im| = (ρ : ℂ).im - t := by rw [abs_of_neg (by linarith)]; ring
          rw [habs] at hlo hhi
          rcases eq_or_lt_of_le hlo with heq | hlt
          · exact Or.inl ⟨ρ.2, by linarith, by linarith⟩
          · exact Or.inr (Or.inl ⟨ρ.2, by linarith, by linarith⟩)
        · have habs : |t - (ρ : ℂ).im| = t - (ρ : ℂ).im := abs_of_nonneg (by linarith)
          rw [habs] at hlo hhi
          exact Or.inr (Or.inr ⟨ρ.2, by linarith, by linarith⟩)
      have hsum_mult : ∑ ρ ∈ Fk, (Zeta23.zeroMult (ρ : ℂ) : ℝ) ≤
          (Zeta23.zetaZeroConfig.N (t + (n : ℝ) - 1) (t + (n : ℝ)) : ℝ) +
          (Zeta23.zetaZeroConfig.N (t + (n : ℝ)) (t + (n : ℝ) + 1) : ℝ) +
          (Zeta23.zetaZeroConfig.N (t - (n : ℝ) - 1) (t - (n : ℝ)) : ℝ) := by
        have hinj : ∑ ρ ∈ Fk, (Zeta23.zeroMult (ρ : ℂ) : ℝ) =
            ∑ z ∈ Fk.image (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ)), (Zeta23.zeroMult z : ℝ) :=
          (Finset.sum_image (f := fun z : ℂ => (Zeta23.zeroMult z : ℝ))
            (g := fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ))
            (fun a _ b _ h => Subtype.ext h)).symm
        rw [hinj]
        have hle_u : ∑ z ∈ Fk.image (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ)), (Zeta23.zeroMult z : ℝ) ≤
            ∑ z ∈ hW1.toFinset ∪ (hW2.toFinset ∪ hW3.toFinset), (Zeta23.zeroMult z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
        have hsum_union_le : ∀ A B : Finset ℂ,
            ∑ z ∈ A ∪ B, (Zeta23.zeroMult z : ℝ) ≤
              (∑ z ∈ A, (Zeta23.zeroMult z : ℝ)) + ∑ z ∈ B, (Zeta23.zeroMult z : ℝ) := by
          intro A B
          have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun z : ℂ => (Zeta23.zeroMult z : ℝ))
          have h2 : 0 ≤ ∑ z ∈ A ∩ B, (Zeta23.zeroMult z : ℝ) :=
            Finset.sum_nonneg fun z _ => Nat.cast_nonneg _
          linarith
        have hu1 := hsum_union_le hW1.toFinset (hW2.toFinset ∪ hW3.toFinset)
        have hu2 := hsum_union_le hW2.toFinset hW3.toFinset
        have hN_eq : ∀ (a b : ℝ) (hW : (Zeta23.zetaZeroConfig.window a b).Finite),
            ∑ z ∈ hW.toFinset, (Zeta23.zeroMult z : ℝ) = (Zeta23.zetaZeroConfig.N a b : ℝ) := by
          intro a b hW
          rw [Zeta23.ZeroConfig.N, finsum_mem_eq_finite_toFinset_sum _ hW]; push_cast; rfl
        rw [hN_eq _ _ hW1] at hu1
        rw [hN_eq _ _ hW2, hN_eq _ _ hW3] at hu2
        linarith
      have hlog_bound : ∀ x : ℝ, |x| + 3 ≤ 9 * (n : ℝ) →
          (Zeta23.zetaZeroConfig.N x (x + 1) : ℝ) ≤ 3 * A₀ * Real.log (n : ℝ) := by
        intro x hx
        have h1 := hcnt x
        have h2 : Real.log (|x| + 3) ≤ Real.log (9 * (n : ℝ)) :=
          Real.log_le_log (by linarith [abs_nonneg x]) hx
        have h3 : Real.log (9 * (n : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
          have h9 : (9 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by nlinarith
          have hpow := Real.log_le_log (by positivity) h9
          rw [Real.log_pow] at hpow; push_cast at hpow; exact hpow
        have hA₀_nn : 0 ≤ A₀ := by linarith
        nlinarith
      have ht_le_n : t ≤ 6 * (n : ℝ) := by
        have hM_le_n : (M₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_left M₀ k
        linarith
      have hN1 : (Zeta23.zetaZeroConfig.N (t + (n : ℝ) - 1) (t + (n : ℝ)) : ℝ) ≤ 3 * A₀ * Real.log (n : ℝ) := by
        have := hlog_bound (t + (n : ℝ) - 1) (by rw [abs_of_nonneg (by linarith)]; linarith)
        rwa [show t + (n : ℝ) - 1 + 1 = t + (n : ℝ) by ring] at this
      have hN2 : (Zeta23.zetaZeroConfig.N (t + (n : ℝ)) (t + (n : ℝ) + 1) : ℝ) ≤ 3 * A₀ * Real.log (n : ℝ) :=
        hlog_bound (t + (n : ℝ)) (by rw [abs_of_nonneg (by linarith)]; linarith)
      have hN3 : (Zeta23.zetaZeroConfig.N (t - (n : ℝ) - 1) (t - (n : ℝ)) : ℝ) ≤ 3 * A₀ * Real.log (n : ℝ) := by
        have habs : |t - (n : ℝ) - 1| ≤ t + (n : ℝ) + 1 := by
          rw [abs_le]; constructor <;> linarith
        have := hlog_bound (t - (n : ℝ) - 1) (by linarith)
        rwa [show t - (n : ℝ) - 1 + 1 = t - (n : ℝ) by ring] at this
      calc ∑ ρ ∈ Fk, (Zeta23.zeroMult (ρ : ℂ) : ℝ) / (t - (ρ : ℂ).im) ^ 2
          ≤ (∑ ρ ∈ Fk, (Zeta23.zeroMult (ρ : ℂ) : ℝ)) / ((n : ℝ) ^ 2) := hstep1
        _ ≤ (9 * A₀ * Real.log (n : ℝ)) / ((n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = 9 * A₀ * (Real.log (n : ℝ) / ((n : ℝ) ^ 2)) := by ring
    have hsum_K : ∑ ρ ∈ S, g ρ ≤ 9 * A₀ * ∑ k ∈ Finset.range K,
        Real.log ((k + M₀ : ℕ) : ℝ) / (((k + M₀ : ℕ) : ℝ) ^ 2) := by
      rw [hdecomp, Finset.mul_sum]
      exact Finset.sum_le_sum hshell
    have hpart_le_tsum : ∑ k ∈ Finset.range K, Real.log ((k + M₀ : ℕ) : ℝ) / (((k + M₀ : ℕ) : ℝ) ^ 2) ≤
        ∑' k : ℕ, Real.log ((k + M₀ : ℕ) : ℝ) / (((k + M₀ : ℕ) : ℝ) ^ 2) :=
      htail.1.sum_le_tsum (Finset.range K) fun k _ => by
        have hk : (1 : ℝ) ≤ ((k + M₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + M₀)
        exact div_nonneg (Real.log_nonneg hk) (sq_nonneg _)
    have hlogM_le : Real.log (M₀ : ℝ) ≤ Real.log T₀ :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M₀)) (by linarith)
    have hinvM : 1 / (M₀ : ℝ) ≤ 3 / T₀ := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < M₀)) (by linarith)]; linarith
    have hratio : Real.log (M₀ : ℝ) / (M₀ : ℝ) ≤ 3 * (Real.log T₀ / T₀) := by
      have hlogM_nn : 0 ≤ Real.log (M₀ : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M₀))
      calc Real.log (M₀ : ℝ) / (M₀ : ℝ) = Real.log (M₀ : ℝ) * (1 / (M₀ : ℝ)) := by ring
        _ ≤ Real.log T₀ * (3 / T₀) := mul_le_mul hlogM_le hinvM (by positivity) (by linarith)
        _ = 3 * (Real.log T₀ / T₀) := by ring
    have h9A : 0 ≤ 9 * A₀ := by positivity
    calc ∑ ρ ∈ S, g ρ
        ≤ 9 * A₀ * (10 * Real.log (M₀ : ℝ) / (M₀ : ℝ)) :=
          le_trans hsum_K (mul_le_mul_of_nonneg_left (le_trans hpart_le_tsum htail.2) h9A)
      _ = 90 * A₀ * (Real.log (M₀ : ℝ) / (M₀ : ℝ)) := by ring
      _ ≤ 90 * A₀ * (3 * (Real.log T₀ / T₀)) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 270 * A₀ * (Real.log T₀ / T₀) := by ring
  have hg_summ : Summable g := summable_of_sum_le hg_nn hfin_bound
  have hf_summ : Summable f := Summable.of_nonneg_of_le hf_nn hf_le_g (hg_summ.mul_left _)
  refine ⟨hf_summ, ?_⟩
  have hg_tsum : ∑' ρ, g ρ ≤ 270 * A₀ * (Real.log T₀ / T₀) :=
    hg_summ.tsum_le_of_sum_le hfin_bound
  calc ∑' ρ, f ρ
      ≤ ∑' ρ, (δ * (2 * α + δ) / 2) * g ρ := hf_summ.tsum_le_tsum hf_le_g (hg_summ.mul_left _)
    _ = (δ * (2 * α + δ) / 2) * ∑' ρ, g ρ := tsum_mul_left
    _ ≤ (δ * (2 * α + δ) / 2) * (270 * A₀ * (Real.log T₀ / T₀)) :=
        mul_le_mul_of_nonneg_left hg_tsum (by positivity)
    _ = 135 * A₀ * (δ * (2 * α + δ)) * (Real.log T₀ / T₀) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: telescoping tail sum at `M = 5`. -/
example :
    (∑' k : ℕ, Real.log ((k + 5 : ℕ) : ℝ) / (((k + 5 : ℕ) : ℝ) ^ 2)) ≤
      10 * Real.log (5 : ℝ) / (5 : ℝ) :=
  (tsum_log_div_sq_tail le_rfl).2

end HardGapBarrier1.HadamardBFH
