/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_EntropyDecrementPart5
import HardGapBarrier1.ShellLowerBound.T3D_MatomakiRadziwill

set_option autoImplicit false

/-!
# Track 3D — Tao 2015 Logarithmic Two-Point Chowla for `μ` under RH (`T3D_EntropyDecrement`)

Assembles:
- `exists_dyadic_prime_sum_ge` (`Part2a`),
- `tao15_prop26_prime_avg_mu` (`Part2b`),
- `tao15_lemma32_entropy_decrement` (`Part3b`),
- `tao15_decouple_mu` (`Part4`),
- `tao15_circle_method_bound` (`Part5`),
- `mrt_log_short_interval_mu` (`T3D_MatomakiRadziwill`),

to prove `tao15_log_chowla_mu_rh`: for every shift `r ≥ 1` and `ε > 0`, under `RiemannHypothesis`,
`|logChowlaSum (X / ω) X r / Real.log ω| ≤ ε` for all sufficiently large `ω` and `X ≥ X₀(ω)`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real ArithmeticFunction OpenAI.PrimeGaps

/-- Elementary bound `Real.sqrt x / 2 ≤ x / Real.log x` for all `x ≥ 4`. -/
private lemma sqrt_div_two_le_div_log {x : ℝ} (hx : 4 ≤ x) :
    Real.sqrt x / 2 ≤ x / Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 := Real.log_le_sub_one_of_pos hsq_pos
    rw [Real.log_sqrt hx_pos.le] at h1; linarith
  rw [div_le_div_iff₀ (by norm_num) hlog_pos]
  calc Real.sqrt x * Real.log x ≤ Real.sqrt x * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlog_le hsq_pos.le
    _ = 2 * (Real.sqrt x) ^ 2 := by ring
    _ = 2 * x := by rw [Real.sq_sqrt hx_pos.le]
    _ = x * 2 := by ring

/-- **Tao 2015 Logarithmic Two-Point Chowla for `μ` under RH (`tao15_log_chowla_mu_rh`):**
For every `r ≥ 1` and `ε > 0`, under `RiemannHypothesis`, there exists `ω₀ ≥ 4` such that for
every `ω ≥ ω₀`, there exists `X₀ ≥ 16 * ω` such that for all `X ≥ X₀`,
`|logChowlaSum (X / ω) X r / Real.log ω| ≤ ε`. -/
theorem tao15_log_chowla_mu_rh (hRH : RiemannHypothesis) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∀ ω : ℝ, ω₀ ≤ ω →
        ∃ X₀ : ℝ, 16 * ω ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            |logChowlaSum (X / ω) X r / Real.log ω| ≤ ε := by
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  set τ : ℝ := ε' / 1000
  set η_g : ℝ := ε' / 200000
  set η : ℝ := ε' / 1000
  have hτ_pos : 0 < τ := by positivity
  have hτ_le1 : τ ≤ 1 := by dsimp only [τ]; linarith
  have hηg_pos : 0 < η_g := by positivity
  have hη_pos : 0 < η := by positivity
  set δ₀ : ℝ := min (1 / (8 * (2 : ℝ) ^ 40))
    (min (1 / (4 * (r : ℝ) * (2 : ℝ) ^ 40)) (ε' / (60000 * (r : ℝ) * (2 : ℝ) ^ 40)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ₀_hi : (2 : ℝ) ^ 40 * δ₀ ≤ 1 / 8 := by
    have h := min_le_left (1 / (8 * (2 : ℝ) ^ 40)) (min (1 / (4 * (r : ℝ) * (2 : ℝ) ^ 40)) (ε' / (60000 * (r : ℝ) * (2 : ℝ) ^ 40)))
    calc (2 : ℝ) ^ 40 * δ₀ ≤ (2 : ℝ) ^ 40 * (1 / (8 * (2 : ℝ) ^ 40)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 / 8 := by field_simp [(by positivity : (2 : ℝ) ^ 40 ≠ 0)]
  have hδ₀_r : 2 * ((2 : ℝ) ^ 40 * δ₀) * (r : ℝ) ≤ 1 / 2 := by
    have h : δ₀ ≤ 1 / (4 * (r : ℝ) * (2 : ℝ) ^ 40) := (min_le_right _ _).trans (min_le_left _ _)
    calc 2 * ((2 : ℝ) ^ 40 * δ₀) * (r : ℝ)
        ≤ 2 * ((2 : ℝ) ^ 40 * (1 / (4 * (r : ℝ) * (2 : ℝ) ^ 40))) * (r : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)) hr_pos.le
      _ = 1 / 2 := by field_simp [hr_pos.ne', (by positivity : (2 : ℝ) ^ 40 ≠ 0)]; ring
  have hδ₀_eps : 56 * (r : ℝ) * ((2 : ℝ) ^ 40 * δ₀) ≤ ε' / 1000 := by
    have h : δ₀ ≤ ε' / (60000 * (r : ℝ) * (2 : ℝ) ^ 40) := (min_le_right _ _).trans (min_le_right _ _)
    calc 56 * (r : ℝ) * ((2 : ℝ) ^ 40 * δ₀)
        ≤ 56 * (r : ℝ) * ((2 : ℝ) ^ 40 * (ε' / (60000 * (r : ℝ) * (2 : ℝ) ^ 40))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
      _ = (56 / 60000 : ℝ) * ε' := by field_simp [hr_pos.ne', (by positivity : (2 : ℝ) ^ 40 ≠ 0)]
      _ ≤ ε' / 1000 := by linarith
  set δ_I : ℝ := η_g ^ 2 * τ ^ 2 * δ₀ / 25000
  have hδI_pos : 0 < δ_I := by positivity
  set C_mrt : ℝ := 56 * (256 * 256 ^ 2 * Real.exp 16 * (r : ℝ) / (δ₀ * η ^ 4))
  have hCmrt_pos : 0 < C_mrt := by positivity
  set ε_mrt : ℝ := (ε' / 1000) / (C_mrt + 1)
  have hεmrt_pos : 0 < ε_mrt := by positivity
  obtain ⟨H_mrt, _, hmrt_H⟩ := mrt_log_short_interval_mu hRH ε_mrt hεmrt_pos
  set H₀ : ℕ := max H_mrt (max 16 (max (⌈64 / δ₀⌉₊ + 1) (max (⌈1 / δ₀ ^ 2⌉₊ + 1)
    (max (⌈(2 * (15000 / (τ ^ 2 * δ₀) + 1 / δ_I + 1)) ^ 2⌉₊ + 1) (⌈12000 / (δ₀ * ε')⌉₊ + 1)))))
  have hH₀_mrt : H_mrt ≤ H₀ := le_max_left _ _
  have hH₀_16 : 16 ≤ H₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH₀_64 : 64 / δ₀ ≤ (H₀ : ℝ) := by
    have h1 : ⌈64 / δ₀⌉₊ + 1 ≤ H₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    calc 64 / δ₀ ≤ (⌈64 / δ₀⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : ⌈64 / δ₀⌉₊ ≤ H₀)
  have hH₀_sq : 1 / δ₀ ^ 2 ≤ (H₀ : ℝ) := by
    have h1 : ⌈1 / δ₀ ^ 2⌉₊ + 1 ≤ H₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    calc 1 / δ₀ ^ 2 ≤ (⌈1 / δ₀ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : ⌈1 / δ₀ ^ 2⌉₊ ≤ H₀)
  have hH₀_log : (2 * (15000 / (τ ^ 2 * δ₀) + 1 / δ_I + 1)) ^ 2 ≤ (H₀ : ℝ) := by
    have h1 : ⌈(2 * (15000 / (τ ^ 2 * δ₀) + 1 / δ_I + 1)) ^ 2⌉₊ + 1 ≤ H₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    calc _ ≤ (⌈(2 * (15000 / (τ ^ 2 * δ₀) + 1 / δ_I + 1)) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : ⌈(2 * (15000 / (τ ^ 2 * δ₀) + 1 / δ_I + 1)) ^ 2⌉₊ ≤ H₀)
  have hH₀_err : 12000 / (δ₀ * ε') ≤ (H₀ : ℝ) := by
    have h1 : ⌈12000 / (δ₀ * ε')⌉₊ + 1 ≤ H₀ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    calc _ ≤ (⌈12000 / (δ₀ * ε')⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : ⌈12000 / (δ₀ * ε')⌉₊ ≤ H₀)
  -- For every scale `Hj = taoHSeq H₀ δ_I j`, choose the dyadic prime index `m_j < 40`
  have hex_m : ∀ j : ℕ, ∃ m < 40,
      (1 : ℝ) / (5 * Real.log (taoHSeq H₀ δ_I j : ℝ)) ≤
        ∑ p ∈ primeDyadic ((2 : ℝ) ^ m * δ₀) (taoHSeq H₀ δ_I j), (1 : ℝ) / (p : ℝ) := fun j => by
    have hge : (H₀ : ℝ) ≤ (taoHSeq H₀ δ_I j : ℝ) := Nat.cast_le.mpr (taoHSeq_ge H₀ δ_I j)
    have hδH : 64 ≤ δ₀ * (taoHSeq H₀ δ_I j : ℝ) := by
      have := (div_le_iff₀ hδ₀_pos).mp (hH₀_64.trans hge); linarith
    exact exists_dyadic_prime_sum_ge hδ₀_pos hδ₀_hi hδH
  let mSeq : ℕ → ℕ := fun j => Classical.choose (hex_m j)
  let δSeq : ℕ → ℝ := fun j => (2 : ℝ) ^ (mSeq j) * δ₀
  have hmSeq_lt : ∀ j : ℕ, mSeq j < 40 := fun j => (Classical.choose_spec (hex_m j)).1
  have hPsum_ge : ∀ j : ℕ, (1 : ℝ) / (5 * Real.log (taoHSeq H₀ δ_I j : ℝ)) ≤
      ∑ p ∈ primeDyadic (δSeq j) (taoHSeq H₀ δ_I j), (1 : ℝ) / (p : ℝ) := fun j =>
    (Classical.choose_spec (hex_m j)).2
  have hδSeq_lo : ∀ j : ℕ, δ₀ ≤ δSeq j := fun j => by
    dsimp only [δSeq]; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (mSeq j) := one_le_pow₀ (by norm_num); nlinarith
  have hδSeq_hi : ∀ j : ℕ, δSeq j ≤ (2 : ℝ) ^ 40 * δ₀ := fun j => by
    dsimp only [δSeq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hmSeq_lt j).le) hδ₀_pos.le
  have hδSeq_pos : ∀ j : ℕ, 0 < δSeq j := fun j => lt_of_lt_of_le hδ₀_pos (hδSeq_lo j)
  have hδSeq_le8 : ∀ j : ℕ, δSeq j ≤ 1 / 8 := fun j => (hδSeq_hi j).trans hδ₀_hi
  have hδSeq_le2 : ∀ j : ℕ, δSeq j ≤ 1 / 2 := fun j => (hδSeq_le8 j).trans (by norm_num)
  -- Entropy decrement scale bound `J = 2 ^ (2 ^ R)`
  let B : ℝ := 8 * Real.log (32 / δ_I + 2) + 32 + 2 * Real.log (H₀ : ℝ)
  let R : ℕ := ⌈16 * B / δ_I⌉₊ + 2
  let J : ℕ := 2 ^ (2 ^ R)
  have hJ_ne : (Finset.range J).Nonempty := Finset.nonempty_range_iff.mpr (by positivity)
  -- Collect `ω_mrt(j)` for each `j < J`
  let ωMrt : ℕ → ℝ := fun j => Classical.choose (hmrt_H (taoHSeq H₀ δ_I j) (hH₀_mrt.trans (taoHSeq_ge H₀ δ_I j)))
  have hωMrt_spec : ∀ j : ℕ, 4 ≤ ωMrt j ∧ ∀ ω : ℝ, ωMrt j ≤ ω → ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ α : ℝ,
      (1 / Real.log ω) * ∑ n ∈ Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊, (1 / (n : ℝ)) *
        ‖((1 / (taoHSeq H₀ δ_I j : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 (taoHSeq H₀ δ_I j),
          (moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ ε_mrt := fun j =>
    Classical.choose_spec (hmrt_H (taoHSeq H₀ δ_I j) (hH₀_mrt.trans (taoHSeq_ge H₀ δ_I j)))
  let ωReq : ℕ → ℝ := fun j =>
    max (ωMrt j) (Real.exp (12000 * (Real.log (taoHSeq H₀ δ_I j : ℝ) + 2) / ε'))
  set ω₀ : ℝ := max 4 ((Finset.range J).sup' hJ_ne ωReq)
  refine ⟨ω₀, le_max_left _ _, fun ω hω => ?_⟩
  have hω_ge4 : 4 ≤ ω := (le_max_left _ _).trans hω
  have hω_pos : 0 < ω := by linarith
  have hlogω_ge1 : 1 ≤ Real.log ω := by
    have h1 := Real.log_le_log (by norm_num) hω_ge4
    have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_gt_d9]
  have hlogω_pos : 0 < Real.log ω := by linarith
  have hω_req : ∀ j < J, ωReq j ≤ ω := fun j hj =>
    (Finset.le_sup' ωReq (Finset.mem_range.mpr hj)).trans ((le_max_right _ _).trans hω)
  -- Collect `X₀(ω)` across all `j < J`
  let XMrt : ℕ → ℝ := fun j =>
    if hj : j < J then Classical.choose ((hωMrt_spec j).2 ω ((le_max_left _ _).trans (hω_req j hj))) else 16
  let XReq : ℕ → ℝ := fun j =>
    let Hj := taoHSeq H₀ δ_I j
    let kj := ⌈16 * Real.log (Hj : ℝ) / δ_I⌉₊ + 1
    let Pj := (primeProd (δSeq j) Hj : ℝ)
    let E_sh := (64 * ((3 : ℝ) ^ Hj + 1) * (Pj + 1) * Real.log (Hj : ℝ) / (δ_I * (Hj : ℝ))) ^ 2 * ((kj * Hj : ℕ) : ℝ)
    max (XMrt j) (ω * max (64 * Pj ^ 3) (max ((64 * ((Hj : ℝ) + (r : ℝ)) + 16 * (Hj : ℝ) ^ 2) * (3000 / ε')) (E_sh + 1)))
  set X₀ : ℝ := max (16 * ω) ((Finset.range J).sup' hJ_ne XReq)
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX_ge16ω : 16 * ω ≤ X := (le_max_left _ _).trans hX
  have hXω_pos : 0 < X / ω := by rw [lt_div_iff₀ hω_pos]; linarith
  have hX_req : ∀ j < J, XReq j ≤ X := fun j hj =>
    (Finset.le_sup' XReq (Finset.mem_range.mpr hj)).trans ((le_max_right _ _).trans hX)
  -- Apply Tao15 Lemma 3.2 (Entropy Decrement) to obtain `j < J` with small mutual information
  have hED := tao15_lemma32_entropy_decrement hH₀_16 hδI_pos δSeq hδSeq_pos hδSeq_le2 hω_ge4 hX_ge16ω (fun j hj => by
    dsimp only
    set Hj := taoHSeq H₀ δ_I j
    set kj := ⌈16 * Real.log (Hj : ℝ) / δ_I⌉₊ + 1
    set Pj := (primeProd (δSeq j) Hj : ℝ)
    have hHj_ge16 : 16 ≤ Hj := hH₀_16.trans (taoHSeq_ge H₀ δ_I j)
    have hHj_pos : (0 : ℝ) < (Hj : ℝ) := by exact_mod_cast (by omega : 0 < Hj)
    have hlogHj_pos : 0 < Real.log (Hj : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Hj))
    set A := 64 * ((3 : ℝ) ^ Hj + 1) * (Pj + 1) * Real.log (Hj : ℝ) / (δ_I * (Hj : ℝ))
    have hA_pos : 0 < A := by positivity
    have hX_sh : A ^ 2 * ((kj * Hj : ℕ) : ℝ) ≤ X / ω := by
      have h1 : ω * (A ^ 2 * ((kj * Hj : ℕ) : ℝ) + 1) ≤ X :=
        (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hω_pos.le).trans
          ((le_max_right _ _).trans (hX_req j hj))
      have h2 := (le_div_iff₀ hω_pos).mpr (by linarith : (A ^ 2 * ((kj * Hj : ℕ) : ℝ)) * ω ≤ X)
      exact h2
    have hsq : Real.sqrt (((kj * Hj : ℕ) : ℝ) / (X / ω)) ≤ 1 / A := by
      rw [← Real.sqrt_sq (show 0 ≤ 1 / A by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_pow, one_pow, div_le_div_iff₀ hXω_pos (pow_pos hA_pos 2), one_mul]
      nlinarith only [hX_sh]
    have hcalc : 16 * ((3 : ℝ) ^ Hj + 1) * (Pj + 1) * (1 / A) / (Hj : ℝ) = δ_I / (4 * Real.log (Hj : ℝ)) := by
      dsimp only [A]; field_simp [hHj_pos.ne', hlogHj_pos.ne', hδI_pos.ne', (by positivity : (3 : ℝ) ^ Hj + 1 ≠ 0), (by positivity : Pj + 1 ≠ 0)]; ring
    calc 16 * ((3 : ℝ) ^ Hj + 1) * (Pj + 1) * Real.sqrt (((kj * Hj : ℕ) : ℝ) / (X / ω)) / (Hj : ℝ)
        ≤ 16 * ((3 : ℝ) ^ Hj + 1) * (Pj + 1) * (1 / A) / (Hj : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hHj_pos.le
      _ = δ_I / (4 * Real.log (Hj : ℝ)) := hcalc)
  obtain ⟨j, hj, hMI⟩ := hED
  dsimp only at hMI
  set Hj := taoHSeq H₀ δ_I j
  set δj := δSeq j
  have hHj_geH₀ : H₀ ≤ Hj := taoHSeq_ge H₀ δ_I j
  have hHj_ge16 : 16 ≤ Hj := hH₀_16.trans hHj_geH₀
  have hHj_ge16R : (16 : ℝ) ≤ (Hj : ℝ) := by exact_mod_cast hHj_ge16
  have hHj_pos : (0 : ℝ) < (Hj : ℝ) := by linarith
  have hlogHj_pos : 0 < Real.log (Hj : ℝ) := Real.log_pos (by linarith)
  have hHlog_pos : 0 < (Hj : ℝ) / Real.log (Hj : ℝ) := div_pos hHj_pos hlogHj_pos
  have hδj_pos : 0 < δj := hδSeq_pos j
  have hδj_lo : δ₀ ≤ δj := hδSeq_lo j
  have hδj_le8 : δj ≤ 1 / 8 := hδSeq_le8 j
  have hδj_r : 2 * δj * (r : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hδSeq_hi j) (by norm_num)) hr_pos.le).trans hδ₀_r
  have hδj_H : 64 ≤ δj * (Hj : ℝ) := by
    have h1 := (div_le_iff₀ hδ₀_pos).mp (hH₀_64.trans (Nat.cast_le.mpr hHj_geH₀))
    nlinarith only [h1, hδj_lo, hHj_pos]
  have hδj_Hsq : 1 ≤ δj ^ 2 * (Hj : ℝ) := by
    have h1 := (div_le_iff₀ (pow_pos hδ₀_pos 2)).mp (hH₀_sq.trans (Nat.cast_le.mpr hHj_geH₀))
    have h2 : δ₀ ^ 2 ≤ δj ^ 2 := pow_le_pow_left₀ hδ₀_pos.le hδj_lo 2
    nlinarith only [h1, h2, hHj_pos]
  have hPsum_lo : (1 : ℝ) / (5 * Real.log (Hj : ℝ)) ≤ ∑ p ∈ primeDyadic δj Hj, (1 : ℝ) / (p : ℝ) := hPsum_ge j
  have hPsum_hi : ∑ p ∈ primeDyadic δj Hj, (1 : ℝ) / (p : ℝ) ≤ 28 / Real.log (Hj : ℝ) :=
    primeDyadic_sum_inv_le hδj_pos hδj_le8 hδj_H hδj_Hsq
  have hPne : (primeDyadic δj Hj).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hPsum_lo
    linarith [show (0 : ℝ) < 1 / (5 * Real.log (Hj : ℝ)) by positivity]
  have hH_div_log_ge : 15000 / (τ ^ 2 * δ₀) + 1 / δ_I + 1 ≤ (Hj : ℝ) / Real.log (Hj : ℝ) := by
    have h1 : 2 * (15000 / (τ ^ 2 * δ₀) + 1 / δ_I + 1) ≤ Real.sqrt (Hj : ℝ) := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 * (15000 / (τ ^ 2 * δ₀) + 1 / δ_I + 1) by positivity)]
      exact Real.sqrt_le_sqrt (hH₀_log.trans (Nat.cast_le.mpr hHj_geH₀))
    have h2 := sqrt_div_two_le_div_log (by linarith : (4 : ℝ) ≤ (Hj : ℝ))
    linarith only [h1, h2]
  -- Chain Proposition 2.6 (`Part2b`), Decoupling (`Part4`), and Circle Method (`Part5`)
  have hprop26 := tao15_prop26_prime_avg_mu (X := X) (ω := ω) (δ := δj) (H := Hj) (r := r)
    hω_ge4 hX_ge16ω hr hδj_pos hδj_r (by linarith)
  have hdec := tao15_decouple_mu (X := X) (ω := ω) (δ := δj) (τ := τ) (η_g := η_g) (δ_I := δ_I) (H := Hj) (r := r)
    hω_ge4 hX_ge16ω hδj_pos hδj_le8 hτ_pos hτ_le1 hηg_pos hδI_pos hδj_H hδj_Hsq hPne
    (le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hδj_lo (by positivity)))
      (by linarith only [hH_div_log_ge, show (0 : ℝ) < 1 / δ_I by positivity]))
    (by rw [mul_div_assoc]
        have h1 : 1 / δ_I ≤ (Hj : ℝ) / Real.log (Hj : ℝ) := by
          linarith only [hH_div_log_ge, show (0 : ℝ) < 15000 / (τ ^ 2 * δ₀) by positivity]
        have h2 := (div_le_iff₀ hδI_pos).mp h1
        linarith only [h2])
    (by dsimp only [δ_I]; have h1 : (22000 / 25000 : ℝ) * (η_g ^ 2 * τ ^ 2 * δ₀) ≤ η_g ^ 2 * τ ^ 2 * δj := by
          nlinarith only [hδj_lo, show 0 < η_g ^ 2 * τ ^ 2 by positivity, hδ₀_pos]
        linarith only [h1])
    (by have h1 : ω * (64 * (primeProd δj Hj : ℝ) ^ 3) ≤ X :=
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hω_pos.le).trans ((le_max_right _ _).trans (hX_req j hj))
        exact (le_div_iff₀ hω_pos).mpr (by linarith))
    hMI
  have hmrt_j : ∀ α : ℝ, (1 / Real.log ω) * ∑ n ∈ Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊, (1 / (n : ℝ)) *
      ‖((1 / (Hj : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 Hj, (moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ ε_mrt := by
    have hX_mrt : XMrt j ≤ X := (le_max_left _ _).trans (hX_req j hj)
    have hspec := Classical.choose_spec ((hωMrt_spec j).2 ω ((le_max_left _ _).trans (hω_req j hj)))
    exact hspec.2 X (by dsimp only [XMrt] at hX_mrt; have hjJ : j < J := hj; simp only [hjJ, ↓reduceDIte] at hX_mrt; exact hX_mrt)
  have hcirc := tao15_circle_method_bound (X := X) (ω := ω) (δ := δj) (η := η) (ε_mrt := ε_mrt) (H := Hj) (r := r)
    hω_ge4 hX_ge16ω hr hδj_pos hδj_le8 hδj_r hη_pos hδj_H hδj_Hsq hmrt_j
  -- Combine numerical error bounds
  have herr_p26 : 4 * (Real.log (Hj : ℝ) + 2) / Real.log ω + 4 / (δj * (Hj : ℝ)) +
      (64 * ((Hj : ℝ) + (r : ℝ)) + 16 * (Hj : ℝ) ^ 2) / (X / ω) ≤ ε' / 1000 := by
    have h1 : 4 * (Real.log (Hj : ℝ) + 2) / Real.log ω ≤ ε' / 3000 := by
      have hω_e : Real.exp (12000 * (Real.log (Hj : ℝ) + 2) / ε') ≤ ω := (le_max_right _ _).trans (hω_req j hj)
      have hlog_ge : 12000 * (Real.log (Hj : ℝ) + 2) / ε' ≤ Real.log ω := by
        have := Real.log_le_log (Real.exp_pos _) hω_e; rwa [Real.log_exp] at this
      rw [div_le_iff₀ hlogω_pos]; have := (div_le_iff₀ hε'_pos).mp hlog_ge; linarith only [this]
    have h2 : 4 / (δj * (Hj : ℝ)) ≤ ε' / 3000 := by
      have hH_e := (div_le_iff₀ (mul_pos hδ₀_pos hε'_pos)).mp (hH₀_err.trans (Nat.cast_le.mpr hHj_geH₀))
      have hδ_mul : δ₀ * (Hj : ℝ) ≤ δj * (Hj : ℝ) := mul_le_mul_of_nonneg_right hδj_lo hHj_pos.le
      rw [div_le_iff₀ (mul_pos hδj_pos hHj_pos)]
      nlinarith only [hH_e, hδ_mul, hε'_pos]
    have h3 : (64 * ((Hj : ℝ) + (r : ℝ)) + 16 * (Hj : ℝ) ^ 2) / (X / ω) ≤ ε' / 3000 := by
      have hX_e : ω * ((64 * ((Hj : ℝ) + (r : ℝ)) + 16 * (Hj : ℝ) ^ 2) * (3000 / ε')) ≤ X :=
        (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hω_pos.le).trans
          ((le_max_right _ _).trans (hX_req j hj))
      have hXω_e : (64 * ((Hj : ℝ) + (r : ℝ)) + 16 * (Hj : ℝ) ^ 2) * (3000 / ε') ≤ X / ω :=
        (le_div_iff₀ hω_pos).mpr (by linarith)
      rw [div_le_iff₀ hXω_pos]
      have := mul_le_mul_of_nonneg_left hXω_e (show 0 ≤ ε' / 3000 by positivity)
      have hsimp : (ε' / 3000) * ((64 * ((Hj : ℝ) + (r : ℝ)) + 16 * (Hj : ℝ) ^ 2) * (3000 / ε')) =
          64 * ((Hj : ℝ) + (r : ℝ)) + 16 * (Hj : ℝ) ^ 2 := by field_simp [hε'_pos.ne']
      linarith only [this, hsimp]
    linarith only [h1, h2, h3]
  have herr_circ : 56 * (r : ℝ) * δj + η +
      56 * (256 * 256 ^ 2 * Real.exp 16 * (r : ℝ) / (δj * η ^ 4)) * ε_mrt ≤ 3 * ε' / 1000 := by
    have h1 : 56 * (r : ℝ) * δj ≤ ε' / 1000 :=
      (mul_le_mul_of_nonneg_left (hδSeq_hi j) (by positivity)).trans hδ₀_eps
    have h2 : 56 * (256 * 256 ^ 2 * Real.exp 16 * (r : ℝ) / (δj * η ^ 4)) ≤ C_mrt := by
      dsimp only [C_mrt]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hδj_lo (by positivity))) (by norm_num)
    have h3 : 56 * (256 * 256 ^ 2 * Real.exp 16 * (r : ℝ) / (δj * η ^ 4)) * ε_mrt ≤ ε' / 1000 := by
      calc _ ≤ C_mrt * ε_mrt := mul_le_mul_of_nonneg_right h2 hεmrt_pos.le
        _ = (C_mrt / (C_mrt + 1)) * (ε' / 1000) := by dsimp only [ε_mrt]; ring
        _ ≤ 1 * (ε' / 1000) := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
        _ = ε' / 1000 := one_mul _
    dsimp only [η]; linarith only [h1, h3]
  have hSdiv_ub : |∑ n ∈ logRange X ω, logPMF X ω n * primeDivCorrSum δj Hj r n| ≤
      (5 * ε' / 1000) * ((Hj : ℝ) / Real.log (Hj : ℝ)) := by
    have htri := abs_sub_abs_le_abs_sub (∑ n ∈ logRange X ω, logPMF X ω n * primeDivCorrSum δj Hj r n)
      (∑ n ∈ logRange X ω, logPMF X ω n * decoupledCorrSum δj Hj r n)
    have hτg : τ + 168 * η_g ≤ 2 * ε' / 1000 := by dsimp only [τ, η_g]; linarith
    have hdec2 : |(∑ n ∈ logRange X ω, logPMF X ω n * primeDivCorrSum δj Hj r n) -
        (∑ n ∈ logRange X ω, logPMF X ω n * decoupledCorrSum δj Hj r n)| ≤
        (2 * ε' / 1000) * ((Hj : ℝ) / Real.log (Hj : ℝ)) :=
      hdec.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hτg hHlog_pos.le)
    have hcirc2 : |∑ n ∈ logRange X ω, logPMF X ω n * decoupledCorrSum δj Hj r n| ≤
        (3 * ε' / 1000) * ((Hj : ℝ) / Real.log (Hj : ℝ)) :=
      hcirc.trans (mul_le_mul_of_nonneg_right herr_circ hHlog_pos.le)
    linarith only [htri, hdec2, hcirc2]
  -- Extract `|c_ch| ≤ ε' / 2`, then rescale `logNorm X ω / Real.log ω ≤ 2`
  set c_P := ∑ p ∈ primeDyadic δj Hj, (1 : ℝ) / (p : ℝ)
  set c_ch := logChowlaSum (X / ω) X r / logNorm X ω
  have hc_ch_le : |c_ch| ≤ ε' / 2 := by
    have h1 : ((Hj : ℝ) / 2) * c_P * |c_ch| ≤ (Hj : ℝ) * c_P * (ε' / 1000) +
        (5 * ε' / 1000) * ((Hj : ℝ) / Real.log (Hj : ℝ)) := by
      have hcP_nn : 0 ≤ c_P := Finset.sum_nonneg fun _ _ => by positivity
      have hterm := mul_le_mul_of_nonneg_left herr_p26 (mul_nonneg hHj_pos.le hcP_nn)
      dsimp only at hprop26
      linarith only [hprop26, hterm, hSdiv_ub]
    have h2 : (Hj : ℝ) * c_P * (ε' / 1000) ≤ (28 * ε' / 1000) * ((Hj : ℝ) / Real.log (Hj : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPsum_hi hHj_pos.le) (show 0 ≤ ε' / 1000 by positivity)
      linarith only [this, show (Hj : ℝ) * (28 / Real.log (Hj : ℝ)) * (ε' / 1000) = (28 * ε' / 1000) * ((Hj : ℝ) / Real.log (Hj : ℝ)) by ring]
    have h3 : (1 / 10 : ℝ) * ((Hj : ℝ) / Real.log (Hj : ℝ)) * |c_ch| ≤ ((Hj : ℝ) / 2) * c_P * |c_ch| := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPsum_lo (show 0 ≤ (Hj : ℝ) / 2 by positivity)) (abs_nonneg c_ch)
      linarith only [this, show ((Hj : ℝ) / 2) * (1 / (5 * Real.log (Hj : ℝ))) * |c_ch| = (1 / 10 : ℝ) * ((Hj : ℝ) / Real.log (Hj : ℝ)) * |c_ch| by ring]
    have h4 : (1 / 10 : ℝ) * ((Hj : ℝ) / Real.log (Hj : ℝ)) * |c_ch| ≤ (33 * ε' / 1000) * ((Hj : ℝ) / Real.log (Hj : ℝ)) := by
      linarith only [h1, h2, h3]
    have h5 : (1 / 10 : ℝ) * |c_ch| ≤ 33 * ε' / 1000 :=
      le_of_mul_le_mul_right (by linarith only [h4] : ((1 / 10 : ℝ) * |c_ch|) * ((Hj : ℝ) / Real.log (Hj : ℝ)) ≤ (33 * ε' / 1000) * ((Hj : ℝ) / Real.log (Hj : ℝ))) hHlog_pos
    linarith only [h5, hε'_pos]
  have hZ_ub := (logNorm_bounds hω_ge4 hX_ge16ω).2.1
  have hZ_pos := (logNorm_bounds hω_ge4 hX_ge16ω).2.2.2
  have hratio_le2 : logNorm X ω / Real.log ω ≤ 2 := by
    rw [div_le_iff₀ hlogω_pos]; linarith only [hZ_ub, hlogω_ge1]
  have hrew : logChowlaSum (X / ω) X r / Real.log ω = c_ch * (logNorm X ω / Real.log ω) := by
    dsimp only [c_ch]; field_simp [hZ_pos.ne', hlogω_pos.ne']
  rw [hrew, abs_mul, abs_of_nonneg (div_nonneg hZ_pos.le hlogω_pos.le)]
  calc |c_ch| * (logNorm X ω / Real.log ω) ≤ (ε' / 2) * 2 :=
        mul_le_mul hc_ch_le hratio_le2 (div_nonneg hZ_pos.le hlogω_pos.le) (by positivity)
    _ = ε' := by ring
    _ ≤ ε := hε'_le

/-- Non-vacuity witness for `T3D_EntropyDecrement`. -/
example (hRH : RiemannHypothesis) :
    ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧ ∀ ω : ℝ, ω₀ ≤ ω → ∃ X₀ : ℝ, 16 * ω ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |logChowlaSum (X / ω) X 1 / Real.log ω| ≤ 1 :=
  tao15_log_chowla_mu_rh hRH (by norm_num) zero_lt_one

end HardGapBarrier1.ShellLowerBound
