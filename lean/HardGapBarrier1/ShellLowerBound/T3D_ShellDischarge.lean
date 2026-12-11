/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_EntropyDecrement

set_option autoImplicit false

/-!
# Track 3D — Zero-Exceptional-Set `11C` Shell Energy Lower Bound (`T3D_ShellDischarge`)

Combines:
- `haar_shell_factorization` (`T3D_HaarFactorization`),
- `logDiagSum_ge` (`T3D_HaarFactorizationPart1`),
- `norm_offDiagWeight_le` (`T3D_HaarFactorizationPart2`),
- `tao15_log_chowla_mu_rh` (`T3D_EntropyDecrement`),

to prove (100% pure-Mathlib, `0` sorry, `0` custom axioms, zero analytic-bridge structures):
1. `haar_shell_energy_lower_bound_rh`: uniform lower bound `1 / 9 ≤ haarAvgShellEnergy c₀ X ω`
   for all `c₀ ≥ 1`, sufficiently large `ω ≥ ω₀(c₀)`, and all `X ≥ X₀(c₀, ω)` under `RiemannHypothesis`.
2. `exists_shell_energy_ge_of_rh`: pointwise zero-exceptional-set witness
   `∃ T₀ ∈ [X / ω, X], 1 / 10 ≤ shellEnergySmooth c₀ T₀ ∧ 1 / 20 ≤ shellEnergyUnweighted c₀ T₀`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real Complex MeasureTheory

/-- **Haar-Averaged `11C` Shell Energy Lower Bound under RH (`haar_shell_energy_lower_bound_rh`):**
For every shell constant `c₀ ≥ 1`, under `RiemannHypothesis`, there exists `ω₀ ≥ 4` such that
for every `ω ≥ ω₀`, there exists `X₀ ≥ 16` such that for all `X ≥ X₀`,
`1 / 9 ≤ haarAvgShellEnergy c₀ X ω` (and in particular `1 / 10 ≤ haarAvgShellEnergy c₀ X ω`). -/
theorem haar_shell_energy_lower_bound_rh (hRH : RiemannHypothesis) {c₀ : ℝ} (hc₀ : 1 ≤ c₀) :
    ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∀ ω : ℝ, ω₀ ≤ ω →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            (1 / 9 : ℝ) ≤ haarAvgShellEnergy c₀ X ω := by
  have hc₀_pos : 0 < c₀ := by linarith
  set R : ℕ := ⌈3200 * c₀ ^ 2⌉₊ + 1
  have hR_ge1 : 1 ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_ge1
  have hR_tail : 32 * c₀ ^ 2 / (R : ℝ) ≤ 1 / 100 := by
    have hR_ge : 3200 * c₀ ^ 2 ≤ (R : ℝ) := by
      calc 3200 * c₀ ^ 2 ≤ (⌈3200 * c₀ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (R : ℝ) := by exact_mod_cast (by omega : ⌈3200 * c₀ ^ 2⌉₊ ≤ R)
    rw [div_le_iff₀ hR_pos]; linarith
  have hIne : (Finset.Icc 1 R).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR_ge1⟩⟩
  -- Apply `tao15_log_chowla_mu_rh` at each shift `r ∈ [1, R]` with `ε_r = 1 / (200 * R)`
  have hch : ∀ r : ℕ, 1 ≤ r →
      ∃ ω_r : ℝ, 4 ≤ ω_r ∧ ∀ ω : ℝ, ω_r ≤ ω →
        ∃ X_r : ℝ, 16 * ω ≤ X_r ∧ ∀ X' : ℝ, X_r ≤ X' →
          |logChowlaSum (X' / ω) X' r / Real.log ω| ≤ 1 / (200 * (R : ℝ)) := fun r hr =>
    tao15_log_chowla_mu_rh hRH hr (by positivity)
  let ωCh : ℕ → ℝ := fun r => if hr : 1 ≤ r then Classical.choose (hch r hr) else 4
  have hωCh_spec : ∀ r : ℕ, (hr : 1 ≤ r) →
      4 ≤ ωCh r ∧ ∀ ω : ℝ, ωCh r ≤ ω →
        ∃ X_r : ℝ, 16 * ω ≤ X_r ∧ ∀ X' : ℝ, X_r ≤ X' →
          |logChowlaSum (X' / ω) X' r / Real.log ω| ≤ 1 / (200 * (R : ℝ)) := fun r hr => by
    dsimp only [ωCh]; simp only [hr, ↓reduceDIte]; exact Classical.choose_spec (hch r hr)
  set ω₀ : ℝ := max 4 (max (Real.exp (2000 * (R : ℝ) + 400)) ((Finset.Icc 1 R).sup' hIne ωCh))
  refine ⟨ω₀, le_max_left _ _, fun ω hω => ?_⟩
  have hω_ge4 : 4 ≤ ω := (le_max_left _ _).trans hω
  have hω_pos : 0 < ω := by linarith
  have hω_exp : Real.exp (2000 * (R : ℝ) + 400) ≤ ω := (le_max_left _ _).trans ((le_max_right _ _).trans hω)
  have hlogω_ge : 2000 * (R : ℝ) + 400 ≤ Real.log ω := by
    have := Real.log_le_log (Real.exp_pos _) hω_exp; rwa [Real.log_exp] at this
  have hlogω_pos : 0 < Real.log ω := by linarith
  have hω_ch : ∀ r ∈ Finset.Icc 1 R, ωCh r ≤ ω := fun r hr =>
    (Finset.le_sup' ωCh hr).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hω))
  -- Collect `X_r(ω)` across `r ∈ [1, R]`
  let XCh : ℕ → ℝ := fun r =>
    if hr : r ∈ Finset.Icc 1 R then
      Classical.choose ((hωCh_spec r (Finset.mem_Icc.mp hr).1).2 ω (hω_ch r hr))
    else 16 * ω
  set X_need : ℝ := max (4 * ((R : ℝ) + 2)) (max 1 (8000 * ((R : ℝ) + 1) ^ 3))
  set X₀ : ℝ := max 16 (max ((2 * Real.pi * ω / c₀) * X_need)
    ((2 * Real.pi / c₀) * ((Finset.Icc 1 R).sup' hIne XCh)))
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX_ge16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := by linarith
  set N₁ : ℝ := c₀ * X / (2 * Real.pi * ω)
  set N₂ : ℝ := c₀ * X / (2 * Real.pi)
  have hN₁_eq : N₁ = N₂ / ω := by dsimp only [N₁, N₂]; field_simp [Real.pi_ne_zero, hω_pos.ne']
  have hN₂_div_N₁ : N₂ / N₁ = ω := by
    dsimp only [N₁, N₂]; field_simp [Real.pi_ne_zero, hc₀_pos.ne', hX_pos.ne', hω_pos.ne']
  have hN₁_ge_need : X_need ≤ N₁ := by
    have h1 : (2 * Real.pi * ω / c₀) * X_need ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
    dsimp only [N₁]
    rw [le_div_iff₀ (by positivity)]
    have h2 : c₀ * ((2 * Real.pi * ω / c₀) * X_need) = X_need * (2 * Real.pi * ω) := by
      field_simp [hc₀_pos.ne']
    nlinarith only [h1, h2, hc₀_pos]
  have hN₁_ge_R : 4 * ((R : ℝ) + 2) ≤ N₁ := (le_max_left _ _).trans hN₁_ge_need
  have hN₁_ge1 : 1 ≤ N₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hN₁_ge_need)
  have hN₁_pos : 0 < N₁ := by linarith
  have hN₁_le_N₂ : N₁ ≤ N₂ := by
    rw [hN₁_eq]; exact div_le_self (by dsimp only [N₂]; positivity) (by linarith)
  have hN₁_err : 80 * ((R : ℝ) + 1) ^ 3 / N₁ ≤ 1 / 100 := by
    have h1 : 8000 * ((R : ℝ) + 1) ^ 3 ≤ N₁ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hN₁_ge_need)
    rw [div_le_iff₀ hN₁_pos]; linarith
  have hN₂_ge_ch : ∀ r ∈ Finset.Icc 1 R, XCh r ≤ N₂ := fun r hr => by
    have h1 : (2 * Real.pi / c₀) * ((Finset.Icc 1 R).sup' hIne XCh) ≤ X :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hX)
    have h2 : (2 * Real.pi / c₀) * XCh r ≤ X :=
      (mul_le_mul_of_nonneg_left (Finset.le_sup' XCh hr) (by positivity)).trans h1
    dsimp only [N₂]; rw [le_div_iff₀ (by positivity)]
    have h3 : c₀ * ((2 * Real.pi / c₀) * XCh r) = XCh r * (2 * Real.pi) := by field_simp [hc₀_pos.ne']
    nlinarith only [h2, h3, hc₀_pos]
  -- 1. Exact Haar factorization
  have hfac := haar_shell_factorization hc₀ hR_ge1 hω_ge4 hX_pos hN₁_ge_R
  dsimp only at hfac
  -- 2. Diagonal lower bound via `logDiagSum_ge`
  have hlog2_lo : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hdiag_lo : (197 / 1000 : ℝ) ≤ (Real.log 2 / Real.log ω) * logDiagSum N₁ N₂ := by
    have hdg := logDiagSum_ge hN₁_ge1 hN₁_le_N₂
    rw [hN₂_div_N₁] at hdg
    have hmul : (Real.log 2 / Real.log ω) * ((3 / 10 : ℝ) * Real.log ω - 2) ≤
        (Real.log 2 / Real.log ω) * logDiagSum N₁ N₂ :=
      mul_le_mul_of_nonneg_left hdg (by positivity)
    have hsimp : (Real.log 2 / Real.log ω) * ((3 / 10 : ℝ) * Real.log ω - 2) =
        (3 / 10 : ℝ) * Real.log 2 - 2 * Real.log 2 / Real.log ω := by
      field_simp [hlogω_pos.ne']
    have hsub : 2 * Real.log 2 / Real.log ω ≤ 1 / 100 := by
      rw [div_le_iff₀ hlogω_pos]; linarith
    linarith only [hmul, hsimp, hsub, hlog2_lo]
  -- 3. Off-diagonal Chowla cancellation bound
  have hoff_ub : |2 * (∑ r ∈ Finset.Icc 1 R,
      offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re| ≤ 1 / 100 := by
    rw [Complex.re_sum, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsum_le : |∑ r ∈ Finset.Icc 1 R,
        (offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re| ≤ 1 / 200 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ r ∈ Finset.Icc 1 R,
          |(offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re| ≤
            1 / (200 * (R : ℝ)) := fun r hr => by
        have hch_r : |logChowlaSum N₁ N₂ r / Real.log ω| ≤ 1 / (200 * (R : ℝ)) := by
          have hspec := Classical.choose_spec ((hωCh_spec r (Finset.mem_Icc.mp hr).1).2 ω (hω_ch r hr))
          have hN2_r : Classical.choose ((hωCh_spec r (Finset.mem_Icc.mp hr).1).2 ω (hω_ch r hr)) ≤ N₂ := by
            have := hN₂_ge_ch r hr; dsimp only [XCh] at this; simpa only [hr, ↓reduceDIte] using this
          rw [hN₁_eq]; exact hspec.2 N₂ hN2_r
        have hre : |(offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re| ≤
            ‖offDiagWeight c₀ r‖ * |logChowlaSum N₁ N₂ r / Real.log ω| := by
          calc _ ≤ ‖offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
            _ = ‖offDiagWeight c₀ r‖ * |logChowlaSum N₁ N₂ r / Real.log ω| := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ ‖offDiagWeight c₀ r‖ * |logChowlaSum N₁ N₂ r / Real.log ω| := hre
          _ ≤ Real.log 2 * (1 / (200 * (R : ℝ))) :=
              mul_le_mul (norm_offDiagWeight_le hc₀_pos r) hch_r (abs_nonneg _) (by linarith)
          _ ≤ 1 * (1 / (200 * (R : ℝ))) := mul_le_mul_of_nonneg_right hlog2_hi (by positivity)
          _ = 1 / (200 * (R : ℝ)) := one_mul _
      calc _ ≤ ∑ _r ∈ Finset.Icc 1 R, (1 / (200 * (R : ℝ))) := Finset.sum_le_sum hterm
        _ = (R : ℝ) * (1 / (200 * (R : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, show R + 1 - 1 = R by omega, nsmul_eq_mul]
        _ = 1 / 200 := by field_simp [hR_pos.ne']
    linarith only [hsum_le]
  -- 4. Combine with factorization error `≤ 3 / 100`
  have hlogω_err : (4 + 16 * (R : ℝ)) / Real.log ω ≤ 1 / 100 := by
    rw [div_le_iff₀ hlogω_pos]; linarith only [hlogω_ge]
  have hfac_lo : (Real.log 2 / Real.log ω) * logDiagSum N₁ N₂ -
      |2 * (∑ r ∈ Finset.Icc 1 R, offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re| -
      (32 * c₀ ^ 2 / (R : ℝ) + (4 + 16 * (R : ℝ)) / Real.log ω + 80 * ((R : ℝ) + 1) ^ 3 / N₁) ≤
      haarAvgShellEnergy c₀ X ω := by
    have h1 := (abs_le.mp hfac).1
    have h2 := neg_abs_le (2 * (∑ r ∈ Finset.Icc 1 R,
      offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re)
    dsimp only [N₁, N₂] at h2 ⊢
    linarith only [h1, h2]
  linarith only [hfac_lo, hdiag_lo, hoff_ub, hR_tail, hlogω_err, hN₁_err]

/-- **Pointwise Zero-Exceptional-Set Shell Energy Witness under RH (`exists_shell_energy_ge_of_rh`):**
For every `c₀ ≥ 1`, under `RiemannHypothesis`, for sufficiently large `ω ≥ ω₀` and all `X ≥ X₀(ω)`,
every logarithmic window `[X / ω, X]` contains a scale `T₀` with both
`1 / 10 ≤ shellEnergySmooth c₀ T₀` and `1 / 20 ≤ shellEnergyUnweighted c₀ T₀`. -/
theorem exists_shell_energy_ge_of_rh (hRH : RiemannHypothesis) {c₀ : ℝ} (hc₀ : 1 ≤ c₀) :
    ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∀ ω : ℝ, ω₀ ≤ ω →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            ∃ T₀ ∈ Set.Icc (X / ω) X,
              (1 / 10 : ℝ) ≤ shellEnergySmooth c₀ T₀ ∧
              (1 / 20 : ℝ) ≤ shellEnergyUnweighted c₀ T₀ := by
  obtain ⟨ω₀, hω₀, hω_ok⟩ := haar_shell_energy_lower_bound_rh hRH hc₀
  refine ⟨ω₀, hω₀, fun ω hω => ?_⟩
  obtain ⟨X₁, hX₁, hX₁_ok⟩ := hω_ok ω hω
  have hω_pos : 0 < ω := by linarith
  have hlogω_pos : 0 < Real.log ω := Real.log_pos (by linarith)
  set X₀ : ℝ := max X₁ (12 * (2 * Real.pi * ω / c₀))
  refine ⟨X₀, le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  have hX_geX₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hXω_pos : 0 < X / ω := div_pos hX_pos hω_pos
  have hXω_le : X / ω ≤ X := div_le_self hX_pos.le (by linarith)
  have hN₁_ge : 4 * ((1 : ℕ) + 2 : ℝ) ≤ c₀ * X / (2 * Real.pi * ω) := by
    have h1 : 12 * (2 * Real.pi * ω / c₀) ≤ X := (le_max_right _ _).trans hX
    rw [le_div_iff₀ (by positivity)]
    have h2 : c₀ * (12 * (2 * Real.pi * ω / c₀)) = 12 * (2 * Real.pi * ω) := by field_simp [(by linarith : c₀ ≠ 0)]
    push_cast
    nlinarith only [h1, h2, show 0 < c₀ by linarith]
  have hhaar := hX₁_ok X hX_geX₁
  -- By contradiction, if `shellEnergySmooth c₀ T₀ < 1 / 10` on `[X / ω, X]`, then `haarAvgShellEnergy ≤ 1 / 10 < 1 / 9`.
  have hex : ∃ T₀ ∈ Set.Icc (X / ω) X, (1 / 10 : ℝ) ≤ shellEnergySmooth c₀ T₀ := by
    by_contra hno
    push Not at hno
    set M : ℕ := ⌊2 * (c₀ * X / (2 * Real.pi))⌋₊
    have hdiag_int : IntervalIntegrable (haarDiagFn c₀ M) volume (X / ω) X :=
      intervalIntegrable_finset_sum fun n _ => (integral_indicator_Ico_eq hXω_le
        (continuousOn_const.div continuousOn_id (fun T (hT : T ∈ Set.Icc (X / ω) X) =>
          ne_of_gt (lt_of_lt_of_le hXω_pos hT.1)))).1
    have hoff_int : ∀ r : ℕ, IntervalIntegrable (haarOffFn c₀ M r) volume (X / ω) X := fun r =>
      intervalIntegrable_finset_sum fun n _ => (integral_indicator_Ico_eq hXω_le
        ((continuousOn_const.mul (Complex.continuous_re.comp (continuous_pairKernel n (n + r))).continuousOn).div
          continuousOn_id (fun T (hT : T ∈ Set.Icc (X / ω) X) => ne_of_gt (lt_of_lt_of_le hXω_pos hT.1)))).1
    have hsum_int : IntervalIntegrable (fun T₀ => haarDiagFn c₀ M T₀ +
        2 * (∑ r ∈ Finset.Icc 1 1, haarOffFn c₀ M r T₀) + haarTailFn c₀ M 1 T₀) volume (X / ω) X :=
      (hdiag_int.add ((intervalIntegrable_finset_sum fun r _ => hoff_int r).const_mul 2)).add
        ((intervalIntegrable_finset_sum fun r _ => hoff_int r).const_mul 2)
    have hsh_int : IntervalIntegrable (fun T₀ => shellEnergySmooth c₀ T₀ / T₀) volume (X / ω) X := by
      refine hsum_int.congr fun T₀ hT₀ => ?_
      have hmem : T₀ ∈ Set.Icc (X / ω) X := by
        rw [Set.uIoc_of_le hXω_le] at hT₀; exact ⟨hT₀.1.le, hT₀.2⟩
      exact (haar_pointwise_decomp hc₀ le_rfl (by linarith) hX_pos hN₁_ge T₀ hmem).symm
    have hinv_int : IntervalIntegrable (fun T₀ : ℝ => (1 / 10 : ℝ) / T₀) volume (X / ω) X :=
      (continuousOn_const.div continuousOn_id fun T hT => by
        rw [Set.uIcc_of_le hXω_le] at hT; exact (lt_of_lt_of_le hXω_pos hT.1).ne').intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hXω_le hsh_int hinv_int fun T₀ hT₀ =>
      div_le_div_of_nonneg_right (hno T₀ hT₀).le (lt_of_lt_of_le hXω_pos hT₀.1).le
    have hinv_eval : ∫ T₀ in (X / ω)..X, (1 / 10 : ℝ) / T₀ = (1 / 10 : ℝ) * Real.log ω := by
      rw [show (fun T₀ : ℝ => (1 / 10 : ℝ) / T₀) = fun T₀ : ℝ => (1 / 10 : ℝ) * T₀⁻¹ by funext T₀; rw [div_eq_mul_inv],
        intervalIntegral.integral_const_mul, integral_inv_of_pos hXω_pos hX_pos,
        show X / (X / ω) = ω by field_simp [hX_pos.ne', hω_pos.ne']]
    have hle10 : haarAvgShellEnergy c₀ X ω ≤ 1 / 10 := by
      unfold haarAvgShellEnergy
      calc (1 / Real.log ω) * ∫ T₀ in (X / ω)..X, shellEnergySmooth c₀ T₀ / T₀
          ≤ (1 / Real.log ω) * ((1 / 10 : ℝ) * Real.log ω) :=
            mul_le_mul_of_nonneg_left (hmono.trans_eq hinv_eval) (by positivity)
        _ = 1 / 10 := by field_simp [hlogω_pos.ne']
    linarith only [hhaar, hle10]
  obtain ⟨T₀, hT₀, hsm⟩ := hex
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le hXω_pos hT₀.1
  have hunw := shellEnergySmooth_le_two_mul_unweighted (c₀ := c₀) hT₀_pos
  exact ⟨T₀, hT₀, hsm, by linarith only [hsm, hunw]⟩

/-- Concrete non-vacuity witness for `T3D_ShellDischarge` at `c₀ = 1`. -/
example (hRH : RiemannHypothesis) :
    ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∀ ω : ℝ, ω₀ ≤ ω →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            ∃ T₀ ∈ Set.Icc (X / ω) X,
              (1 / 10 : ℝ) ≤ shellEnergySmooth 1 T₀ ∧
              (1 / 20 : ℝ) ≤ shellEnergyUnweighted 1 T₀ :=
  exists_shell_energy_ge_of_rh hRH le_rfl

end HardGapBarrier1.ShellLowerBound
