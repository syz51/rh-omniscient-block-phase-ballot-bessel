/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.ExpSumHelpers

set_option autoImplicit false

/-!
# Kusmin–Landau 1st-Derivative Exponential-Sum Bound (`KusminLandau`)

Pure-Mathlib proof of the Kusmin–Landau bound for the shifted zeta exponential sum
`∑_{M < n ≤ M + N} (n + θ)^{-it}` in the long range `M ≥ 4 |t|`, used in `RichertBound` to close
the tail `4 |t| < m ≤ N / q` of the Dirichlet polynomial for `L(σ + it, χ)`.
-/

namespace BallotBessel.NonPretentious

open Complex Real Finset

/-- **Kusmin–Landau shifted zeta-sum bound (`kusmin_landau_shifted_exp_sum`):**
For `M ≥ 1`, `1 ≤ N ≤ M`, `|t| ≥ 4`, `0 ≤ θ < 1`, and `4 * |t| ≤ M`:
`‖∑ n ∈ Finset.Ioc M (M + N), ((n + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤ 64 * (M : ℝ) / |t|`. -/
theorem kusmin_landau_shifted_exp_sum {M N : ℕ} (hM : 1 ≤ M) (hN1 : 1 ≤ N) (hNM : N ≤ M)
    {t θ : ℝ} (ht : 4 ≤ |t|) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hMt : 4 * |t| ≤ (M : ℝ)) :
    ‖∑ n ∈ Finset.Ioc M (M + N), (((n : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤
      64 * (M : ℝ) / |t| := by
  have ht_pos : 0 < |t| := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set f : ℕ → ℝ := fun n => -(t / (2 * Real.pi)) * Real.log ((n : ℝ) + θ)
  have hterm_eq : ∀ n ∈ Finset.Ioc M (M + N),
      (((n : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I) = eReal (f n) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) + θ := by
      have : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
      ← Complex.ofReal_log hn_pos.le]
    unfold eReal f
    congr 1; push_cast; field_simp [Real.pi_pos.ne']
  rw [Finset.sum_congr rfl hterm_eq]
  set g : ℕ → ℝ := fun n => f (n + 1) - f n
  set w : ℕ → ℂ := fun n => (eReal (g n) - 1)⁻¹
  have hg_bounds : ∀ n ∈ Finset.Ioc M (M + N),
      |t| / (8 * Real.pi * (M : ℝ)) ≤ |g n| ∧ |g n| ≤ |t| / (2 * Real.pi * (M : ℝ)) ∧
      |g n| ≤ 1 / 4 := by
    intro n hn
    have hI := Finset.mem_Ioc.mp hn
    have hn_ge : (M : ℝ) ≤ (n : ℝ) + θ := by
      have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hI.1.le
      linarith
    have hn_le : (n : ℝ) + θ ≤ 3 * (M : ℝ) := by
      have : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (show n ≤ 2 * M by omega)
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hn_pos : 0 < (n : ℝ) + θ := by linarith
    have hg_eq : g n = -(t / (2 * Real.pi)) * Real.log (1 + 1 / ((n : ℝ) + θ)) := by
      dsimp only [g, f]
      have harg : ((n + 1 : ℕ) : ℝ) + θ = ((n : ℝ) + θ) * (1 + 1 / ((n : ℝ) + θ)) := by
        push_cast; field_simp [hn_pos.ne']; ring
      rw [harg, Real.log_mul hn_pos.ne' (by positivity)]; ring
    have hlog_ub : Real.log (1 + 1 / ((n : ℝ) + θ)) ≤ 1 / ((n : ℝ) + θ) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((n : ℝ) + θ) by positivity)]
    have hlog_lb : 1 / (4 * (M : ℝ)) ≤ Real.log (1 + 1 / ((n : ℝ) + θ)) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + θ) / ((n : ℝ) + θ + 1) by positivity)
      have hinv : Real.log (1 + 1 / ((n : ℝ) + θ)) = -Real.log (((n : ℝ) + θ) / ((n : ℝ) + θ + 1)) := by
        rw [← Real.log_inv, inv_div]
        congr 1; field_simp [hn_pos.ne']
      have h2 : 1 - ((n : ℝ) + θ) / ((n : ℝ) + θ + 1) = 1 / ((n : ℝ) + θ + 1) := by
        field_simp [hn_pos.ne']; ring
      have h3 : (n : ℝ) + θ + 1 ≤ 4 * (M : ℝ) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      have h4 : 1 / (4 * (M : ℝ)) ≤ 1 / ((n : ℝ) + θ + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by linarith) h3
      linarith
    have hlog_pos : 0 ≤ Real.log (1 + 1 / ((n : ℝ) + θ)) := by linarith [show 0 ≤ 1 / (4 * (M : ℝ)) by positivity]
    have habs_g : |g n| = |t| / (2 * Real.pi) * Real.log (1 + 1 / ((n : ℝ) + θ)) := by
      rw [hg_eq, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_of_nonneg hlog_pos]
    have hlo : |t| / (8 * Real.pi * (M : ℝ)) ≤ |g n| := by
      rw [habs_g]
      calc |t| / (8 * Real.pi * (M : ℝ)) = |t| / (2 * Real.pi) * (1 / (4 * (M : ℝ))) := by ring
        _ ≤ |t| / (2 * Real.pi) * Real.log (1 + 1 / ((n : ℝ) + θ)) :=
            mul_le_mul_of_nonneg_left hlog_lb (by positivity)
    have hhi : |g n| ≤ |t| / (2 * Real.pi * (M : ℝ)) := by
      rw [habs_g]
      have hinv_le : 1 / ((n : ℝ) + θ) ≤ 1 / (M : ℝ) := div_le_div_of_nonneg_left zero_le_one hM_pos hn_ge
      calc |t| / (2 * Real.pi) * Real.log (1 + 1 / ((n : ℝ) + θ))
          ≤ |t| / (2 * Real.pi) * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (hlog_ub.trans hinv_le) (by positivity)
        _ = |t| / (2 * Real.pi * (M : ℝ)) := by ring
    have hq : |t| / (2 * Real.pi * (M : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_gt_three]
    exact ⟨hlo, hhi, hhi.trans hq⟩
  have hw_norm : ∀ n ∈ Finset.Ioc M (M + N), ‖w n‖ ≤ 2 * Real.pi * (M : ℝ) / |t| := by
    intro n hn
    have hb := hg_bounds n hn
    have hdist : distToInt (g n) = |g n| := by
      have hround0 : round (g n) = 0 := by
        rw [round_eq]
        have hlt1 : g n + 1 / 2 < 1 := by linarith [(abs_le.mp hb.2.2).2]
        have hge0 : 0 ≤ g n + 1 / 2 := by linarith [(abs_le.mp hb.2.2).1]
        exact Int.floor_eq_iff.mpr ⟨by simpa using hge0, by simpa using hlt1⟩
      unfold distToInt; rw [hround0]; simp
    have hden_ge : 4 * (|t| / (8 * Real.pi * (M : ℝ))) ≤ ‖eReal (g n) - 1‖ := by
      have := four_mul_distToInt_le_norm_eReal_sub_one (g n)
      rw [hdist] at this; linarith [hb.1]
    dsimp only [w]; rw [norm_inv]
    calc ‖eReal (g n) - 1‖⁻¹ ≤ (4 * (|t| / (8 * Real.pi * (M : ℝ))))⁻¹ :=
          inv_anti₀ (by positivity) hden_ge
      _ = 2 * Real.pi * (M : ℝ) / |t| := by field_simp [ht_pos.ne', Real.pi_pos.ne', hM_pos.ne']; ring
  have hw_ne : ∀ n ∈ Finset.Ioc M (M + N), eReal (g n) - 1 ≠ 0 := fun n hn h0 => by
    have hb := hg_bounds n hn
    have hdist : distToInt (g n) = |g n| := by
      have hround0 : round (g n) = 0 := by
        rw [round_eq]
        exact Int.floor_eq_iff.mpr ⟨by linarith [(abs_le.mp hb.2.2).1], by linarith [(abs_le.mp hb.2.2).2]⟩
      unfold distToInt; rw [hround0]; simp
    have hge := four_mul_distToInt_le_norm_eReal_sub_one (g n)
    rw [h0, norm_zero, hdist] at hge
    have : 0 < |t| / (8 * Real.pi * (M : ℝ)) := by positivity
    linarith [hb.1]
  have hsbp : ∑ n ∈ Finset.Ioc M (M + N), eReal (f n) =
      w (M + N) * eReal (f (M + N + 1)) - w (M + 1) * eReal (f (M + 1)) +
      ∑ k ∈ Finset.range (N - 1), (w (M + 1 + k) - w (M + 2 + k)) * eReal (f (M + 2 + k)) := by
    have hIoc : ∑ n ∈ Finset.Ioc M (M + N), eReal (f n) =
        ∑ k ∈ Finset.range N, w (M + 1 + k) * (eReal (f (M + 1 + k + 1)) - eReal (f (M + 1 + k))) := by
      have hbij : ∑ n ∈ Finset.Ioc M (M + N), eReal (f n) =
          ∑ k ∈ Finset.range N, eReal (f (M + 1 + k)) := by
        refine Finset.sum_bij (fun n _ => n - (M + 1)) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega
        · intro n₁ h1 n₂ h2 heq; rw [Finset.mem_Ioc] at h1 h2; omega
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨M + 1 + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; rw [Finset.mem_Ioc] at hn; congr 2; omega
      rw [hbij]; refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k < N := Finset.mem_range.mp hk
      have hmem : M + 1 + k ∈ Finset.Ioc M (M + N) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hfac : eReal (f (M + 1 + k + 1)) - eReal (f (M + 1 + k)) =
          (eReal (g (M + 1 + k)) - 1) * eReal (f (M + 1 + k)) := by
        rw [sub_mul, one_mul, ← eReal_add]; congr 2; dsimp only [g]; ring
      rw [hfac, ← mul_assoc]; dsimp only [w]; rw [inv_mul_cancel₀ (hw_ne _ hmem), one_mul]
    rw [hIoc]
    clear hIoc hw_ne hw_norm hg_bounds hNM hterm_eq
    induction N, hN1 using Nat.le_induction with
    | base => simp [mul_sub]
    | succ m hm ih =>
      rw [Finset.sum_range_succ, ih]
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hsub, Finset.sum_range_succ]
      have h1 : M + 1 + (m - 1) = M + m := by omega
      have h2 : M + 2 + (m - 1) = M + m + 1 := by omega
      have h3 : M + 1 + m = M + m + 1 := by omega
      have h4 : M + (m + 1) = M + m + 1 := by omega
      rw [h1, h2, h3, h4]
      ring
  rw [hsbp]
  have hg_diff : ∀ k ∈ Finset.range (N - 1),
      |g (M + 1 + k) - g (M + 2 + k)| = |g (M + 1 + k)| - |g (M + 2 + k)| := by
    intro k hk
    have hpos1 : (0 : ℝ) < ((M + 1 + k : ℕ) : ℝ) + θ := by positivity
    have hpos2 : (0 : ℝ) < ((M + 2 + k : ℕ) : ℝ) + θ := by positivity
    have harg1 : g (M + 1 + k) = -(t / (2 * Real.pi)) * Real.log (1 + 1 / (((M + 1 + k : ℕ) : ℝ) + θ)) := by
      dsimp only [g, f]
      have h1 : ((M + 1 + k + 1 : ℕ) : ℝ) + θ = (((M + 1 + k : ℕ) : ℝ) + θ) * (1 + 1 / (((M + 1 + k : ℕ) : ℝ) + θ)) := by
        push_cast; field_simp [hpos1.ne']; ring
      rw [h1, Real.log_mul hpos1.ne' (by positivity)]; ring
    have harg2 : g (M + 2 + k) = -(t / (2 * Real.pi)) * Real.log (1 + 1 / (((M + 2 + k : ℕ) : ℝ) + θ)) := by
      dsimp only [g, f]
      have h2 : ((M + 2 + k + 1 : ℕ) : ℝ) + θ = (((M + 2 + k : ℕ) : ℝ) + θ) * (1 + 1 / (((M + 2 + k : ℕ) : ℝ) + θ)) := by
        push_cast; field_simp [hpos2.ne']; ring
      rw [h2, Real.log_mul hpos2.ne' (by positivity)]; ring
    have hmono : Real.log (1 + 1 / (((M + 2 + k : ℕ) : ℝ) + θ)) ≤
        Real.log (1 + 1 / (((M + 1 + k : ℕ) : ℝ) + θ)) := by
      apply Real.log_le_log (by positivity)
      have : ((M + 1 + k : ℕ) : ℝ) + θ ≤ ((M + 2 + k : ℕ) : ℝ) + θ := by push_cast; linarith
      linarith [div_le_div_of_nonneg_left zero_le_one hpos1 this]
    have hnn1 : 0 ≤ Real.log (1 + 1 / (((M + 1 + k : ℕ) : ℝ) + θ)) := Real.log_nonneg (by linarith [one_div_pos.mpr hpos1])
    have hnn2 : 0 ≤ Real.log (1 + 1 / (((M + 2 + k : ℕ) : ℝ) + θ)) := Real.log_nonneg (by linarith [one_div_pos.mpr hpos2])
    rw [harg1, harg2, ← mul_sub, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    ring
  have hsum_mid : ‖∑ k ∈ Finset.range (N - 1), (w (M + 1 + k) - w (M + 2 + k)) * eReal (f (M + 2 + k))‖ ≤
      4 * Real.pi ^ 2 * (M : ℝ) / |t| := by
    calc _ ≤ ∑ k ∈ Finset.range (N - 1), ‖(w (M + 1 + k) - w (M + 2 + k)) * eReal (f (M + 2 + k))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (N - 1), (2 * Real.pi * (2 * Real.pi * (M : ℝ) / |t|) ^ 2) *
            (|g (M + 1 + k)| - |g (M + 2 + k)|) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.mp hk
          have hm1 : M + 1 + k ∈ Finset.Ioc M (M + N) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          have hm2 : M + 2 + k ∈ Finset.Ioc M (M + N) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          rw [norm_mul, norm_eReal, mul_one]
          have hsub : w (M + 1 + k) - w (M + 2 + k) =
              w (M + 1 + k) * w (M + 2 + k) * (eReal (g (M + 2 + k)) - eReal (g (M + 1 + k))) := by
            dsimp only [w]
            field_simp [hw_ne _ hm1, hw_ne _ hm2]
            ring
          rw [hsub, norm_mul, norm_mul]
          have h1 := hw_norm _ hm1
          have h2 := hw_norm _ hm2
          have h3 := norm_eReal_sub_le (g (M + 2 + k)) (g (M + 1 + k))
          rw [abs_sub_comm, hg_diff k hk] at h3
          have hprod : ‖w (M + 1 + k)‖ * ‖w (M + 2 + k)‖ ≤ (2 * Real.pi * (M : ℝ) / |t|) ^ 2 := by
            rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          calc ‖w (M + 1 + k)‖ * ‖w (M + 2 + k)‖ * ‖eReal (g (M + 2 + k)) - eReal (g (M + 1 + k))‖
              ≤ (2 * Real.pi * (M : ℝ) / |t|) ^ 2 * (2 * Real.pi * (|g (M + 1 + k)| - |g (M + 2 + k)|)) :=
                mul_le_mul hprod h3 (norm_nonneg _) (by positivity)
            _ = (2 * Real.pi * (2 * Real.pi * (M : ℝ) / |t|) ^ 2) * (|g (M + 1 + k)| - |g (M + 2 + k)|) := by ring
      _ = (2 * Real.pi * (2 * Real.pi * (M : ℝ) / |t|) ^ 2) *
            ∑ k ∈ Finset.range (N - 1), (|g (M + 1 + k)| - |g (M + 2 + k)|) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * Real.pi * (2 * Real.pi * (M : ℝ) / |t|) ^ 2) * (|t| / (2 * Real.pi * (M : ℝ))) := by
          have htele : ∑ k ∈ Finset.range (N - 1), (|g (M + 1 + k)| - |g (M + 2 + k)|) ≤
              |t| / (2 * Real.pi * (M : ℝ)) := by
            have hneg_sum := Finset.sum_range_sub (fun k => -|g (M + 1 + k)|) (N - 1)
            have heq : ∑ k ∈ Finset.range (N - 1), (|g (M + 1 + k)| - |g (M + 2 + k)|) =
                |g (M + 1)| - |g (M + 1 + (N - 1))| := by
              have hcongr : ∑ k ∈ Finset.range (N - 1), (|g (M + 1 + k)| - |g (M + 2 + k)|) =
                  ∑ k ∈ Finset.range (N - 1), (-|g (M + 1 + (k + 1))| - (-|g (M + 1 + k)|)) := by
                refine Finset.sum_congr rfl fun k _ => by
                  rw [show M + 1 + (k + 1) = M + 2 + k by omega]; ring
              rw [hcongr, hneg_sum]; simp; ring
            rw [heq]
            have h1 := (hg_bounds (M + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)).2.1
            linarith [abs_nonneg (g (M + 1 + (N - 1)))]
          exact mul_le_mul_of_nonneg_left htele (by positivity)
      _ = 4 * Real.pi ^ 2 * (M : ℝ) / |t| := by field_simp [Real.pi_pos.ne', ht_pos.ne', hM_pos.ne']; ring
  have hmN : M + N ∈ Finset.Ioc M (M + N) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
  have hm1 : M + 1 ∈ Finset.Ioc M (M + N) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hpi4 : Real.pi < 3.2 := by linarith [Real.pi_lt_d2]
  have htri : ‖w (M + N) * eReal (f (M + N + 1)) - w (M + 1) * eReal (f (M + 1)) +
      ∑ k ∈ Finset.range (N - 1), (w (M + 1 + k) - w (M + 2 + k)) * eReal (f (M + 2 + k))‖ ≤
      (4 * Real.pi + 4 * Real.pi ^ 2) * ((M : ℝ) / |t|) := by
    calc _ ≤ ‖w (M + N) * eReal (f (M + N + 1)) - w (M + 1) * eReal (f (M + 1))‖ +
            ‖∑ k ∈ Finset.range (N - 1), (w (M + 1 + k) - w (M + 2 + k)) * eReal (f (M + 2 + k))‖ :=
          norm_add_le _ _
      _ ≤ (‖w (M + N) * eReal (f (M + N + 1))‖ + ‖w (M + 1) * eReal (f (M + 1))‖) +
            4 * Real.pi ^ 2 * (M : ℝ) / |t| := add_le_add (norm_sub_le _ _) hsum_mid
      _ = (‖w (M + N)‖ + ‖w (M + 1)‖) + 4 * Real.pi ^ 2 * (M : ℝ) / |t| := by
          rw [norm_mul, norm_eReal, mul_one, norm_mul, norm_eReal, mul_one]
      _ ≤ (2 * Real.pi * (M : ℝ) / |t| + 2 * Real.pi * (M : ℝ) / |t|) + 4 * Real.pi ^ 2 * (M : ℝ) / |t| :=
          add_le_add (add_le_add (hw_norm _ hmN) (hw_norm _ hm1)) le_rfl
      _ = (4 * Real.pi + 4 * Real.pi ^ 2) * ((M : ℝ) / |t|) := by ring
  calc _ ≤ (4 * Real.pi + 4 * Real.pi ^ 2) * ((M : ℝ) / |t|) := htri
    _ ≤ 64 * ((M : ℝ) / |t|) :=
        mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
    _ = 64 * (M : ℝ) / |t| := by ring

/-- Discrete Abel partial summation for `∑_{M < n ≤ M+N} (n + θ)^{-(σ + t I)}`. -/
lemma partial_summation_shifted_cpow {M N : ℕ} (hM : 1 ≤ M) (hN1 : 1 ≤ N)
    {σ t θ B : ℝ} (hσ : 0 ≤ σ) (hθ0 : 0 ≤ θ) (hB : 0 ≤ B)
    (hunif : ∀ K : ℕ, 1 ≤ K → K ≤ N →
      ‖∑ n ∈ Finset.Ioc M (M + K), (((n : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M (M + N), (((n : ℝ) + θ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      2 * (M : ℝ) ^ (-σ) * B := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let a : ℕ → ℂ := fun k => ((((M + 1 + k : ℕ) : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)
  let b : ℕ → ℝ := fun k => (((M + 1 + k : ℕ) : ℝ) + θ) ^ (-σ)
  let S : ℕ → ℂ := fun k => ∑ j ∈ Finset.range k, a j
  have hS_bnd : ∀ k : ℕ, 1 ≤ k → k ≤ N → ‖S k‖ ≤ B := by
    intro k hk1 hkN
    have hbij : S k = ∑ n ∈ Finset.Ioc M (M + k), (((n : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I) := by
      dsimp only [S, a]
      refine Finset.sum_bij (fun j _ => M + 1 + j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h; omega
      · intro n hn; rw [Finset.mem_Ioc] at hn
        exact ⟨n - (M + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]; exact hunif k hk1 hkN
  have hterm : ∑ n ∈ Finset.Ioc M (M + N), (((n : ℝ) + θ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      ∑ k ∈ Finset.range N, a k * (b k : ℂ) := by
    refine Finset.sum_bij (fun n _ => n - (M + 1)) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ioc] at hn; exact Finset.mem_range.mpr (by omega)
    · intro n₁ h1 n₂ h2 h; rw [Finset.mem_Ioc] at h1 h2; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨M + 1 + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      have hI := Finset.mem_Ioc.mp hn
      have hidx : M + 1 + (n - (M + 1)) = n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) + θ := by
        have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hI.1.le
        linarith
      dsimp only [a, b]; rw [hidx]
      rw [Complex.ofReal_cpow hn_pos.le,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hn_pos.ne')]
      congr 1; push_cast; ring
  have habel : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range m, a k * (b k : ℂ) =
        S m * (b (m - 1) : ℂ) + ∑ k ∈ Finset.range (m - 1), S (k + 1) * (((b k - b (k + 1) : ℝ) : ℂ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [S]
    | succ m hm ih =>
      rw [Finset.sum_range_succ, ih, show m + 1 - 1 = (m - 1) + 1 by omega, Finset.sum_range_succ]
      have hSm : S (m + 1) = S m + a m := Finset.sum_range_succ a m
      have hidx : m - 1 + 1 = m := by omega
      rw [hSm, hidx]; push_cast; ring
  rw [hterm, habel N hN1]
  have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k => Real.rpow_nonneg (by positivity) _
  have hb_anti : ∀ k : ℕ, b (k + 1) ≤ b k := fun k => by
    dsimp only [b]
    have hpos1 : (0 : ℝ) < ((M + 1 + k : ℕ) : ℝ) + θ := by positivity
    have hle : ((M + 1 + k : ℕ) : ℝ) + θ ≤ ((M + 1 + (k + 1) : ℕ) : ℝ) + θ := by push_cast; linarith
    exact Real.rpow_le_rpow_of_nonpos hpos1 hle (by linarith)
  have hb0_le : b 0 ≤ (M : ℝ) ^ (-σ) := by
    dsimp only [b]
    have hle : (M : ℝ) ≤ ((M + 1 + 0 : ℕ) : ℝ) + θ := by push_cast; linarith
    exact Real.rpow_le_rpow_of_nonpos hM_pos hle (by linarith)
  have hmid : ‖∑ k ∈ Finset.range (N - 1), S (k + 1) * (((b k - b (k + 1) : ℝ) : ℂ))‖ ≤
      (b 0 - b (N - 1)) * B := by
    calc _ ≤ ∑ k ∈ Finset.range (N - 1), ‖S (k + 1) * (((b k - b (k + 1) : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (N - 1), B * (b k - b (k + 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.mp hk
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hb_anti k))]
          exact mul_le_mul_of_nonneg_right (hS_bnd (k + 1) (by omega) (by omega)) (sub_nonneg.mpr (hb_anti k))
      _ = B * ∑ k ∈ Finset.range (N - 1), (b k - b (k + 1)) := (Finset.mul_sum _ _ _).symm
      _ = B * (b 0 - b (N - 1)) := by
          congr 1
          have htele := Finset.sum_range_sub (fun k => -b k) (N - 1)
          have hcongr : ∑ k ∈ Finset.range (N - 1), (b k - b (k + 1)) =
              ∑ k ∈ Finset.range (N - 1), (-b (k + 1) - (-b k)) :=
            Finset.sum_congr rfl fun k _ => by ring
          rw [hcongr, htele]; ring
      _ = (b 0 - b (N - 1)) * B := mul_comm _ _
  have hhead : ‖S N * (b (N - 1) : ℂ)‖ ≤ b (N - 1) * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nn _), mul_comm]
    exact mul_le_mul_of_nonneg_left (hS_bnd N hN1 le_rfl) (hb_nn _)
  calc ‖S N * (b (N - 1) : ℂ) + ∑ k ∈ Finset.range (N - 1), S (k + 1) * (((b k - b (k + 1) : ℝ) : ℂ))‖
      ≤ ‖S N * (b (N - 1) : ℂ)‖ + ‖∑ k ∈ Finset.range (N - 1), S (k + 1) * (((b k - b (k + 1) : ℝ) : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ b (N - 1) * B + (b 0 - b (N - 1)) * B := add_le_add hhead hmid
    _ = b 0 * B := by ring
    _ ≤ (M : ℝ) ^ (-σ) * B := mul_le_mul_of_nonneg_right hb0_le hB
    _ ≤ 2 * (M : ℝ) ^ (-σ) * B := by
        have : 0 ≤ (M : ℝ) ^ (-σ) * B := mul_nonneg (Real.rpow_nonneg hM_pos.le _) hB
        linarith

/-- Non-vacuity witness for `KusminLandau`. -/
example :
    ‖∑ n ∈ Finset.Ioc (16 : ℕ) 17, (((n : ℝ) + 0 : ℝ) : ℂ) ^ (-(4 : ℂ) * I)‖ ≤
      64 * (16 : ℝ) / |(4 : ℝ)| :=
  kusmin_landau_shifted_exp_sum (M := 16) (N := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num)

end BallotBessel.NonPretentious
