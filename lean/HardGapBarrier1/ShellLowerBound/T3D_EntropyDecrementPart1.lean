/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_EntropyCore
import HardGapBarrier1.ShellLowerBound.T3D_CRTHoeffding
import HardGapBarrier1.ShellLowerBound.T3D_PrimeFourthMomentPart2
import HardGapBarrier1.ShellLowerBound.T3D_HaarFactorization
import FormalMath.Zeta23.FromPNTPlus.Mertens

set_option autoImplicit false

/-!
# Track 3D — Entropy Decrement Logarithmic Measure & Prime-Averaging (`T3D_EntropyDecrementPart1`)

Pure-Mathlib logarithmic-measure foundations for Tao15 §§2–3:
1. `logRange`, `logNorm`, `logPMF`, `logNorm_bounds`, `logPMF_isFinPMF`.
2. `logExpect_shift_diff`: approximate translation invariance `O(M * h / (X / ω))` (Tao15 Lemma 2.5).
3. `logExpect_dilate_diff`: approximate prime dilation invariance `O(M * (log p + 2) / log ω)`.
4. `logExpect_mod_eq`: approximate equidistribution mod `P` with error `O(P / (X / ω))`.
5. `exists_dyadic_prime_sum_ge`: dyadic prime-reciprocal lower bound `≥ 1 / (5 * log H)` via
   `Mertens.sum_mangoldt_div_eq_log` and elementary `Real.sqrt` prime-power telescoping.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real

/-- Logarithmic averaging domain `Ioc ⌊X / ω⌋₊ ⌊X⌋₊`. -/
noncomputable def logRange (X ω : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊

/-- Normalization constant `∑_{n ∈ (X/ω, X]} 1 / n`. -/
noncomputable def logNorm (X ω : ℝ) : ℝ :=
  ∑ n ∈ logRange X ω, (1 : ℝ) / (n : ℝ)

/-- Logarithmic probability mass function `w(n) = (1 / n) / logNorm X ω`. -/
noncomputable def logPMF (X ω : ℝ) (n : ℕ) : ℝ :=
  ((1 : ℝ) / (n : ℝ)) / logNorm X ω

/-- Tight telescoping harmonic bounds:
`log((B + 1) / (A + 1)) ≤ ∑_{n ∈ Ioc A B} 1 / n ≤ log(B / A)` for `1 ≤ A ≤ B`. -/
lemma sum_inv_Ioc_bounds {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log (((B + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ)) ≤ ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (n : ℝ) ∧
    ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (n : ℝ) ≤ Real.log ((B : ℝ) / (A : ℝ)) := by
  have hstep_lo : ∀ n : ℕ, 1 ≤ n →
      Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (1 : ℝ) / (n : ℝ) := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 := by push_cast; field_simp [hn_pos.ne']; ring
    rw [h1]
    have hlog := Real.log_le_log (by positivity) (Real.add_one_le_exp (1 / (n : ℝ)))
    rw [Real.log_exp] at hlog; exact hlog
  have hstep_hi : ∀ n : ℕ, 1 ≤ n →
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hn1_pos.ne']; ring
    have hexp : 1 - 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((n + 1 : ℕ) : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / ((n + 1 : ℕ) : ℝ)))]
    have hlog := Real.log_le_log (by rw [← h1]; positivity) hexp
    rw [Real.log_exp, ← h1, Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
    rw [Real.log_div hn1_pos.ne' hn_pos.ne']; linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
  induction d with
  | zero =>
    simp only [Nat.add_zero, Finset.Ioc_self, Finset.sum_empty]
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
    rw [div_self (by positivity), div_self hA_pos.ne', Real.log_one]; exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih (by omega)
    have hsplit : Finset.Ioc A (A + (k + 1)) = insert (A + k + 1) (Finset.Ioc A (A + k)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : A + k + 1 ∉ Finset.Ioc A (A + k) := by simp only [Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
    have hAk_pos : (0 : ℝ) < ((A + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < A + k)
    have hAk1_pos : (0 : ℝ) < ((A + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < A + k + 1)
    have hlog_lo : Real.log (((A + (k + 1) + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ)) =
        Real.log (((A + k + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ)) +
        Real.log (((A + k + 1 + 1 : ℕ) : ℝ) / ((A + k + 1 : ℕ) : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; push_cast; field_simp [(by positivity : (A : ℝ) + 1 ≠ 0), hAk1_pos.ne']; ring
    have hlog_hi : Real.log (((A + (k + 1) : ℕ) : ℝ) / (A : ℝ)) =
        Real.log (((A + k : ℕ) : ℝ) / (A : ℝ)) +
        Real.log (((A + k + 1 : ℕ) : ℝ) / ((A + k : ℕ) : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; push_cast; field_simp [hA_pos.ne', hAk_pos.ne']; ring
    exact ⟨by rw [hlog_lo]; linarith [hstep_lo (A + k + 1) (by omega)],
           by rw [hlog_hi]; linarith [hstep_hi (A + k) (by omega)]⟩

/-- Tight harmonic bounds `Real.log ω - 1 ≤ logNorm X ω ≤ Real.log ω + 1` and `log ω / 2 ≤ logNorm X ω`. -/
lemma logNorm_bounds {X ω : ℝ} (hω : 4 ≤ ω) (hX : 16 * ω ≤ X) :
    Real.log ω - 1 ≤ logNorm X ω ∧
    logNorm X ω ≤ Real.log ω + 1 ∧
    Real.log ω / 2 ≤ logNorm X ω ∧
    0 < logNorm X ω := by
  have hω_pos : 0 < ω := by linarith
  have hXω_ge16 : 16 ≤ X / ω := (le_div_iff₀ hω_pos).mpr hX
  have hX_pos : 0 < X := by nlinarith
  have hA_ge16 : 16 ≤ ⌊X / ω⌋₊ := Nat.le_floor hXω_ge16
  have hAB : ⌊X / ω⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (div_le_self hX_pos.le (by linarith))
  obtain ⟨hlo, hhi⟩ := sum_inv_Ioc_bounds (by omega : 1 ≤ ⌊X / ω⌋₊) hAB
  have hA_lo : (15 / 16 : ℝ) * (X / ω) ≤ (⌊X / ω⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (X / ω); linarith
  have hA_hi : ((⌊X / ω⌋₊ + 1 : ℕ) : ℝ) ≤ (17 / 16 : ℝ) * (X / ω) := by
    have := Nat.floor_le (show 0 ≤ X / ω by linarith); push_cast; linarith
  have hB_lo : X ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one X; push_cast; linarith
  have hB_hi : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hlog_ratio_lo : Real.log ω - 1 / 4 ≤ Real.log (((⌊X⌋₊ + 1 : ℕ) : ℝ) / ((⌊X / ω⌋₊ + 1 : ℕ) : ℝ)) := by
    have hquot : (16 / 17 : ℝ) * ω ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) / ((⌊X / ω⌋₊ + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc (16 / 17 : ℝ) * ω * ((⌊X / ω⌋₊ + 1 : ℕ) : ℝ)
          ≤ (16 / 17 : ℝ) * ω * ((17 / 16 : ℝ) * (X / ω)) := mul_le_mul_of_nonneg_left hA_hi (by positivity)
        _ = X := by field_simp [hω_pos.ne']
        _ ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := hB_lo
    have h1 := Real.log_le_log (by positivity) hquot
    rw [Real.log_mul (by norm_num) hω_pos.ne'] at h1
    have hlog1617 : -(1 / 4 : ℝ) ≤ Real.log (16 / 17 : ℝ) := by
      have h2 := Real.log_le_log (by norm_num) (Real.add_one_le_exp (1 / 16 : ℝ))
      rw [Real.log_exp] at h2
      have h3 : (16 / 17 : ℝ) = (17 / 16 : ℝ)⁻¹ := by norm_num
      rw [h3, Real.log_inv]; linarith
    linarith
  have hlog_ratio_hi : Real.log ((⌊X⌋₊ : ℝ) / (⌊X / ω⌋₊ : ℝ)) ≤ Real.log ω + 1 / 4 := by
    have hquot : (⌊X⌋₊ : ℝ) / (⌊X / ω⌋₊ : ℝ) ≤ (16 / 15 : ℝ) * ω := by
      rw [div_le_iff₀ (by positivity)]
      calc (⌊X⌋₊ : ℝ) ≤ X := hB_hi
        _ = (16 / 15 : ℝ) * ω * ((15 / 16 : ℝ) * (X / ω)) := by field_simp [hω_pos.ne']
        _ ≤ (16 / 15 : ℝ) * ω * (⌊X / ω⌋₊ : ℝ) := mul_le_mul_of_nonneg_left hA_lo (by positivity)
    have hflA_pos : (0 : ℝ) < (⌊X / ω⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊X / ω⌋₊)
    have hflB_pos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊X⌋₊)
    have h1 := Real.log_le_log (div_pos hflB_pos hflA_pos) hquot
    rw [Real.log_mul (by norm_num) hω_pos.ne'] at h1
    have hlog1615 : Real.log (16 / 15 : ℝ) ≤ 1 / 4 := by
      have h2 := Real.log_le_log (by norm_num) (Real.add_one_le_exp (1 / 15 : ℝ))
      rw [Real.log_exp] at h2; linarith
    linarith
  have hlogω_ge1 : 1 ≤ Real.log ω := by
    have h4 : Real.log 4 ≤ Real.log ω := Real.log_le_log (by norm_num) hω
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hd9 := Real.log_two_gt_d9
    linarith
  unfold logNorm logRange
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `logPMF X ω` is a probability mass function on `logRange X ω`. -/
lemma logPMF_isFinPMF {X ω : ℝ} (hω : 4 ≤ ω) (hX : 16 * ω ≤ X) :
    IsFinPMF (logRange X ω) (logPMF X ω) := by
  have hZ := (logNorm_bounds hω hX).2.2.2
  refine ⟨fun n _ => div_nonneg (by positivity) hZ.le, ?_⟩
  unfold logPMF
  rw [← Finset.sum_div]
  exact div_self hZ.ne'

/-- **Approximate Translation Invariance (Tao15 Lemma 2.5):**
For `4 ≤ ω`, `16 * ω ≤ X`, `|f n| ≤ M`, and any shift `h : ℕ`:
`|∑_{n ∈ logRange X ω} logPMF X ω n * f (n + h) - ∑_{n ∈ logRange X ω} logPMF X ω n * f n| ≤ 16 * M * h / (X / ω)`. -/
lemma logExpect_shift_diff {X ω M : ℝ} {h : ℕ} (f : ℕ → ℝ)
    (hω : 4 ≤ ω) (hX : 16 * ω ≤ X) (hM : 0 ≤ M) (hf : ∀ n, |f n| ≤ M) :
    |(∑ n ∈ logRange X ω, logPMF X ω n * f (n + h)) -
      (∑ n ∈ logRange X ω, logPMF X ω n * f n)| ≤ 16 * M * (h : ℝ) / (X / ω) := by
  have hω_pos : 0 < ω := by linarith
  have hXω_ge16 : 16 ≤ X / ω := (le_div_iff₀ hω_pos).mpr hX
  have hXω_pos : 0 < X / ω := by linarith
  have hpmf := logPMF_isFinPMF hω hX
  by_cases hh_big : X / ω ≤ 4 * (h : ℝ)
  · -- Trivial bound `≤ 2 * M ≤ 16 * M * h / (X / ω)`
    have hE_le : ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ M) → |∑ n ∈ logRange X ω, logPMF X ω n * g n| ≤ M := fun g hg => by
      calc |∑ n ∈ logRange X ω, logPMF X ω n * g n|
          ≤ ∑ n ∈ logRange X ω, |logPMF X ω n * g n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ logRange X ω, logPMF X ω n * M := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [abs_mul, abs_of_nonneg (hpmf.1 n hn)]
            exact mul_le_mul_of_nonneg_left (hg n) (hpmf.1 n hn)
        _ = (∑ n ∈ logRange X ω, logPMF X ω n) * M := (Finset.sum_mul ..).symm
        _ = M := by rw [hpmf.2, one_mul]
    have h1 := hE_le (fun n => f (n + h)) (fun n => hf (n + h))
    have h2 := hE_le f hf
    have htr : |(∑ n ∈ logRange X ω, logPMF X ω n * f (n + h)) -
        (∑ n ∈ logRange X ω, logPMF X ω n * f n)| ≤ 2 * M := by
      calc _ ≤ |∑ n ∈ logRange X ω, logPMF X ω n * f (n + h)| + |∑ n ∈ logRange X ω, logPMF X ω n * f n| := abs_sub _ _
        _ ≤ M + M := add_le_add h1 h2
        _ = 2 * M := by ring
    refine htr.trans ?_
    rw [le_div_iff₀ hXω_pos]; nlinarith only [hM, hh_big]
  · -- Small shift `4 * h < X / ω`: reindex `m = n + h` and telescope `1/(m - h) - 1/m`
    push Not at hh_big
    set A : ℕ := ⌊X / ω⌋₊
    set B : ℕ := ⌊X⌋₊
    have hA_ge16 : 16 ≤ A := Nat.le_floor hXω_ge16
    have hA_gt2h : 2 * h < A := by
      have h1 : 4 * (h : ℝ) < X / ω := hh_big
      have h2 : (X / ω) - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (X / ω)]
      have h3 : (2 * h : ℝ) < (A : ℝ) := by linarith
      exact_mod_cast h3
    have hB_ge : A + h ≤ B := by
      have h1 : 4 * (X / ω) ≤ X := by
        calc 4 * (X / ω) ≤ ω * (X / ω) := mul_le_mul_of_nonneg_right hω (by positivity)
          _ = X := mul_div_cancel₀ X hω_pos.ne'
      have h2 : (A : ℝ) + (h : ℝ) ≤ X := by
        have := Nat.floor_le (show 0 ≤ X / ω by linarith); linarith
      exact Nat.le_floor (by push_cast; linarith)
    have hZ_ge : (1 / 2 : ℝ) ≤ logNorm X ω := by
      have hb := (logNorm_bounds hω hX).2.2.1
      have hlog4 : 1 ≤ Real.log ω := by
        have := Real.log_le_log (by norm_num) hω
        have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        linarith [Real.log_two_gt_d9]
      linarith
    have hZ_pos : 0 < logNorm X ω := by linarith
    -- Rewrite the shifted sum over `m ∈ Ioc (A + h) (B + h)`
    have hreidx : ∑ n ∈ logRange X ω, ((1 : ℝ) / (n : ℝ)) * f (n + h) =
        ∑ m ∈ Finset.Ioc (A + h) (B + h), ((1 : ℝ) / ((m - h : ℕ) : ℝ)) * f m := by
      unfold logRange
      refine Finset.sum_bij (fun n _ => n + h) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ioc] at hn ⊢; omega
      · intro n₁ _ n₂ _ heq; omega
      · intro m hm; simp only [Finset.mem_Ioc] at hm
        exact ⟨m - h, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; rw [Nat.add_sub_cancel]
    have hsplit1 : ∑ m ∈ Finset.Ioc (A + h) (B + h), ((1 : ℝ) / ((m - h : ℕ) : ℝ)) * f m =
        (∑ m ∈ Finset.Ioc (A + h) B, ((1 : ℝ) / ((m - h : ℕ) : ℝ)) * f m) +
        (∑ m ∈ Finset.Ioc B (B + h), ((1 : ℝ) / ((m - h : ℕ) : ℝ)) * f m) := by
      have hun : Finset.Ioc (A + h) B ∪ Finset.Ioc B (B + h) = Finset.Ioc (A + h) (B + h) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Ioc (A + h) B) (Finset.Ioc B (B + h)) :=
        Finset.disjoint_left.mpr fun m h1 h2 => by
          have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [← hun, Finset.sum_union hdisj]
    have hsplit2 : ∑ m ∈ logRange X ω, ((1 : ℝ) / (m : ℝ)) * f m =
        (∑ m ∈ Finset.Ioc A (A + h), ((1 : ℝ) / (m : ℝ)) * f m) +
        (∑ m ∈ Finset.Ioc (A + h) B, ((1 : ℝ) / (m : ℝ)) * f m) := by
      unfold logRange
      have hun : Finset.Ioc A (A + h) ∪ Finset.Ioc (A + h) B = Finset.Ioc A B := by
        ext m; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Ioc A (A + h)) (Finset.Ioc (A + h) B) :=
        Finset.disjoint_left.mpr fun m h1 h2 => by
          have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [← hun, Finset.sum_union hdisj]
    -- Bound the three pieces (overlap weight diff, upper boundary, lower boundary)
    have hA_lo : (1 / 2 : ℝ) * (X / ω) ≤ (A : ℝ) := by linarith [Nat.lt_floor_add_one (X / ω)]
    have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
    have hoverlap : |∑ m ∈ Finset.Ioc (A + h) B, (((1 : ℝ) / ((m - h : ℕ) : ℝ)) - (1 : ℝ) / (m : ℝ)) * f m| ≤
        4 * M * (h : ℝ) / (X / ω) := by
      calc _ ≤ ∑ m ∈ Finset.Ioc (A + h) B, |(((1 : ℝ) / ((m - h : ℕ) : ℝ)) - (1 : ℝ) / (m : ℝ)) * f m| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc (A + h) B, (2 * M * (h : ℝ)) * ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hI := Finset.mem_Ioc.mp hm
            have hm_gt : A + h < m := hI.1
            have hmh_pos : (0 : ℝ) < ((m - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - h)
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
            have hdiff_nn : 0 ≤ (1 : ℝ) / ((m - h : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le hmh_pos (by exact_mod_cast Nat.sub_le m h))
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            have hdiff_eq : (1 : ℝ) / ((m - h : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) =
                (h : ℝ) / (((m - h : ℕ) : ℝ) * (m : ℝ)) := by
              have hsub : ((m - h : ℕ) : ℝ) = (m : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
              rw [hsub]; field_simp [hm_pos.ne', (by linarith [hmh_pos, hsub] : (m : ℝ) - (h : ℝ) ≠ 0)]; ring
            have htele_eq : (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) =
                1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
              have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
              rw [hsub]; field_simp [hm_pos.ne', (by linarith [hm1_pos, hsub] : (m : ℝ) - 1 ≠ 0)]; ring
            have hmh_ge : ((m - 1 : ℕ) : ℝ) / 2 ≤ ((m - h : ℕ) : ℝ) := by
              have h1 : m - 1 ≤ 2 * (m - h) := by omega
              have h2 : ((m - 1 : ℕ) : ℝ) ≤ 2 * ((m - h : ℕ) : ℝ) := by exact_mod_cast h1
              linarith
            have hbound : (1 : ℝ) / ((m - h : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) ≤
                2 * (h : ℝ) * ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) := by
              rw [hdiff_eq, htele_eq]
              calc (h : ℝ) / (((m - h : ℕ) : ℝ) * (m : ℝ))
                  ≤ (h : ℝ) / ((((m - 1 : ℕ) : ℝ) / 2) * (m : ℝ)) :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg h) (by positivity)
                      (mul_le_mul_of_nonneg_right hmh_ge hm_pos.le)
                _ = 2 * (h : ℝ) * (1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ))) := by ring
            have htele_nn : 0 ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le hm1_pos (by exact_mod_cast Nat.sub_le m 1))
            calc _ ≤ (2 * (h : ℝ) * ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ))) * M :=
                  mul_le_mul hbound (hf m) (abs_nonneg _) (mul_nonneg (by positivity) htele_nn)
              _ = _ := by ring
        _ = (2 * M * (h : ℝ)) * ∑ m ∈ Finset.Ioc (A + h) B, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) :=
            (Finset.mul_sum ..).symm
        _ ≤ (2 * M * (h : ℝ)) * (1 / (A : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hclean : ∀ d : ℕ, ∑ m ∈ Finset.Ioc (A + h) (A + h + d),
                ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) =
                (1 : ℝ) / ((A + h : ℕ) : ℝ) - (1 : ℝ) / ((A + h + d : ℕ) : ℝ) := fun d => by
              induction d with
              | zero => simp
              | succ d' ihd =>
                have hs' : Finset.Ioc (A + h) (A + h + (d' + 1)) = insert (A + h + d' + 1) (Finset.Ioc (A + h) (A + h + d')) := by
                  ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                have hni' : A + h + d' + 1 ∉ Finset.Ioc (A + h) (A + h + d') := by simp only [Finset.mem_Ioc]; omega
                rw [hs', Finset.sum_insert hni', ihd, show A + h + d' + 1 - 1 = A + h + d' by omega,
                    show A + h + (d' + 1) = A + h + d' + 1 by omega]; ring
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hB_ge
            rw [hk, hclean k]
            have hle1 : (1 : ℝ) / ((A + h : ℕ) : ℝ) - (1 : ℝ) / ((A + h + k : ℕ) : ℝ) ≤ (1 : ℝ) / ((A + h : ℕ) : ℝ) := by
              linarith [show (0 : ℝ) ≤ 1 / ((A + h + k : ℕ) : ℝ) by positivity]
            exact hle1.trans (one_div_le_one_div_of_le hA_pos (by exact_mod_cast Nat.le_add_right A h))
        _ ≤ (2 * M * (h : ℝ)) * (2 / (X / ω)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ hA_pos hXω_pos]; linarith
        _ = 4 * M * (h : ℝ) / (X / ω) := by ring
    have hbd_lo : |∑ m ∈ Finset.Ioc A (A + h), ((1 : ℝ) / (m : ℝ)) * f m| ≤ 2 * M * (h : ℝ) / (X / ω) := by
      calc _ ≤ ∑ m ∈ Finset.Ioc A (A + h), |((1 : ℝ) / (m : ℝ)) * f m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Ioc A (A + h), ((1 : ℝ) / (A : ℝ)) * M := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul (one_div_le_one_div_of_le hA_pos (by exact_mod_cast (Finset.mem_Ioc.mp hm).1.le))
              (hf m) (abs_nonneg _) (by positivity)
        _ = (h : ℝ) * (((1 : ℝ) / (A : ℝ)) * M) := by
            rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
        _ ≤ (h : ℝ) * ((2 / (X / ω)) * M) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hM) (Nat.cast_nonneg h)
            rw [div_le_div_iff₀ hA_pos hXω_pos]; linarith
        _ = 2 * M * (h : ℝ) / (X / ω) := by ring
    have hbd_hi : |∑ m ∈ Finset.Ioc B (B + h), ((1 : ℝ) / ((m - h : ℕ) : ℝ)) * f m| ≤ 2 * M * (h : ℝ) / (X / ω) := by
      calc _ ≤ ∑ m ∈ Finset.Ioc B (B + h), |((1 : ℝ) / ((m - h : ℕ) : ℝ)) * f m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Ioc B (B + h), ((1 : ℝ) / (A : ℝ)) * M := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hI := Finset.mem_Ioc.mp hm
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul (one_div_le_one_div_of_le hA_pos (by exact_mod_cast (by omega : A ≤ m - h)))
              (hf m) (abs_nonneg _) (by positivity)
        _ = (h : ℝ) * (((1 : ℝ) / (A : ℝ)) * M) := by
            rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
        _ ≤ (h : ℝ) * ((2 / (X / ω)) * M) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hM) (Nat.cast_nonneg h)
            rw [div_le_div_iff₀ hA_pos hXω_pos]; linarith
        _ = 2 * M * (h : ℝ) / (X / ω) := by ring
    set S₁ : ℝ := ∑ m ∈ Finset.Ioc (A + h) B, (((1 : ℝ) / ((m - h : ℕ) : ℝ)) - (1 : ℝ) / (m : ℝ)) * f m
    set S₂ : ℝ := ∑ m ∈ Finset.Ioc B (B + h), ((1 : ℝ) / ((m - h : ℕ) : ℝ)) * f m
    set S₃ : ℝ := ∑ m ∈ Finset.Ioc A (A + h), ((1 : ℝ) / (m : ℝ)) * f m
    have hnum_eq : (∑ n ∈ logRange X ω, logPMF X ω n * f (n + h)) -
        (∑ n ∈ logRange X ω, logPMF X ω n * f n) = (S₁ + S₂ - S₃) / logNorm X ω := by
      have hmul1 : ∑ n ∈ logRange X ω, logPMF X ω n * f (n + h) =
          (∑ n ∈ logRange X ω, ((1 : ℝ) / (n : ℝ)) * f (n + h)) / logNorm X ω := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n _ => by unfold logPMF; ring
      have hmul2 : ∑ n ∈ logRange X ω, logPMF X ω n * f n =
          (∑ n ∈ logRange X ω, ((1 : ℝ) / (n : ℝ)) * f n) / logNorm X ω := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n _ => by unfold logPMF; ring
      rw [hmul1, hmul2, ← sub_div]; congr 1
      rw [hreidx, hsplit1, hsplit2]
      have hsub : (∑ m ∈ Finset.Ioc (A + h) B, ((1 : ℝ) / ((m - h : ℕ) : ℝ)) * f m) -
          (∑ m ∈ Finset.Ioc (A + h) B, ((1 : ℝ) / (m : ℝ)) * f m) = S₁ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    rw [hnum_eq, abs_div, abs_of_pos hZ_pos]
    have htop : |S₁ + S₂ - S₃| ≤ 8 * M * (h : ℝ) / (X / ω) := by
      have h1 : |S₁ + S₂ - S₃| ≤ |S₁ + S₂| + |S₃| := abs_sub (S₁ + S₂) S₃
      have h2 : |S₁ + S₂| ≤ |S₁| + |S₂| := abs_add_le S₁ S₂
      change |S₁| ≤ 4 * M * (h : ℝ) / (X / ω) at hoverlap
      change |S₂| ≤ 2 * M * (h : ℝ) / (X / ω) at hbd_hi
      change |S₃| ≤ 2 * M * (h : ℝ) / (X / ω) at hbd_lo
      have hsum : 4 * M * (h : ℝ) / (X / ω) + 2 * M * (h : ℝ) / (X / ω) + 2 * M * (h : ℝ) / (X / ω) =
          8 * M * (h : ℝ) / (X / ω) := by ring
      linarith only [h1, h2, hoverlap, hbd_hi, hbd_lo, hsum]
    calc _ ≤ (8 * M * (h : ℝ) / (X / ω)) / (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) htop (by norm_num) hZ_ge
      _ = 16 * M * (h : ℝ) / (X / ω) := by ring

/-- **Approximate Equidistribution mod `P` under `logPMF`:**
Follows in 10 lines from `logExpect_shift_diff` by averaging `1_{(n + j) % P = a}` over `j < P`. -/
lemma logExpect_mod_eq {X ω : ℝ} {P a : ℕ} (hω : 4 ≤ ω) (hX : 16 * ω ≤ X)
    (hP : 1 ≤ P) (ha : a < P) :
    |(∑ n ∈ (logRange X ω).filter (fun n => n % P = a), logPMF X ω n) - 1 / (P : ℝ)| ≤
      16 * (P : ℝ) / (X / ω) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hpmf := logPMF_isFinPMF hω hX
  let ind : ℕ → ℝ := fun n => if n % P = a then 1 else 0
  have hind_bd : ∀ n, |ind n| ≤ 1 := fun n => by dsimp only [ind]; split_ifs <;> norm_num
  have hsum_j : ∑ j ∈ Finset.range P, ∑ n ∈ logRange X ω, logPMF X ω n * ind (n + j) = 1 := by
    rw [Finset.sum_comm]
    have hinner : ∀ n : ℕ, ∑ j ∈ Finset.range P, logPMF X ω n * ind (n + j) = logPMF X ω n := fun n => by
      rw [← Finset.mul_sum]
      have h1 : ∑ j ∈ Finset.range P, ind (n + j) = 1 := by
        set j₀ : ℕ := (a + P - n % P) % P
        have hj₀_mem : j₀ ∈ Finset.range P := Finset.mem_range.mpr (Nat.mod_lt _ hP)
        rw [Finset.sum_eq_single j₀]
        · dsimp only [ind]
          have hmod : (n + j₀) % P = a := by
            have hlt : n % P < P := Nat.mod_lt n hP
            dsimp only [j₀]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mod]
            have heq : n % P + (a + P - n % P) = a + P := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
          simp [hmod]
        · intro j hj hne
          dsimp only [ind]
          have hne_mod : (n + j) % P ≠ a := by
            intro heq; apply hne
            have hj_lt : j < P := Finset.mem_range.mp hj
            have hlt : n % P < P := Nat.mod_lt n hP
            dsimp only [j₀]
            have h1 : (n % P + j) % P = a := by
              rw [Nat.mod_add_mod]; exact heq
            by_cases hle : n % P + j < P
            · rw [Nat.mod_eq_of_lt hle] at h1
              have : a + P - n % P = j + P := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
            · have h2 : n % P + j - P < P := by omega
              have h3 : n % P + j = (n % P + j - P) + P := by omega
              rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt h2] at h1
              have : a + P - n % P = j := by omega
              rw [this, Nat.mod_eq_of_lt hj_lt]
          simp [hne_mod]
        · intro hnot; exact absurd hj₀_mem hnot
      rw [h1, mul_one]
    simp_rw [hinner]; exact hpmf.2
  have hfilt : ∑ n ∈ (logRange X ω).filter (fun n => n % P = a), logPMF X ω n =
      ∑ n ∈ logRange X ω, logPMF X ω n * ind n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by dsimp only [ind]; split_ifs <;> ring
  rw [hfilt]
  set E₀ : ℝ := ∑ n ∈ logRange X ω, logPMF X ω n * ind n
  have hdiff_P : |(P : ℝ) * E₀ - 1| ≤ (P : ℝ) * (16 * (P : ℝ) / (X / ω)) := by
    have hrew : (P : ℝ) * E₀ - 1 =
        ∑ j ∈ Finset.range P, (E₀ - ∑ n ∈ logRange X ω, logPMF X ω n * ind (n + j)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_j]
    rw [hrew]
    calc _ ≤ ∑ j ∈ Finset.range P, |E₀ - ∑ n ∈ logRange X ω, logPMF X ω n * ind (n + j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range P, (16 * (P : ℝ) / (X / ω)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_sub_comm]
          have h1 := logExpect_shift_diff ind hω hX zero_le_one hind_bd (h := j)
          have hjP : (j : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
          have hXω_pos : 0 < X / ω := by linarith [(le_div_iff₀ (by linarith : 0 < ω)).mpr hX]
          calc _ ≤ 16 * 1 * (j : ℝ) / (X / ω) := h1
            _ ≤ 16 * (P : ℝ) / (X / ω) := by
                rw [mul_one]; exact div_le_div_of_nonneg_right (by linarith) hXω_pos.le
      _ = (P : ℝ) * (16 * (P : ℝ) / (X / ω)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have heq : E₀ - 1 / (P : ℝ) = ((P : ℝ) * E₀ - 1) / (P : ℝ) := by field_simp [hP_pos.ne']
  rw [heq, abs_div, abs_of_pos hP_pos]
  exact (div_le_iff₀' hP_pos).mpr hdiff_P

/-- **Approximate Dilation Invariance (Tao15 Lemma 2.5):**
For `4 ≤ ω`, `16 * ω ≤ X`, `1 ≤ p`, and `|f n| ≤ M`:
`|∑_{n ∈ logRange X ω} logPMF X ω n * f (p * n) - p * ∑_{m ∈ logRange X ω, p ∣ m} logPMF X ω m * f m| ≤ 4 * M * (log p + 2) / log ω`. -/
lemma logExpect_dilate_diff {X ω M : ℝ} {p : ℕ} (f : ℕ → ℝ)
    (hω : 4 ≤ ω) (hX : 16 * ω ≤ X) (hp : 1 ≤ p) (hM : 0 ≤ M) (hf : ∀ n, |f n| ≤ M) :
    |(∑ n ∈ logRange X ω, logPMF X ω n * f (p * n)) -
      (p : ℝ) * ∑ m ∈ (logRange X ω).filter (fun m => p ∣ m), logPMF X ω m * f m| ≤
      4 * M * (Real.log (p : ℝ) + 2) / Real.log ω := by
  have hω_pos : 0 < ω := by linarith
  have hXω_ge16 : 16 ≤ X / ω := (le_div_iff₀ hω_pos).mpr hX
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hZ_ge : Real.log ω / 2 ≤ logNorm X ω := (logNorm_bounds hω hX).2.2.1
  have hZ_pos : 0 < logNorm X ω := (logNorm_bounds hω hX).2.2.2
  have hlogω_pos : 0 < Real.log ω := Real.log_pos (by linarith)
  set A : ℕ := ⌊X / ω⌋₊
  set B : ℕ := ⌊X⌋₊
  have hA_ge16 : 16 ≤ A := Nat.le_floor hXω_ge16
  have hAB : A ≤ B := Nat.floor_mono (div_le_self (by nlinarith) (by linarith))
  -- Rewrite the `m` sum via `m = p * n` over `n ∈ Ioc (A / p) (B / p)`
  have hbij : (p : ℝ) * ∑ m ∈ (logRange X ω).filter (fun m => p ∣ m), ((1 : ℝ) / (m : ℝ)) * f m =
      ∑ n ∈ Finset.Ioc (A / p) (B / p), ((1 : ℝ) / (n : ℝ)) * f (p * n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m / p) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [logRange, Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
      obtain ⟨k, rfl⟩ := hm.2
      rw [Nat.mul_div_cancel_left k hp]
      exact ⟨Nat.div_lt_of_lt_mul (by linarith [hm.1.1]), (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact hm.1.2)⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      refine ⟨p * n, ?_, Nat.mul_div_cancel_left n hp⟩
      simp only [logRange, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p n⟩
      · have h1 := Nat.div_add_mod A p
        have h2 := Nat.mod_lt A hp
        have h3 : p * (A / p + 1) ≤ p * n := Nat.mul_le_mul_left p hn.1
        nlinarith
      · rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hn.2
    · intro m hm
      have hdvd := (Finset.mem_filter.mp hm).2
      have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hdvd
      have hm_cast : (m : ℝ) = (p : ℝ) * ((m / p : ℕ) : ℝ) := by exact_mod_cast hm_eq.symm
      rw [hm_eq, hm_cast]
      have hne : ((m / p : ℕ) : ℝ) ≠ 0 := by
        have h1 : A < m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
        have h2 : 0 < m / p := Nat.div_pos (by
          obtain ⟨k, hk⟩ := hdvd
          have hkpos : 1 ≤ k := by
            by_contra h0; push Not at h0
            have hk0 : k = 0 := by omega
            rw [hk0, mul_zero] at hk; omega
          exact le_trans (le_mul_of_one_le_right (Nat.zero_le p) hkpos) hk.symm.le) hp
        exact_mod_cast h2.ne'
      field_simp [hp_pos.ne', hne]
  -- Symmetric difference between `Ioc A B` and `Ioc (A / p) (B / p)` is contained in `Ioc (A / p) A ∪ Ioc (B / p) B`
  have hIoc_inv_le : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Ioc (N / p) N, (1 : ℝ) / (n : ℝ) ≤ Real.log (p : ℝ) + 2 := fun N hN => by
    by_cases hNp : 1 ≤ N / p
    · have h1 := (sum_inv_Ioc_bounds hNp (Nat.div_le_self N p)).2
      have hratio : (N : ℝ) / ((N / p : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hNp)]
        have hdiv : N < p * (N / p + 1) := by
          have := Nat.div_add_mod N p; have := Nat.mod_lt N hp; nlinarith
        have h2 : p * (N / p + 1) ≤ 2 * p * (N / p) := by nlinarith
        have h3 : (N : ℝ) ≤ (2 * p * (N / p) : ℕ) := by exact_mod_cast hdiv.le.trans h2
        push_cast at h3; linarith
      have hlog : Real.log ((N : ℝ) / ((N / p : ℕ) : ℝ)) ≤ Real.log (2 * (p : ℝ)) :=
        Real.log_le_log (by positivity) hratio
      rw [Real.log_mul (by norm_num) hp_pos.ne'] at hlog
      have hlog2 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have := Real.log_le_log (by norm_num) h2e
        rw [Real.log_exp] at this; exact this
      linarith
    · have h0 : N / p = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hNp)
      rw [h0]
      have hNp_lt : N < p := (Nat.div_eq_zero_iff_lt hp).mp h0
      have hs : Finset.Ioc 0 N = insert 1 (Finset.Ioc 1 N) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hni : 1 ∉ Finset.Ioc 1 N := by simp
      rw [hs, Finset.sum_insert hni, Nat.cast_one, div_one]
      have h1 := (sum_inv_Ioc_bounds le_rfl hN).2
      simp only [Nat.cast_one, div_one] at h1
      have hlog : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hNp_lt.le)
      linarith
  -- Compute the raw difference via symmetric difference
  have hdiff_raw : |(∑ n ∈ Finset.Ioc A B, ((1 : ℝ) / (n : ℝ)) * f (p * n)) -
      (∑ n ∈ Finset.Ioc (A / p) (B / p), ((1 : ℝ) / (n : ℝ)) * f (p * n))| ≤
      2 * M * (Real.log (p : ℝ) + 2) := by
    let g : ℕ → ℝ := fun n => ((1 : ℝ) / (n : ℝ)) * f (p * n)
    have hsplit_AB : (∑ n ∈ Finset.Ioc A B, g n) - (∑ n ∈ Finset.Ioc (A / p) (B / p), g n) =
        (∑ n ∈ (Finset.Ioc A B) \ (Finset.Ioc (A / p) (B / p)), g n) -
        (∑ n ∈ (Finset.Ioc (A / p) (B / p)) \ (Finset.Ioc A B), g n) := by
      have h1 := Finset.sum_sdiff (s₁ := Finset.Ioc A B ∩ Finset.Ioc (A / p) (B / p)) (s₂ := Finset.Ioc A B)
        Finset.inter_subset_left (f := g)
      have h2 := Finset.sum_sdiff (s₁ := Finset.Ioc (A / p) (B / p) ∩ Finset.Ioc A B) (s₂ := Finset.Ioc (A / p) (B / p))
        Finset.inter_subset_left (f := g)
      rw [Finset.sdiff_inter_self_left] at h1 h2
      rw [Finset.inter_comm] at h2; linarith
    rw [hsplit_AB]
    have hsub1 : (Finset.Ioc A B) \ (Finset.Ioc (A / p) (B / p)) ⊆ Finset.Ioc (B / p) B := fun n hn => by
      simp only [Finset.mem_sdiff, Finset.mem_Ioc] at hn ⊢
      have hAp : A / p ≤ A := Nat.div_le_self A p
      omega
    have hsub2 : (Finset.Ioc (A / p) (B / p)) \ (Finset.Ioc A B) ⊆ Finset.Ioc (A / p) A := fun n hn => by
      simp only [Finset.mem_sdiff, Finset.mem_Ioc] at hn ⊢
      have hBp : B / p ≤ B := Nat.div_le_self B p
      omega
    have hbd1 : |∑ n ∈ (Finset.Ioc A B) \ (Finset.Ioc (A / p) (B / p)), g n| ≤ M * (Real.log (p : ℝ) + 2) := by
      calc _ ≤ ∑ n ∈ (Finset.Ioc A B) \ (Finset.Ioc (A / p) (B / p)), |g n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ioc (B / p) B, |g n| := Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => abs_nonneg _
        _ ≤ ∑ n ∈ Finset.Ioc (B / p) B, ((1 : ℝ) / (n : ℝ)) * M := Finset.sum_le_sum fun n _ => by
            dsimp only [g]; rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hf (p * n)) (by positivity)
        _ = (∑ n ∈ Finset.Ioc (B / p) B, (1 : ℝ) / (n : ℝ)) * M := (Finset.sum_mul ..).symm
        _ ≤ (Real.log (p : ℝ) + 2) * M := mul_le_mul_of_nonneg_right (hIoc_inv_le B (by omega)) hM
        _ = M * (Real.log (p : ℝ) + 2) := mul_comm _ _
    have hbd2 : |∑ n ∈ (Finset.Ioc (A / p) (B / p)) \ (Finset.Ioc A B), g n| ≤ M * (Real.log (p : ℝ) + 2) := by
      calc _ ≤ ∑ n ∈ (Finset.Ioc (A / p) (B / p)) \ (Finset.Ioc A B), |g n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ioc (A / p) A, |g n| := Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => abs_nonneg _
        _ ≤ ∑ n ∈ Finset.Ioc (A / p) A, ((1 : ℝ) / (n : ℝ)) * M := Finset.sum_le_sum fun n _ => by
            dsimp only [g]; rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hf (p * n)) (by positivity)
        _ = (∑ n ∈ Finset.Ioc (A / p) A, (1 : ℝ) / (n : ℝ)) * M := (Finset.sum_mul ..).symm
        _ ≤ (Real.log (p : ℝ) + 2) * M := mul_le_mul_of_nonneg_right (hIoc_inv_le A (by omega)) hM
        _ = M * (Real.log (p : ℝ) + 2) := mul_comm _ _
    calc _ ≤ |∑ n ∈ (Finset.Ioc A B) \ (Finset.Ioc (A / p) (B / p)), g n| +
          |∑ n ∈ (Finset.Ioc (A / p) (B / p)) \ (Finset.Ioc A B), g n| := abs_sub _ _
      _ ≤ M * (Real.log (p : ℝ) + 2) + M * (Real.log (p : ℝ) + 2) := add_le_add hbd1 hbd2
      _ = 2 * M * (Real.log (p : ℝ) + 2) := by ring
  have hrew : (∑ n ∈ logRange X ω, logPMF X ω n * f (p * n)) -
      (p : ℝ) * ∑ m ∈ (logRange X ω).filter (fun m => p ∣ m), logPMF X ω m * f m =
      ((∑ n ∈ Finset.Ioc A B, ((1 : ℝ) / (n : ℝ)) * f (p * n)) -
       (∑ n ∈ Finset.Ioc (A / p) (B / p), ((1 : ℝ) / (n : ℝ)) * f (p * n))) / logNorm X ω := by
    have h1 : ∑ n ∈ logRange X ω, logPMF X ω n * f (p * n) =
        (∑ n ∈ Finset.Ioc A B, ((1 : ℝ) / (n : ℝ)) * f (p * n)) / logNorm X ω := by
      unfold logRange; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n _ => by unfold logPMF; ring
    have h2 : (p : ℝ) * ∑ m ∈ (logRange X ω).filter (fun m => p ∣ m), logPMF X ω m * f m =
        ((p : ℝ) * ∑ m ∈ (logRange X ω).filter (fun m => p ∣ m), ((1 : ℝ) / (m : ℝ)) * f m) / logNorm X ω := by
      rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by unfold logPMF; ring
    rw [h1, h2, ← sub_div, ← hbij]
  rw [hrew, abs_div, abs_of_pos hZ_pos]
  calc _ ≤ (2 * M * (Real.log (p : ℝ) + 2)) / (Real.log ω / 2) :=
        div_le_div₀ (by positivity) hdiff_raw (by positivity) hZ_ge
    _ = 4 * M * (Real.log (p : ℝ) + 2) / Real.log ω := by ring

/-- Non-vacuity witness for `T3D_EntropyDecrementPart1`. -/
example : IsFinPMF (logRange 64 4) (logPMF 64 4) :=
  logPMF_isFinPMF le_rfl (by norm_num)

end HardGapBarrier1.ShellLowerBound
