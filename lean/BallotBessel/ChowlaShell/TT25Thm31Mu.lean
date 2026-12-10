/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TT25HaarMeasure
import BallotBessel.ChowlaShell.TT25PointwiseBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `TT25` Theorem 3.1(ii) for the Möbius Function (`TT25Thm31Mu`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) formalization
of Tao–Teräväinen (`arXiv:2512.01739`) Theorem 3.1(ii) (`W = 1`, `δ_N = 0`, `L = log X`) for `μ`:
1. `moebiusCorrNorm`: `|(1/N) ∑_{N < n ≤ 2 N} μ(n) μ(n + h)|`, its measurability, boundedness `≤ 2`,
   and Haar-measure integrability on `[a, b]` (`0 < a`).
2. `haar_integral_comp_div`: exact Haar scaling `∫ x in Icc a b, f (x / d) / x = ∫ u in Icc (a/d) (b/d), f u / u`.
3. **Export 1 (`tt25_log_avg_mu_chowla`):** unconditional logarithmic-average two-point Chowla bound
   `(1 / log X) * ∫ N in Icc (√X) X, |(1/N) ∑_{N < n ≤ 2 N} μ(n) μ(n + h)| / N ≤ C * (log X)^{-c}`
   for all `1 ≤ h ≤ (log X)^c`.
4. **Export 2 (`tt25_thm31_ii_mu`):** Markov + finite union bound yielding a measurable exceptional
   set `E ⊆ Icc (√X) X` of logarithmic density `≤ C * (log X)^{-c}` outside which
   `|(1/N) ∑_{N < n ≤ 2 N} μ(n) μ(n + h)| ≤ C * (log X)^{-c}` holds simultaneously for ALL
   `1 ≤ h ≤ (log X)^c`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real MeasureTheory
open BallotBessel.PilatteWalks
open BallotBessel.ShortExpSum

noncomputable section

/-! ## Part 1: Export 1 — Logarithmic-Average Möbius Chowla (`tt25_log_avg_mu_chowla`) -/

set_option maxHeartbeats 800000 in
/-- **Export 1 (`tt25_log_avg_mu_chowla`, `TT25` Theorem 3.1(ii) `L¹` log-average):**
Unconditionally (`Bucket B = 0`, zero `RiemannHypothesis`), there exist absolute constants
`c > 0`, `C > 0`, `X₀ ≥ 16` such that for all `X ≥ X₀` and `1 ≤ h ≤ (Real.log X) ^ c`:
`(1 / Real.log X) * ∫ N in Set.Icc (Real.sqrt X) X, |(1 / N) * ∑_{N < n ≤ 2 N} μ(n) μ(n + h)| / N ≤ C * (Real.log X) ^ (-c)`. -/
theorem tt25_log_avg_mu_chowla :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ} {h : ℕ}, X₀ ≤ X → 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ c →
        (1 / Real.log X) * ∫ N in Set.Icc (Real.sqrt X) X,
          |(1 / N) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| / N ≤
          C * (Real.log X) ^ (-c) := by
  obtain ⟨ε₁, c₁, C₁, X_pt, hε_pos, hε_small, hc₁_pos, hC₁_pos, hXpt_16, hPt⟩ := tt25_SN_empty_bound
  have hε_2000 : ε₁ ≤ 1 / 2000 := by
    have he : (2000 : ℝ) ≤ Real.exp 1201 := by
      have h2 := Real.pow_div_factorial_le_exp (1201 : ℝ) (by norm_num) 2
      have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hfac] at h2; linarith
    exact hε_small.trans (by rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) he)
  set c : ℝ := min c₁ (1 / 2)
  have hc_pos : 0 < c := lt_min hc₁_pos (by norm_num)
  have hc_le_c1 : c ≤ c₁ := min_le_left _ _
  -- Asymptotic thresholds in `L = Real.log X`
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      10000 ≤ L ∧
      Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ≤ Real.exp ((1 / 4 : ℝ) * L) ∧
      L ^ (1 / 10 : ℝ) ≤ L ^ (1 - c) ∧
      16 * L * L ^ c ≤ Real.exp (L ^ (99 / 1000 : ℝ)) := by
    have hr10 := eventually_rpow_le_mul_rpow (a := 1 / 10) (b := 1) (c := 1 / 2) (by norm_num) (by norm_num)
    have hd99 := eventually_rpow_mul_exp_neg_rpow_le_one (A := c + 2) (a := 99 / 1000) (c := 1) (by norm_num) (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ), hr10, hd99] with L hL10k hr10' hd99'
    have hL_pos : 0 < L := by linarith
    have h1 : Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ≤ Real.exp ((1 / 4 : ℝ) * L) := by
      have h10 : L ^ (1 / 10 : ℝ) ≤ (1 / 2 : ℝ) * L := by simpa only [Real.rpow_one] using hr10'
      exact Real.exp_le_exp.mpr (by linarith only [h10])
    have h2 : L ^ (1 / 10 : ℝ) ≤ L ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10k]) (by linarith [min_le_right c₁ (1 / 2 : ℝ)])
    have h3 : 16 * L * L ^ c ≤ Real.exp (L ^ (99 / 1000 : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_right hd99' (Real.exp_pos (L ^ (99 / 1000 : ℝ))).le
      rw [mul_assoc, ← Real.exp_add, show -(1 : ℝ) * L ^ (99 / 1000 : ℝ) + L ^ (99 / 1000 : ℝ) = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at ha
      have hb : 16 * L * L ^ c ≤ L ^ (c + 2) := by
        rw [Real.rpow_add hL_pos,
          show L ^ (2 : ℝ) = L * L by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
        have h16 : 16 * L ≤ L * L := by nlinarith only [hL10k]
        nlinarith only [h16, Real.rpow_pos_of_pos hL_pos c]
      exact hb.trans ha
    exact ⟨hL10k, h1, h2, h3⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c, C₁ + 5, max (max X_pt (Real.exp (max L₀ 10000))) 16, hc_pos, by positivity, le_max_right _ _, ?_⟩
  intro X h hX hh hh_le
  set L : ℝ := Real.log X
  have hXpt_le : X_pt ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX_16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hL_ge : max L₀ 10000 ≤ L := by
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) (((le_max_right _ _).trans (le_max_left _ _)).trans hX)
  obtain ⟨hL10k, hH_X4, hL10_L1c, h16L⟩ := hL₀ L ((le_max_left _ _).trans hL_ge)
  have hL_pos : 0 < L := by linarith
  have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hsq_le_X : Real.sqrt X ≤ X := by
    have : Real.sqrt X ≤ Real.sqrt (X * X) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_mul_self hX_pos.le] at this
  have hsq_ge_exp5 : Real.exp ((1 / 2 : ℝ) * L) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]; exact le_of_eq (by congr 1; ring)
  have hh_c1 : (h : ℝ) ≤ L ^ c₁ :=
    hh_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hc_le_c1)
  -- Pull Pilatte parameters from `hPt` at `N = X`
  obtain ⟨hJ0, hH_lo, hH_hi, hH0_lo, hJ_le, hprod_Vj, _⟩ := hPt hXpt_le hsq_le_X le_rfl hh hh_c1
  set H : ℕ := ⌊Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ))⌋₊
  set J : ℕ := ⌊(ε₁ ^ 2 / 20) * Real.log L⌋₊
  set P : Fin J → Finset ℕ := fun j => pilattePrimeSet ε₁ H J j.1
  set V : ℝ := pilatteVMax ε₁ H J
  have hH200 : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε₁)))).trans hH_lo
  have hP := pilatte_subselection_primeFamily hε_pos (by linarith) hH200 hJ0 hJ_le id strictMono_id
  obtain ⟨hV_ge1, _⟩ := pilatte_VMax_ge_one_and_nonempty hε_pos hε_2000 hH_lo hJ0 hJ_le
  have hH_le_X4 : (H : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L) := hH_hi.trans hH_X4
  have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH_lo
  have hlogH_le : Real.log (H : ℝ) ≤ (1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log hH_pos hH_hi
  have hJ_H0 : 16 * (J : ℝ) / pilatteH0 ε₁ H ≤ L ^ (-c) := by
    have hH0_pos : 0 < pilatteH0 ε₁ H := Real.exp_pos _
    rw [Real.rpow_neg hL_pos.le, ← one_div, div_le_div_iff₀ hH0_pos (by positivity), one_mul]
    have hJ_le_L : (J : ℝ) ≤ L := by
      have h1 : (J : ℝ) ≤ (ε₁ ^ 2 / 20) * Real.log L :=
        Nat.floor_le (mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hL10k])))
      have h2 : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
      have h3 : ε₁ ^ 2 / 20 ≤ 1 := by nlinarith
      nlinarith [Real.log_pos (by linarith : (1 : ℝ) < L)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le_L (by norm_num)) (by positivity)).trans
      (h16L.trans hH0_lo)
  have hH0_le_sqdivH : pilatteH0 ε₁ H ≤ Real.sqrt X / (H : ℝ) := by
    have hH0_le_H : pilatteH0 ε₁ H ≤ (H : ℝ) := by
      unfold pilatteH0
      have hlogH_ge1 : 1 ≤ Real.log (H : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hH_lo; rw [Real.log_exp] at this
        exact (Real.one_le_exp (by positivity)).trans this
      have hpow : (Real.log (H : ℝ)) ^ (1 - ε₁) ≤ Real.log (H : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hlogH_ge1 (by linarith : 1 - ε₁ ≤ 1)
      exact (Real.exp_le_exp.mpr hpow).trans_eq (Real.exp_log hH_pos)
    have hH_le_sqdivH : (H : ℝ) ≤ Real.sqrt X / (H : ℝ) := by
      rw [le_div_iff₀ hH_pos]
      calc (H : ℝ) * (H : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L) * Real.exp ((1 / 4 : ℝ) * L) :=
            mul_le_mul hH_le_X4 hH_le_X4 hH_pos.le (Real.exp_pos _).le
        _ = Real.exp ((1 / 2 : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.sqrt X := hsq_ge_exp5
    exact hH0_le_H.trans hH_le_sqdivH
  have h1_le_sqdivH : 1 ≤ Real.sqrt X / (H : ℝ) := (Real.one_le_exp (by positivity)).trans hH0_le_sqdivH
  -- Integral of `1 / N` on `[√X, X]` is `(1 / 2) * L`
  have hint_inv : ∫ N in Set.Icc (Real.sqrt X) X, (1 : ℝ) / N = (1 / 2 : ℝ) * L := by
    rw [setIntegral_Icc_inv hsq_pos hsq_le_X]
    have hdiv : X / Real.sqrt X = Real.sqrt X := by
      rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hX_pos.le]
    rw [hdiv, Real.log_sqrt hX_pos.le]; ring
  -- Step 1: For each `f ∈ Fintype.piFinset P`, relate `∫ g(u)/u` on `[√X, X]` to the `f`-slice integral
  have hstep_f : ∀ f ∈ Fintype.piFinset P,
      ((1 : ℝ) / ((∏ j : Fin J, f j : ℕ) : ℝ)) * ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u ≤
        (∫ N in Set.Icc (Real.sqrt X) X,
          ((1 / N) * |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
              (if (∏ j : Fin J, f j) ∣ n then (1 : ℝ) else 0)|) / N) +
        ((1 : ℝ) / ((∏ j : Fin J, f j : ℕ) : ℝ)) * ((1 / 2 : ℝ) * L * L ^ (-c) + 2 * Real.log (H : ℝ)) := by
    intro f hf
    have hf_mem := Fintype.mem_piFinset.mp hf
    set d_f : ℕ := ∏ j : Fin J, f j
    have hdf_pos : 1 ≤ d_f := Finset.prod_pos fun j _ => (hP.1 j (f j) (hf_mem j)).1.pos
    have hdf_rpos : (0 : ℝ) < (d_f : ℝ) := Nat.cast_pos.mpr hdf_pos
    have hdf_ge1 : (1 : ℝ) ≤ (d_f : ℝ) := by exact_mod_cast hdf_pos
    have hdf_le_H : (d_f : ℝ) ≤ (H : ℝ) := by
      simpa [d_f, Nat.cast_prod] using (pilatte_lemma_2_3_b hε_pos (by linarith) hH200 hJ0 hJ_le f hf_mem).1.le
    have hXdiv_ge_sq : Real.sqrt X ≤ X / (d_f : ℝ) := by
      rw [le_div_iff₀ hdf_rpos]
      have hX_eq : X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX_pos.le).symm
      have hH_le_sq : (H : ℝ) ≤ Real.sqrt X := hH_le_X4.trans ((Real.exp_le_exp.mpr (by linarith)).trans hsq_ge_exp5)
      nlinarith [hdf_le_H]
    -- Haar boundary split: `∫_{[√X, X]} g(u)/u ≤ ∫_{[√X/d_f, X/d_f]} g(u)/u + 2 log H`
    have hint_g_big : IntegrableOn (fun u => moebiusCorrNorm h u / u) (Set.Icc (Real.sqrt X / (d_f : ℝ)) X) volume :=
      integrableOn_div_of_bounded (measurable_moebiusCorrNorm h) (div_pos hsq_pos hdf_rpos)
        (M := 2) fun u hu => by
          rw [abs_of_nonneg (moebiusCorrNorm_nonneg h u)]
          have hu1 : 1 ≤ u := (h1_le_sqdivH.trans (div_le_div_of_nonneg_left hsq_pos.le hdf_rpos hdf_le_H)).trans hu.1
          exact moebiusCorrNorm_le_two h hu1
    have hhaar_shift : ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u ≤
        (∫ N in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h (N / (d_f : ℝ)) / N) + 2 * Real.log (H : ℝ) := by
      rw [haar_integral_comp_div hsq_pos hsq_le_X hdf_rpos]
      have hsplit : ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u =
          (∫ u in Set.Icc (Real.sqrt X) (X / (d_f : ℝ)), moebiusCorrNorm h u / u) +
          (∫ u in Set.Icc (X / (d_f : ℝ)) X, moebiusCorrNorm h u / u) := by
        have hXdiv_le : X / (d_f : ℝ) ≤ X := div_le_self hX_pos.le hdf_ge1
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsq_le_X,
          ← intervalIntegral.integral_of_le hXdiv_ge_sq, ← intervalIntegral.integral_of_le hXdiv_le]
        have hsub1 : Set.Icc (Real.sqrt X) (X / (d_f : ℝ)) ⊆ Set.Icc (Real.sqrt X / (d_f : ℝ)) X :=
          fun u hu => ⟨(div_le_self hsq_pos.le hdf_ge1).trans hu.1, hu.2.trans hXdiv_le⟩
        have hsub2 : Set.Icc (X / (d_f : ℝ)) X ⊆ Set.Icc (Real.sqrt X / (d_f : ℝ)) X :=
          fun u hu => ⟨((div_le_self hsq_pos.le hdf_ge1).trans hXdiv_ge_sq).trans hu.1, hu.2⟩
        have hi1 : IntervalIntegrable (fun u => moebiusCorrNorm h u / u) volume (Real.sqrt X) (X / (d_f : ℝ)) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hXdiv_ge_sq).mpr (hint_g_big.mono_set hsub1)
        have hi2 : IntervalIntegrable (fun u => moebiusCorrNorm h u / u) volume (X / (d_f : ℝ)) X :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hXdiv_le).mpr (hint_g_big.mono_set hsub2)
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hpart1 : ∫ u in Set.Icc (Real.sqrt X) (X / (d_f : ℝ)), moebiusCorrNorm h u / u ≤
          ∫ u in Set.Icc (Real.sqrt X / (d_f : ℝ)) (X / (d_f : ℝ)), moebiusCorrNorm h u / u := by
        refine setIntegral_mono_set
          (hint_g_big.mono_set fun u hu => ⟨hu.1, hu.2.trans (div_le_self hX_pos.le hdf_ge1)⟩) ?_ ?_
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
          exact div_nonneg (moebiusCorrNorm_nonneg h u) (lt_of_lt_of_le (div_pos hsq_pos hdf_rpos) hu.1).le
        · exact Filter.Eventually.of_forall fun u hu => ⟨(div_le_self hsq_pos.le hdf_ge1).trans hu.1, hu.2⟩
      have hpart2 : ∫ u in Set.Icc (X / (d_f : ℝ)) X, moebiusCorrNorm h u / u ≤ 2 * Real.log (H : ℝ) := by
        have hXdiv_pos : 0 < X / (d_f : ℝ) := div_pos hX_pos hdf_rpos
        have hXdiv_le : X / (d_f : ℝ) ≤ X := div_le_self hX_pos.le hdf_ge1
        have hi_rhs : IntegrableOn (fun u => 2 * ((1 : ℝ) / u)) (Set.Icc (X / (d_f : ℝ)) X) volume :=
          (integrableOn_div_of_bounded measurable_const hXdiv_pos (M := 1) (fun _ _ => by norm_num)).const_mul 2
        have hsub2 : Set.Icc (X / (d_f : ℝ)) X ⊆ Set.Icc (Real.sqrt X / (d_f : ℝ)) X :=
          fun u hu => ⟨((div_le_self hsq_pos.le hdf_ge1).trans hXdiv_ge_sq).trans hu.1, hu.2⟩
        have hmono := setIntegral_mono_on (hint_g_big.mono_set hsub2) hi_rhs measurableSet_Icc fun u hu => by
          have hu1 : 1 ≤ u := (h1_le_sqdivH.trans (div_le_div_of_nonneg_left hsq_pos.le hdf_rpos hdf_le_H)).trans
            (((div_le_self hsq_pos.le hdf_ge1).trans hXdiv_ge_sq).trans hu.1)
          have hle2 := moebiusCorrNorm_le_two h hu1
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hle2 (lt_of_lt_of_le hXdiv_pos hu.1).le
        rw [MeasureTheory.integral_const_mul, setIntegral_Icc_inv hXdiv_pos hXdiv_le] at hmono
        have hdivX : X / (X / (d_f : ℝ)) = (d_f : ℝ) := by field_simp [hX_pos.ne', hdf_rpos.ne']
        rw [hdivX] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hdf_rpos hdf_le_H) (by norm_num))
      linarith
    -- Pointwise comparison on `N ∈ [√X, X]` via `sum_Ioc_dvd_eq_sum_Ioc_div` + `moebius_coprime_defect_le`
    have hpt_N : ∀ N ∈ Set.Icc (Real.sqrt X) X,
        ((1 : ℝ) / (d_f : ℝ)) * (moebiusCorrNorm h (N / (d_f : ℝ)) / N) ≤
          (((1 / N) * |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d_f) : ℝ) *
              (if d_f ∣ n then (1 : ℝ) else 0)|) / N) +
          ((1 : ℝ) / (d_f : ℝ)) * (L ^ (-c) * ((1 : ℝ) / N)) := fun N hN => by
      have hN_pos : 0 < N := lt_of_lt_of_le hsq_pos hN.1
      set N' := N / (d_f : ℝ)
      have hN'_pos : 0 < N' := div_pos hN_pos hdf_rpos
      have hH0_N' : pilatteH0 ε₁ H ≤ N' :=
        hH0_le_sqdivH.trans (div_le_div_of_nonneg_left hsq_pos.le hdf_rpos hdf_le_H |>.trans
          (div_le_div_of_nonneg_right hN.1 hdf_rpos.le))
      have hsub := sum_Ioc_dvd_eq_sum_Ioc_div hN_pos.le hdf_pos
        (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d_f) : ℝ))
      have hrew_arg : ∀ m : ℕ, d_f * m + h * d_f = d_f * (m + h) := fun m => by ring
      simp_rw [hrew_arg] at hsub
      have hdef := moebius_coprime_defect_le hP (S := Finset.univ)
        (f₀ := fun j : (Finset.univ : Finset (Fin J)) => f j.1) (fun j => hf_mem j.1)
        (Real.exp_pos _) hH0_N' h
      have hd0_eq : ∏ j : (Finset.univ : Finset (Fin J)), f j.1 = d_f := by
        dsimp only [d_f]; exact Finset.prod_attach Finset.univ f
      rw [hd0_eq] at hdef
      have htri : |∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + h) : ℝ)| ≤
          |∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius (d_f * m) : ℝ) * (ArithmeticFunction.moebius (d_f * (m + h)) : ℝ)| +
          (16 * (J : ℝ) / pilatteH0 ε₁ H) * N' := by
        have h1 := abs_sub_abs_le_abs_sub
          (∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius (d_f * m) : ℝ) * (ArithmeticFunction.moebius (d_f * (m + h)) : ℝ))
          (∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + h) : ℝ))
        rw [← Finset.sum_sub_distrib] at h1
        have h2 := abs_sub_comm
          (∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius (d_f * m) : ℝ) * (ArithmeticFunction.moebius (d_f * (m + h)) : ℝ))
          (∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + h) : ℝ))
        have h3 := abs_sub_abs_le_abs_sub
          (∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + h) : ℝ))
          (∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius (d_f * m) : ℝ) * (ArithmeticFunction.moebius (d_f * (m + h)) : ℝ))
        rw [← h2, ← Finset.sum_sub_distrib] at h3; linarith
      have hmoeb_bd : ((1 : ℝ) / (d_f : ℝ)) * moebiusCorrNorm h N' ≤
          (1 / N) * |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d_f) : ℝ) *
              (if d_f ∣ n then (1 : ℝ) else 0)| +
          ((1 : ℝ) / (d_f : ℝ)) * L ^ (-c) := by
        unfold moebiusCorrNorm
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hN'_pos), hsub]
        have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ ((1 : ℝ) / (d_f : ℝ)) * (1 / N') by positivity)
        have h1N : ((1 : ℝ) / (d_f : ℝ)) * (1 / N') = 1 / N := by dsimp only [N']; field_simp [hN_pos.ne', hdf_rpos.ne']
        have h2N : ((1 : ℝ) / (d_f : ℝ)) * (1 / N') * ((16 * (J : ℝ) / pilatteH0 ε₁ H) * N') =
            ((1 : ℝ) / (d_f : ℝ)) * (16 * (J : ℝ) / pilatteH0 ε₁ H) := by field_simp [hN'_pos.ne', hdf_rpos.ne']
        have h3 : ((1 : ℝ) / (d_f : ℝ)) * (16 * (J : ℝ) / pilatteH0 ε₁ H) ≤ ((1 : ℝ) / (d_f : ℝ)) * L ^ (-c) :=
          mul_le_mul_of_nonneg_left hJ_H0 (by positivity)
        rw [mul_add, h2N, h1N] at hmul
        calc ((1 : ℝ) / (d_f : ℝ)) * ((1 / N') * |∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)|)
            = (1 / N) * |∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + h) : ℝ)| := by rw [← mul_assoc, h1N]
          _ ≤ (1 / N) * |∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                (ArithmeticFunction.moebius (d_f * m) : ℝ) * (ArithmeticFunction.moebius (d_f * (m + h)) : ℝ)| +
              ((1 : ℝ) / (d_f : ℝ)) * (16 * (J : ℝ) / pilatteH0 ε₁ H) := hmul
          _ ≤ (1 / N) * |∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                (ArithmeticFunction.moebius (d_f * m) : ℝ) * (ArithmeticFunction.moebius (d_f * (m + h)) : ℝ)| +
              ((1 : ℝ) / (d_f : ℝ)) * L ^ (-c) := by gcongr
      have hdivN := div_le_div_of_nonneg_right hmoeb_bd hN_pos.le
      calc ((1 : ℝ) / (d_f : ℝ)) * (moebiusCorrNorm h N' / N)
          = (((1 : ℝ) / (d_f : ℝ)) * moebiusCorrNorm h N') / N := by ring
        _ ≤ _ := hdivN
        _ = _ := by ring
    -- Integrate `hpt_N` over `N ∈ [√X, X]`
    have hi_lhs : IntegrableOn (fun N => ((1 : ℝ) / (d_f : ℝ)) * (moebiusCorrNorm h (N / (d_f : ℝ)) / N))
        (Set.Icc (Real.sqrt X) X) volume :=
      (integrableOn_div_of_bounded ((measurable_moebiusCorrNorm h).comp (measurable_id.div_const _)) hsq_pos
        (M := 2) fun N hN => by
          dsimp only [Function.comp_apply, id]
          rw [abs_of_nonneg (moebiusCorrNorm_nonneg _ _)]
          exact moebiusCorrNorm_le_two h ((h1_le_sqdivH.trans (div_le_div_of_nonneg_left hsq_pos.le hdf_rpos hdf_le_H)).trans
            (div_le_div_of_nonneg_right hN.1 hdf_rpos.le))).const_mul _
    have hi_sl := integrableOn_slice_abs h d_f (b := X) hsq_pos
    have hi_inv : IntegrableOn (fun N => ((1 : ℝ) / (d_f : ℝ)) * (L ^ (-c) * ((1 : ℝ) / N)))
        (Set.Icc (Real.sqrt X) X) volume :=
      ((integrableOn_div_of_bounded measurable_const hsq_pos (M := 1) (fun _ _ => by norm_num)).const_mul _).const_mul _
    have hint_mono := setIntegral_mono_on hi_lhs (hi_sl.add hi_inv) measurableSet_Icc hpt_N
    dsimp only [Pi.add_apply] at hint_mono
    have hadd_rhs : ∫ N in Set.Icc (Real.sqrt X) X,
          ((((1 / N) * |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d_f) : ℝ) *
              (if d_f ∣ n then (1 : ℝ) else 0)|) / N) +
            ((1 : ℝ) / (d_f : ℝ)) * (L ^ (-c) * ((1 : ℝ) / N))) =
        (∫ N in Set.Icc (Real.sqrt X) X,
          ((1 / N) * |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d_f) : ℝ) *
              (if d_f ∣ n then (1 : ℝ) else 0)|) / N) +
        ∫ N in Set.Icc (Real.sqrt X) X, ((1 : ℝ) / (d_f : ℝ)) * (L ^ (-c) * ((1 : ℝ) / N)) :=
      MeasureTheory.integral_add hi_sl hi_inv
    rw [hadd_rhs, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hint_inv] at hint_mono
    have hmul_haar := mul_le_mul_of_nonneg_left hhaar_shift (show 0 ≤ (1 : ℝ) / (d_f : ℝ) by positivity)
    linarith
  -- Step 2: Sum `hstep_f` over `f ∈ Fintype.piFinset P`, swap `∑` and `∫`, and apply `tt25_SN_empty_bound`!
  have hsum_sl_int : ∑ f ∈ Fintype.piFinset P, ∫ N in Set.Icc (Real.sqrt X) X,
        ((1 / N) * |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
            (if (∏ j : Fin J, f j) ∣ n then (1 : ℝ) else 0)|) / N ≤
      (1 / 2 : ℝ) * L * (C₁ * V ^ J * L ^ (-c₁)) := by
    let sl : (Fin J → ℕ) → ℝ → ℝ := fun f N =>
      ((1 / N) * |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
          (if (∏ j : Fin J, f j) ∣ n then (1 : ℝ) else 0)|) / N
    have hi_each : ∀ f ∈ Fintype.piFinset P, IntegrableOn (sl f) (Set.Icc (Real.sqrt X) X) volume :=
      fun f _ => integrableOn_slice_abs h (∏ j : Fin J, f j) hsq_pos
    have hint_sum : ∀ s : Finset (Fin J → ℕ), (∀ f ∈ s, IntegrableOn (sl f) (Set.Icc (Real.sqrt X) X) volume) →
        IntegrableOn (fun N => ∑ f ∈ s, sl f N) (Set.Icc (Real.sqrt X) X) volume := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact integrable_zero _ _ _
      | insert a s ha ih =>
        intro hs
        have hia := hs a (Finset.mem_insert_self a s)
        have his := ih fun f hf => hs f (Finset.mem_insert_of_mem hf)
        have hsum_eq : (fun N => ∑ f ∈ insert a s, sl f N) = sl a + fun N => ∑ f ∈ s, sl f N := by
          ext N; simp only [Finset.sum_insert ha, Pi.add_apply]
        rw [hsum_eq]; exact hia.add his
    have hswap : ∀ s : Finset (Fin J → ℕ), (∀ f ∈ s, IntegrableOn (sl f) (Set.Icc (Real.sqrt X) X) volume) →
        ∑ f ∈ s, ∫ N in Set.Icc (Real.sqrt X) X, sl f N =
          ∫ N in Set.Icc (Real.sqrt X) X, ∑ f ∈ s, sl f N := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha, ih (fun f hf => hs f (Finset.mem_insert_of_mem hf))]
        have hia := hs a (Finset.mem_insert_self a s)
        have his := hint_sum s (fun f hf => hs f (Finset.mem_insert_of_mem hf))
        rw [← MeasureTheory.integral_add hia his]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun N => ?_)
        dsimp only; rw [Finset.sum_insert ha]
    change ∑ f ∈ Fintype.piFinset P, ∫ N in Set.Icc (Real.sqrt X) X, sl f N ≤ _
    rw [hswap (Fintype.piFinset P) hi_each]
    have hi_rhs : IntegrableOn (fun N => (C₁ * V ^ J * L ^ (-c₁)) * ((1 : ℝ) / N))
        (Set.Icc (Real.sqrt X) X) volume :=
      (integrableOn_div_of_bounded measurable_const hsq_pos (M := 1) (fun _ _ => by norm_num)).const_mul _
    have hmono := setIntegral_mono_on (hint_sum _ hi_each) hi_rhs measurableSet_Icc fun N hN => by
      have hN_pos : 0 < N := lt_of_lt_of_le hsq_pos hN.1
      have hptN := (hPt hXpt_le hN.1 hN.2 hh hh_c1).2.2.2.2.2.2
      have hrew : (∑ f ∈ Fintype.piFinset P, sl f N) =
          ((1 / N) * ∑ f ∈ Fintype.piFinset P, |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
              (if (∏ j : Fin J, f j) ∣ n then (1 : ℝ) else 0)|) * ((1 : ℝ) / N) := by
        dsimp only [sl]
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hptN (by positivity)
    rw [MeasureTheory.integral_const_mul, hint_inv] at hmono
    linarith
  -- Evaluate `∑_{f ∈ piFinset P} (1 / d_f) = ∏ j, pilatteVj ∈ [(1/2) V^J, V^J]`
  have hsum_inv_eq : ∑ f ∈ Fintype.piFinset P, (1 : ℝ) / ((∏ j : Fin J, f j : ℕ) : ℝ) =
      ∏ j : Fin J, pilatteVj ε₁ H J j.1 := by
    have h1 : ∀ f ∈ Fintype.piFinset P, (1 : ℝ) / ((∏ j : Fin J, f j : ℕ) : ℝ) =
        ∏ j : Fin J, (1 : ℝ) / (f j : ℝ) := fun f _ => by
      simp only [Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    rw [Finset.sum_congr rfl h1, ← Finset.prod_univ_sum (f := fun (_ : Fin J) (p : ℕ) => (1 : ℝ) / (p : ℝ))]
    rfl
  have hsum_inv_le : ∑ f ∈ Fintype.piFinset P, (1 : ℝ) / ((∏ j : Fin J, f j : ℕ) : ℝ) ≤ V ^ J := by
    rw [hsum_inv_eq]
    calc ∏ j : Fin J, pilatteVj ε₁ H J j.1
        ≤ ∏ _j : Fin J, V := Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => by positivity)
            fun j _ => hP.2.2 j
      _ = V ^ J := by simp
  have hsum_inv_ge : (1 / 2 : ℝ) * V ^ J ≤ ∑ f ∈ Fintype.piFinset P, (1 : ℝ) / ((∏ j : Fin J, f j : ℕ) : ℝ) := by
    rw [hsum_inv_eq]; exact hprod_Vj
  have htot := Finset.sum_le_sum hstep_f
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul] at htot
  have hL_c1_le_c : L ^ (-c₁) ≤ L ^ (-c) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlogH_L1c : 2 * Real.log (H : ℝ) ≤ L * L ^ (-c) := by
    have h1 : 2 * Real.log (H : ℝ) ≤ L ^ (1 / 10 : ℝ) := by linarith
    have h2 : L ^ (1 - c) = L * L ^ (-c) := by rw [sub_eq_add_neg, Real.rpow_add hL_pos, Real.rpow_one]
    linarith [h1.trans hL10_L1c]
  have hVJ_pos : 0 < V ^ J := pow_pos (by linarith) J
  have hI_nn : 0 ≤ ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u :=
    setIntegral_nonneg measurableSet_Icc fun u hu =>
      div_nonneg (moebiusCorrNorm_nonneg h u) (lt_of_lt_of_le hsq_pos hu.1).le
  have hmain_ineq : ((1 / 2 : ℝ) * V ^ J) * ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u ≤
      ((1 / 2 : ℝ) * V ^ J) * (L * ((C₁ + 5) * L ^ (-c))) := by
    have h1 : ((1 / 2 : ℝ) * V ^ J) * ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u ≤
        (∑ f ∈ Fintype.piFinset P, (1 : ℝ) / ((∏ j : Fin J, f j : ℕ) : ℝ)) *
          ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u :=
      mul_le_mul_of_nonneg_right hsum_inv_ge hI_nn
    have h2 : (∑ f ∈ Fintype.piFinset P, (1 : ℝ) / ((∏ j : Fin J, f j : ℕ) : ℝ)) *
          ((1 / 2 : ℝ) * L * L ^ (-c) + 2 * Real.log (H : ℝ)) ≤
        V ^ J * ((3 / 2 : ℝ) * L * L ^ (-c)) := by
      refine mul_le_mul hsum_inv_le (by linarith) (by positivity) (by positivity)
    have h3 : (1 / 2 : ℝ) * L * (C₁ * V ^ J * L ^ (-c₁)) ≤ (1 / 2 : ℝ) * L * (C₁ * V ^ J * L ^ (-c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_c1_le_c (by positivity)) (by positivity)
    have hcomb : ((1 / 2 : ℝ) * V ^ J) * ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u ≤
        V ^ J * (((C₁ / 2 + 3 / 2) : ℝ) * L * L ^ (-c)) := by linarith
    have hcoeff : ((C₁ / 2 + 3 / 2) : ℝ) ≤ (1 / 2 : ℝ) * (C₁ + 5) := by linarith
    calc ((1 / 2 : ℝ) * V ^ J) * ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u
        ≤ V ^ J * (((C₁ / 2 + 3 / 2) : ℝ) * L * L ^ (-c)) := hcomb
      _ ≤ V ^ J * (((1 / 2 : ℝ) * (C₁ + 5)) * L * L ^ (-c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hL_pos.le) (by positivity)) hVJ_pos.le
      _ = ((1 / 2 : ℝ) * V ^ J) * (L * ((C₁ + 5) * L ^ (-c))) := by ring
  have hcancel := le_of_mul_le_mul_left hmain_ineq (show 0 < (1 / 2 : ℝ) * V ^ J by positivity)
  have hdivL := mul_le_mul_of_nonneg_left hcancel (show 0 ≤ 1 / L by positivity)
  have hsimp : (1 / L) * (L * ((C₁ + 5) * L ^ (-c))) = (C₁ + 5) * L ^ (-c) := by field_simp [hL_pos.ne']
  simpa only [moebiusCorrNorm, hsimp] using hdivL

/-! ## Part 2: Export 2 — Exceptional-Set `TT25` Theorem 3.1(ii) (`tt25_thm31_ii_mu`) -/

private lemma setIntegral_biUnion_inv_le {a b : ℝ} (ha : 0 < a) {E_h : ℕ → Set ℝ}
    (hmeas : ∀ h, MeasurableSet (E_h h)) (hsub : ∀ h, E_h h ⊆ Set.Icc a b) (s : Finset ℕ) :
    ∫ t in ⋃ h ∈ s, E_h h, (1 : ℝ) / t ≤ ∑ h ∈ s, ∫ t in E_h h, (1 : ℝ) / t := by
  have hi_Icc : IntegrableOn (fun t : ℝ => (1 : ℝ) / t) (Set.Icc a b) volume :=
    integrableOn_div_of_bounded measurable_const ha (M := 1) (fun _ _ => by norm_num)
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hset : (⋃ h ∈ insert x s, E_h h) = E_h x ∪ ⋃ h ∈ s, E_h h := by ext t; simp
    rw [hset, Finset.sum_insert hx]
    have hms_s : MeasurableSet (⋃ h ∈ s, E_h h) := Finset.measurableSet_biUnion s fun h _ => hmeas h
    have hsub_s : (⋃ h ∈ s, E_h h) ⊆ Set.Icc a b := Set.iUnion₂_subset fun h _ => hsub h
    have hi_a : IntegrableOn (fun t => (1 : ℝ) / t) (E_h x) volume := hi_Icc.mono_set (hsub x)
    have hi_s : IntegrableOn (fun t => (1 : ℝ) / t) (⋃ h ∈ s, E_h h) volume := hi_Icc.mono_set hsub_s
    have hi_diff : IntegrableOn (fun t => (1 : ℝ) / t) ((⋃ h ∈ s, E_h h) \ E_h x) volume :=
      hi_s.mono_set Set.sdiff_subset
    have h2 : ∫ t in E_h x ∪ ⋃ h ∈ s, E_h h, (1 : ℝ) / t ≤
        (∫ t in E_h x, (1 : ℝ) / t) + ∫ t in ⋃ h ∈ s, E_h h, (1 : ℝ) / t := by
      rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (hms_s.diff (hmeas x)) hi_a hi_diff]
      have hmono : ∫ t in (⋃ h ∈ s, E_h h) \ E_h x, (1 : ℝ) / t ≤ ∫ t in ⋃ h ∈ s, E_h h, (1 : ℝ) / t := by
        refine setIntegral_mono_set hi_s ?_ (Filter.Eventually.of_forall Set.sdiff_subset)
        filter_upwards [ae_restrict_mem hms_s] with t ht
        exact one_div_nonneg.mpr (lt_of_lt_of_le ha (hsub_s ht).1).le
      linarith
    linarith

set_option maxHeartbeats 400000 in
/-- **Export 2 (`tt25_thm31_ii_mu`, `TT25` Theorem 3.1(ii) for `μ`):**
Unconditionally (`Bucket B = 0`, zero `RiemannHypothesis`), there exist absolute constants
`c > 0`, `C > 0`, `X₀ ≥ 16` such that for all `X ≥ X₀`, there is a measurable exceptional set
`E ⊆ Set.Icc (Real.sqrt X) X` with logarithmic density
`(1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C * (Real.log X) ^ (-c)`
such that uniformly for ALL integers `1 ≤ h ≤ ⌊(Real.log X) ^ c⌋₊` and ALL
`N ∈ Set.Icc (Real.sqrt X) X \ E`:
`|(1 / N) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, μ(n) μ(n + h)| ≤ C * (Real.log X) ^ (-c)`. -/
theorem tt25_thm31_ii_mu :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C * (Real.log X) ^ (-c) ∧
          ∀ {h : ℕ}, 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ c →
            ∀ {N : ℝ}, N ∈ Set.Icc (Real.sqrt X) X \ E →
              |(1 / N) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
                (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤
                C * (Real.log X) ^ (-c) := by
  obtain ⟨c, C, X₀, hc, hC, hX₀, hAvg⟩ := tt25_log_avg_mu_chowla
  set c' : ℝ := c / 4
  set C' : ℝ := max C 1
  have hc'_pos : 0 < c' := by positivity
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_right C 1)
  refine ⟨c', C', max X₀ (Real.exp 1), hc'_pos, hC'_pos, hX₀.trans (le_max_left _ _), ?_⟩
  intro X hX
  have hX0_le : X₀ ≤ X := (le_max_left _ _).trans hX
  have hL_ge1 : 1 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hX)
  have hL_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := by linarith
  have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  set L := Real.log X
  set H_max : ℕ := ⌊L ^ c'⌋₊
  let E_h : ℕ → Set ℝ := fun h => Set.Icc (Real.sqrt X) X ∩ {N : ℝ | C' * L ^ (-c') < moebiusCorrNorm h N}
  let E : Set ℝ := ⋃ h ∈ Finset.Icc 1 H_max, E_h h
  have hEh_meas : ∀ h : ℕ, MeasurableSet (E_h h) := fun h =>
    measurableSet_Icc.inter (measurableSet_lt measurable_const (measurable_moebiusCorrNorm h))
  have hE_meas : MeasurableSet E :=
    Finset.measurableSet_biUnion (Finset.Icc 1 H_max) (fun h _ => hEh_meas h)
  have hE_sub : E ⊆ Set.Icc (Real.sqrt X) X :=
    Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
  -- Markov bound on each `E_h`
  have hEh_bd : ∀ h ∈ Finset.Icc 1 H_max,
      (1 / L) * ∫ t in E_h h, (1 : ℝ) / t ≤ L ^ (-3 * c') := fun h hh => by
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh_c' : (h : ℝ) ≤ L ^ c' := (by exact_mod_cast (Finset.mem_Icc.mp hh).2 : (h : ℝ) ≤ (H_max : ℝ)).trans
      (Nat.floor_le (by positivity))
    have hh_c : (h : ℝ) ≤ L ^ c :=
      hh_c'.trans (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by dsimp only [c']; linarith))
    have havg := hAvg hX0_le hh1 hh_c
    have hi_inv : IntegrableOn (fun t => (1 : ℝ) / t) (E_h h) volume :=
      (integrableOn_div_of_bounded measurable_const hsq_pos (M := 1) (fun _ _ => by norm_num)).mono_set Set.inter_subset_left
    have hi_g : IntegrableOn (fun t => moebiusCorrNorm h t / t) (Set.Icc (Real.sqrt X) X) volume :=
      integrableOn_div_of_bounded (measurable_moebiusCorrNorm h) hsq_pos (M := 2) fun t ht => by
        rw [abs_of_nonneg (moebiusCorrNorm_nonneg h t)]
        have hsq1 : (1 : ℝ) ≤ Real.sqrt X :=
          (show (1 : ℝ) ≤ Real.sqrt 16 by norm_num).trans (Real.sqrt_le_sqrt (by linarith))
        exact moebiusCorrNorm_le_two h (hsq1.trans ht.1)
    have hmarkov : (C' * L ^ (-c')) * ∫ t in E_h h, (1 : ℝ) / t ≤
        ∫ t in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h t / t := by
      rw [← MeasureTheory.integral_const_mul]
      calc ∫ t in E_h h, (C' * L ^ (-c')) * ((1 : ℝ) / t)
          ≤ ∫ t in E_h h, moebiusCorrNorm h t / t :=
            setIntegral_mono_on (hi_inv.const_mul _) (hi_g.mono_set Set.inter_subset_left) (hEh_meas h) fun t ht => by
              have ht_pos : 0 < t := lt_of_lt_of_le hsq_pos ht.1.1
              have hlt : C' * L ^ (-c') < moebiusCorrNorm h t := ht.2
              rw [mul_one_div]; exact div_le_div_of_nonneg_right hlt.le ht_pos.le
        _ ≤ ∫ t in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h t / t :=
            setIntegral_mono_set hi_g
              (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
                  exact div_nonneg (moebiusCorrNorm_nonneg h t) (lt_of_lt_of_le hsq_pos ht.1).le)
              (Filter.Eventually.of_forall Set.inter_subset_left)
    have h1 : (C' * L ^ (-c')) * ((1 / L) * ∫ t in E_h h, (1 : ℝ) / t) ≤ C * L ^ (-c) := by
      have hmul := mul_le_mul_of_nonneg_left hmarkov (show 0 ≤ 1 / L by positivity)
      have havg' : (1 / L) * ∫ t in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h t / t ≤ C * L ^ (-c) := havg
      have heq : (C' * L ^ (-c')) * ((1 / L) * ∫ t in E_h h, (1 : ℝ) / t) =
          (1 / L) * ((C' * L ^ (-c')) * ∫ t in E_h h, (1 : ℝ) / t) := by ring
      linarith [hmul, havg', heq]
    have h2 : C * L ^ (-c) ≤ (C' * L ^ (-c')) * L ^ (-3 * c') := by
      have hpow : L ^ (-c') * L ^ (-3 * c') = L ^ (-c) := by
        rw [← Real.rpow_add hL_pos]; congr 1; dsimp only [c']; ring
      have hC_le : C ≤ C' := le_max_left C 1
      calc C * L ^ (-c) ≤ C' * L ^ (-c) := mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ = (C' * L ^ (-c')) * L ^ (-3 * c') := by rw [← hpow]; ring
    exact le_of_mul_le_mul_left (h1.trans h2) (by positivity)
  -- Union bound over `h ∈ Finset.Icc 1 H_max`
  have hE_dens : (1 / L) * ∫ t in E, (1 : ℝ) / t ≤ C' * L ^ (-c') := by
    have hunion_le : ∫ t in E, (1 : ℝ) / t ≤ ∑ h ∈ Finset.Icc 1 H_max, ∫ t in E_h h, (1 : ℝ) / t :=
      setIntegral_biUnion_inv_le hsq_pos hEh_meas (fun _ => Set.inter_subset_left) (Finset.Icc 1 H_max)
    calc (1 / L) * ∫ t in E, (1 : ℝ) / t
        ≤ (1 / L) * ∑ h ∈ Finset.Icc 1 H_max, ∫ t in E_h h, (1 : ℝ) / t :=
          mul_le_mul_of_nonneg_left hunion_le (by positivity)
      _ = ∑ h ∈ Finset.Icc 1 H_max, (1 / L) * ∫ t in E_h h, (1 : ℝ) / t := Finset.mul_sum _ _ _
      _ ≤ ∑ _h ∈ Finset.Icc 1 H_max, L ^ (-3 * c') := Finset.sum_le_sum hEh_bd
      _ = (H_max : ℝ) * L ^ (-3 * c') := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ L ^ c' * L ^ (-3 * c') := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = L ^ (-2 * c') := by rw [← Real.rpow_add hL_pos]; congr 1; ring
      _ ≤ L ^ (-c') := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
      _ ≤ C' * L ^ (-c') := le_mul_of_one_le_left (by positivity) (le_max_right C 1)
  refine ⟨E, hE_meas, hE_sub, hE_dens, ?_⟩
  intro h hh1 hh_le N hN
  have hh_mem : h ∈ Finset.Icc 1 H_max :=
    Finset.mem_Icc.mpr ⟨hh1, Nat.le_floor hh_le⟩
  have hnot : N ∉ E_h h := fun hmem => hN.2 (Set.mem_biUnion hh_mem hmem)
  have hle : moebiusCorrNorm h N ≤ C' * L ^ (-c') := by
    by_contra hgt; push Not at hgt
    exact hnot ⟨hN.1, hgt⟩
  exact hle

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `tt25_log_avg_mu_chowla` and `tt25_thm31_ii_mu` supply positive constants
`c, C` and thresholds `X₀ ≥ 16` unconditionally. -/
example : (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀) ∧ (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀) := by
  obtain ⟨c₁, C₁, X₁, h1, h2, h3, _⟩ := tt25_log_avg_mu_chowla
  obtain ⟨c₂, C₂, X₂, k1, k2, k3, _⟩ := tt25_thm31_ii_mu
  exact ⟨⟨c₁, C₁, X₁, h1, h2, h3⟩, ⟨c₂, C₂, X₂, k1, k2, k3⟩⟩

end BallotBessel.ChowlaShell
