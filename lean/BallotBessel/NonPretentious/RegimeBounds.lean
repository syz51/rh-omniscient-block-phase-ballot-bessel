/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.NonPretentious.ZeroFreeAndLogL
import OpenAI.PrimeGaps.ZeroFreeBounds

/-!
# Three-Regime Uniform Lower Bounds for `log ‖L(1 + 1/log X + it, ψ)‖`

For primitive Dirichlet characters `ψ mod q` with `q ≤ (log X)^{1/125}` and `|t| ≤ X^2`, this
module establishes uniform lower bounds on `Real.log ‖ψ.LFunction ((1 + 1/log X) + t * I)‖`:
1. `log_L_regime1` (`|t| ≤ 6`): compact strip (`ζ`) + `OpenAI.PrimeGaps.nonprincipal_strip_lower`
   (covering all quadratic Siegel zeros) → `≥ -(1/100) log log X - C₁`.
2. `log_L_regime2` (`6 < |t| ≤ exp((log X)^{1/5})`): `classical_LFunction_zfr` +
   `richert_LFunction_bound` + `log_L_lower_from_zfr` → `≥ -(1/2) log log X - C₂`.
3. `log_L_regime3` (`exp((log X)^{1/5}) < |t| ≤ X^2`): `vk_LFunction_zfr` +
   `richert_LFunction_bound` + `log_L_lower_from_zfr` → `≥ -(7/10) log log X - C₃`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex Real

namespace BallotBessel.NonPretentious

/-- One-line linearizer: `Real.log y ≤ ε * y + Real.log (1 / ε)` for all `ε > 0`, `y > 0`. -/
lemma log_le_mul_add {ε y : ℝ} (hε : 0 < ε) (hy : 0 < y) :
    Real.log y ≤ ε * y + Real.log (1 / ε) := by
  have h1 : Real.log (ε * y) ≤ ε * y - 1 := Real.log_le_sub_one_of_pos (mul_pos hε hy)
  have h2 : Real.log (ε * y) = Real.log ε + Real.log y := Real.log_mul hε.ne' hy.ne'
  have h3 : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  linarith

/-- Compact-strip lower bound for `‖riemannZeta (σ + τ * I)‖` on `1 < σ ≤ 2`, `|τ| ≤ 6`. -/
lemma zeta_compact_strip_six :
    ∃ c_lo : ℝ, 0 < c_lo ∧ ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → |τ| ≤ 6 →
      c_lo ≤ ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ := by
  set K : Set ℂ := {s : ℂ | 1 ≤ s.re ∧ s.re ≤ 2 ∧ -6 ≤ s.im ∧ s.im ≤ 6}
  have hK_eq : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-6 : ℝ) 6) := by
    ext s; simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(s.re, s.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by apply Complex.ext <;> simp⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; simp [h1, h2, h3, h4]
  have hK_comp : IsCompact K := by
    rw [hK_eq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hK_ne : K.Nonempty := ⟨(1 : ℂ), by simp [K]⟩
  set F : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
  have hF_cont : ContinuousOn F K := by
    intro s _
    by_cases hs1 : s = 1
    · subst hs1
      have hres : Filter.Tendsto F (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds (F 1)) := by
        simp only [F, Function.update_self]
        refine riemannZeta_residue_one.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => ?_)
        simp [Function.update_of_ne hz]
      exact (continuousAt_iff_punctured_nhds.mpr hres).continuousWithinAt
    · have hd : ContinuousAt (fun z => (z - 1) * riemannZeta z) s :=
        (continuousAt_id.sub continuousAt_const).mul (differentiableAt_riemannZeta hs1).continuousAt
      have heq : F =ᶠ[nhds s] fun z => (z - 1) * riemannZeta z :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hs1) fun z hz => Function.update_of_ne hz _ _
      exact (hd.congr heq.symm).continuousWithinAt
  have hF_nz : ∀ s ∈ K, F s ≠ 0 := by
    intro s hs
    by_cases hs1 : s = 1
    · subst hs1; simp [F]
    · simp only [F, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs.1)
  obtain ⟨s₀, hs₀K, hs₀_min⟩ := hK_comp.exists_isMinOn hK_ne hF_cont.norm
  have hm_pos : 0 < ‖F s₀‖ := norm_pos_iff.mpr (hF_nz s₀ hs₀K)
  refine ⟨‖F s₀‖ / 7, by positivity, fun σ τ hσ1 hσ2 hτ => ?_⟩
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hsK : s ∈ K := by
    refine ⟨by simp [s]; linarith, by simp [s]; linarith, ?_, ?_⟩
    · simp [s]; linarith [(abs_le.mp hτ).1]
    · simp [s]; linarith [(abs_le.mp hτ).2]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
  have hmin : ‖F s₀‖ ≤ ‖s - 1‖ * ‖riemannZeta s‖ := by
    have h := hs₀_min hsK
    simpa [F, Function.update_of_ne hs1, norm_mul] using h
  have hs1_le7 : ‖s - 1‖ ≤ 7 := by
    have hrew : s - 1 = ((σ - 1 : ℝ) : ℂ) + (τ : ℂ) * I := by dsimp only [s]; push_cast; ring
    rw [hrew]
    calc ‖((σ - 1 : ℝ) : ℂ) + (τ : ℂ) * I‖
        ≤ ‖((σ - 1 : ℝ) : ℂ)‖ + ‖(τ : ℂ) * I‖ := norm_add_le _ _
      _ = |σ - 1| + |τ| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one]
      _ ≤ 1 + 6 := add_le_add (by rw [abs_of_pos (by linarith)]; linarith) hτ
      _ = 7 := by norm_num
  have h1 : ‖F s₀‖ ≤ 7 * ‖riemannZeta s‖ :=
    hmin.trans (mul_le_mul_of_nonneg_right hs1_le7 (norm_nonneg _))
  linarith

/-- The inverse of a primitive Dirichlet character is primitive. -/
lemma isPrimitive_inv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (χ⁻¹).IsPrimitive := by
  have hft : ∀ d : ℕ, χ.FactorsThrough d ↔ (χ⁻¹).FactorsThrough d := by
    intro d
    constructor
    · rintro ⟨hd, ψ, hψ⟩
      exact ⟨hd, ψ⁻¹, by rw [map_inv, hψ]⟩
    · rintro ⟨hd, ψ, hψ⟩
      exact ⟨hd, ψ⁻¹, by rw [map_inv, ← hψ, inv_inv]⟩
  have hset : (χ⁻¹).conductorSet = χ.conductorSet := by
    ext d; exact (hft d).symm
  rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
  rw [DirichletCharacter.conductor, hset]
  exact hχ

/-- Regime 1 (`|t| ≤ 6`): `-(1 / 100) * log log X - C₁ ≤ log ‖ψ.LFunction (1 + 1/log X + it)‖`. -/
theorem log_L_regime1 :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (X : ℝ), Real.exp 100 ≤ X →
        ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
          (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ t : ℝ, |t| ≤ 6 →
            -(1 / 100 : ℝ) * Real.log (Real.log X) - C₁ ≤
              Real.log ‖ψ.LFunction (((1 + 1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨c_lo, hc_lo, hzeta6⟩ := zeta_compact_strip_six
  obtain ⟨c_np, hc_np, hnp⟩ := OpenAI.PrimeGaps.nonprincipal_strip_lower (ε := 1 / 100) (by norm_num) (by norm_num)
  set C₁ : ℝ := max 1 (max (-Real.log c_lo) (-Real.log c_np + 1))
  refine ⟨C₁, le_max_left _ _, fun X hX q _ ψ hprim hq t ht => ?_⟩
  have hlogX : 100 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 100) hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hllX_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
  set σ : ℝ := 1 + 1 / Real.log X
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX_pos]
  have hσ_le2 : σ ≤ 2 := by
    dsimp only [σ]
    have : 1 / Real.log X ≤ 1 := (div_le_one hlogX_pos).mpr (by linarith)
    linarith
  by_cases hψ1 : ψ = 1
  · have hq1 : q = 1 := by
      have hc := (DirichletCharacter.isPrimitive_def ψ).mp hprim
      rw [hψ1, DirichletCharacter.conductor_one] at hc
      exact hc.symm
    subst hq1
    rw [hψ1, DirichletCharacter.LFunction_modOne_eq]
    have hlo := hzeta6 σ t hσ_gt1 hσ_le2 ht
    have hlog := Real.log_le_log hc_lo hlo
    have hC1 : -Real.log c_lo ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  · have hlo := hnp q ψ hprim hψ1 σ t hσ_gt1.le hσ_le2
    rw [mul_comm I (t : ℂ)] at hlo
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
    have hlog_lo := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul hc_np.ne' (by positivity), Real.log_rpow (by positivity)] at hlog_lo
    have hbase : ((q : ℝ) + 2) * (|t| + 2) ≤ 24 * (Real.log X) ^ (1 / 125 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hq2 : (q : ℝ) + 2 ≤ 3 * (Real.log X) ^ (1 / 125 : ℝ) := by linarith only [hq, h1]
      have ht2 : |t| + 2 ≤ 8 := by linarith only [ht]
      have hq_nn : 0 ≤ (q : ℝ) + 2 := by positivity
      have ht_nn : 0 ≤ |t| + 2 := by positivity
      nlinarith only [hq2, ht2, hq_nn, ht_nn, h1]
    have hlog_base : Real.log (((q : ℝ) + 2) * (|t| + 2)) ≤ Real.log 24 + (1 / 125) * Real.log (Real.log X) := by
      have h := Real.log_le_log (by positivity) hbase
      rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hlogX_pos _).ne', Real.log_rpow hlogX_pos] at h
    have hlog24 : Real.log 24 ≤ 4 := by
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) (by linarith only [exp_four_ge] : (24 : ℝ) ≤ Real.exp 4)
    have hC1 : -Real.log c_np + 1 ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
    linarith

/-- Regime 2 (`6 < |t| ≤ exp((log X)^{1/5})`): `-(1 / 2) * log log X - C₂ ≤ log ‖ψ.LFunction (1 + 1/log X + it)‖`. -/
theorem log_L_regime2 :
    ∃ C₂ : ℝ, 1 ≤ C₂ ∧
      ∀ (X : ℝ), Real.exp 100 ≤ X →
        ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
          (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ t : ℝ, 6 < |t| → |t| ≤ Real.exp ((Real.log X) ^ (1 / 5 : ℝ)) →
            -(1 / 2 : ℝ) * Real.log (Real.log X) - C₂ ≤
              Real.log ‖ψ.LFunction (((1 + 1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨c_cl, hc_pos, hc_le, hzfr⟩ := classical_LFunction_zfr
  set C₂ : ℝ := max 1 (Real.log (4 / c_cl) + Real.log (576 * (100000 + Real.log (16 / c_cl))) + 10)
  refine ⟨C₂, le_max_left _ _, fun X hX q _ ψ hq t ht_lo ht_hi => ?_⟩
  have hlogX : 100 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 100) hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  set Q_t : ℝ := ((q : ℝ) + 2) * (|t| + 3)
  have hQt_ge : 27 ≤ Q_t := by dsimp only [Q_t]; nlinarith only [hqR, ht_lo]
  have hlogQt_ge3 : 3 ≤ Real.log Q_t := by
    have he3 : Real.exp 3 ≤ 27 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have he2_le : Real.exp 1 * Real.exp 1 ≤ 9 := by nlinarith only [Real.exp_one_lt_d9, he1_pos]
      nlinarith only [he2_le, Real.exp_one_lt_d9, he1_pos]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) (by linarith only [hQt_ge, he3] : Real.exp 3 ≤ Q_t)
  set η : ℝ := c_cl / (2 * Real.log Q_t)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ 1 / 4 := by
    dsimp only [η]
    have hden : (1 : ℝ) ≤ 2 * Real.log Q_t := by linarith
    exact (div_le_self hc_pos.le hden).trans hc_le
  set U : ℝ := 100 + 10002 * Real.log Q_t
  have hU_ge1 : 1 ≤ U := by dsimp only [U]; linarith
  have hdisk_nz : ∀ w ∈ Metric.closedBall (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I) (3 * η / 4),
      ψ.LFunction w ≠ 0 := by
    intro w hw
    have hdist : ‖w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 3 * η / 4 := by
      simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
    have hre : |w.re - (1 + η / 4)| ≤ 3 * η / 4 := by
      simpa using (Complex.abs_re_le_norm (w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I))).trans hdist
    have him : |w.im - t| ≤ 3 * η / 4 := by
      simpa using (Complex.abs_im_le_norm (w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I))).trans hdist
    have hw_im5 : 5 ≤ |w.im| := by
      have h1 := abs_sub_abs_le_abs_sub t w.im
      rw [abs_sub_comm] at h1; linarith
    have hw_im_hi : |w.im| + 2 ≤ |t| + 3 := by
      have h1 := abs_sub_abs_le_abs_sub w.im t
      linarith
    have hlog_mono : Real.log (((q : ℝ) + 2) * (|w.im| + 2)) ≤ Real.log Q_t :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hw_im_hi (by positivity))
    have hlog_w_pos : 0 < Real.log (((q : ℝ) + 2) * (|w.im| + 2)) :=
      Real.log_pos (by nlinarith only [hqR, hw_im5])
    have hre_ge : 1 - c_cl / Real.log (((q : ℝ) + 2) * (|w.im| + 2)) ≤ w.re := by
      have h1 : η / 2 ≤ c_cl / Real.log (((q : ℝ) + 2) * (|w.im| + 2)) := by
        calc η / 2 = c_cl / (4 * Real.log Q_t) := by dsimp only [η]; ring
          _ ≤ c_cl / Real.log Q_t := div_le_div_of_nonneg_left hc_pos.le (by linarith) (by linarith)
          _ ≤ c_cl / Real.log (((q : ℝ) + 2) * (|w.im| + 2)) :=
              div_le_div_of_nonneg_left hc_pos.le hlog_w_pos hlog_mono
      linarith [(abs_le.mp hre).1]
    have h := hzfr q ψ hw_im5 hre_ge
    rwa [Complex.re_add_im w] at h
  have hdisk_ub : ∀ w ∈ Metric.closedBall (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I) (3 * η / 4),
      ‖ψ.LFunction w‖ ≤ Real.exp U := by
    intro w hw
    have hdist : ‖w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 3 * η / 4 := by
      simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
    have hre : |w.re - (1 + η / 4)| ≤ 3 * η / 4 := by
      simpa using (Complex.abs_re_le_norm (w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I))).trans hdist
    have him : |w.im - t| ≤ 3 * η / 4 := by
      simpa using (Complex.abs_im_le_norm (w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I))).trans hdist
    have hw_re_lo : 3 / 4 ≤ w.re := by linarith [(abs_le.mp hre).1]
    have hw_re_hi : w.re ≤ 2 := by linarith [(abs_le.mp hre).2]
    have hw_im4 : 4 ≤ |w.im| := by
      have h1 := abs_sub_abs_le_abs_sub t w.im
      rw [abs_sub_comm] at h1; linarith
    have hw_im_hi : |w.im| + 2 ≤ Q_t := by
      have h1 := abs_sub_abs_le_abs_sub w.im t
      have h2 : |w.im| + 2 ≤ |t| + 3 := by linarith only [h1, him, hη_le]
      dsimp only [Q_t]; nlinarith only [hqR, h2, ht_lo]
    have hrich := richert_LFunction_bound ψ hw_re_lo hw_re_hi hw_im4
    rw [Complex.re_add_im w] at hrich
    have hmax1 : (max 0 (1 - w.re)) ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (le_max_left _ _) (max_le zero_le_one (by linarith)) (by norm_num)
    have h100e : 100 * Real.exp 80 ≤ Real.exp 100 := by
      have h100 : (100 : ℝ) ≤ Real.exp 20 := by linarith only [exp_twenty_ge]
      calc 100 * Real.exp 80 ≤ Real.exp 20 * Real.exp 80 := mul_le_mul_of_nonneg_right h100 (Real.exp_pos _).le
        _ = Real.exp 100 := by rw [← Real.exp_add]; norm_num
    have hlog_w : Real.log (|w.im| + 2) ≤ Q_t :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hpow : (|w.im| + 2) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)) ≤ Q_t ^ (10000 : ℝ) := by
      have hbase_nn : (0 : ℝ) ≤ |w.im| + 2 := by linarith only [abs_nonneg w.im]
      have hexp_nn : (0 : ℝ) ≤ 10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (le_max_left _ _) _)
      calc (|w.im| + 2) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ))
          ≤ Q_t ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)) :=
            Real.rpow_le_rpow hbase_nn hw_im_hi hexp_nn
        _ ≤ Q_t ^ (10000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hQt_ge]) (by linarith only [hmax1])
    have hq_le_Qt : (q : ℝ) ≤ Q_t := by dsimp only [Q_t]; nlinarith only [hqR, ht_lo]
    have hQt_nn : (0 : ℝ) ≤ Q_t := by linarith only [hQt_ge]
    have hpow_nn : (0 : ℝ) ≤ (|w.im| + 2) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)) :=
      Real.rpow_nonneg (by linarith only [abs_nonneg w.im]) _
    have hQt10000_nn : (0 : ℝ) ≤ Q_t ^ (10000 : ℝ) := Real.rpow_nonneg hQt_nn _
    have he100Q_nn : (0 : ℝ) ≤ Real.exp 100 * Q_t := mul_nonneg (Real.exp_pos 100).le hQt_nn
    calc ‖ψ.LFunction w‖
        ≤ Real.exp 100 * Q_t * Q_t ^ (10000 : ℝ) * Q_t := by
          refine hrich.trans ?_
          have h1 : 100 * Real.exp 80 * (q : ℝ) ≤ Real.exp 100 * Q_t :=
            mul_le_mul h100e hq_le_Qt (by linarith only [hqR]) (Real.exp_pos 100).le
          have h2 : 100 * Real.exp 80 * (q : ℝ) *
              (|w.im| + 2) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)) ≤
              Real.exp 100 * Q_t * Q_t ^ (10000 : ℝ) :=
            mul_le_mul h1 hpow hpow_nn he100Q_nn
          exact mul_le_mul h2 hlog_w (Real.log_nonneg (by linarith only [hw_im4]))
            (mul_nonneg he100Q_nn hQt10000_nn)
      _ = Real.exp U := by
          have hQt_pos : 0 < Q_t := by linarith only [hQt_ge]
          have hQt_exp : Q_t = Real.exp (Real.log Q_t) := (Real.exp_log hQt_pos).symm
          have hQt_pow : Q_t ^ (10000 : ℝ) = Real.exp (10000 * Real.log Q_t) := by
            rw [Real.rpow_def_of_pos hQt_pos, mul_comm]
          dsimp only [U]
          calc Real.exp 100 * Q_t * Q_t ^ (10000 : ℝ) * Q_t
              = Real.exp 100 * Real.exp (Real.log Q_t) *
                  Real.exp (10000 * Real.log Q_t) * Real.exp (Real.log Q_t) := by
                rw [hQt_pow, ← hQt_exp]
            _ = Real.exp (100 + Real.log Q_t + 10000 * Real.log Q_t + Real.log Q_t) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            _ = Real.exp (100 + 10002 * Real.log Q_t) := by congr 1; ring
  have hlow := log_L_lower_from_zfr ψ hη_pos hη_le (one_div_pos.mpr hlogX_pos)
    ((div_le_one hlogX_pos).mpr (by linarith)) hU_ge1 (by linarith) hdisk_nz hdisk_ub
  have hlogQt_hi : Real.log Q_t ≤ 5 * (Real.log X) ^ (1 / 5 : ℝ) := by
    have hL15 : (1 : ℝ) ≤ (Real.log X) ^ (1 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hq2 : (q : ℝ) + 2 ≤ 3 * (Real.log X) ^ (1 / 125 : ℝ) := by
      have : (1 : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    have ht3 : |t| + 3 ≤ 4 * Real.exp ((Real.log X) ^ (1 / 5 : ℝ)) := by
      have : (1 : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 5 : ℝ)) := Real.one_le_exp (by positivity)
      linarith
    have hprod : Q_t ≤ 12 * (Real.log X) ^ (1 / 125 : ℝ) * Real.exp ((Real.log X) ^ (1 / 5 : ℝ)) := by
      dsimp only [Q_t]
      have h1 := mul_le_mul hq2 ht3 (by positivity) (by positivity)
      linarith only [h1]
    have hlog := Real.log_le_log (by linarith only [hQt_ge]) hprod
    have hrhs : Real.log (12 * (Real.log X) ^ (1 / 125 : ℝ) * Real.exp ((Real.log X) ^ (1 / 5 : ℝ))) =
        Real.log 12 + (1 / 125 : ℝ) * Real.log (Real.log X) + (Real.log X) ^ (1 / 5 : ℝ) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hlogX_pos _).ne',
        Real.log_rpow hlogX_pos, Real.log_exp]
    rw [hrhs] at hlog
    have h12 : Real.log 12 ≤ 3 := by
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) (by linarith only [exp_three_ge] : (12 : ℝ) ≤ Real.exp 3)
    have hll_le : (1 / 125 : ℝ) * Real.log (Real.log X) ≤ (Real.log X) ^ (1 / 5 : ℝ) := by
      have h1 : Real.log ((Real.log X) ^ (1 / 5 : ℝ)) ≤ (Real.log X) ^ (1 / 5 : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      rw [Real.log_rpow hlogX_pos] at h1
      linarith
    linarith only [hlog, h12, hll_le, hL15]
  have hlog_logQt : Real.log (Real.log Q_t) ≤ (1 / 5 : ℝ) * Real.log (Real.log X) + 2 := by
    have h := Real.log_le_log (by linarith only [hlogQt_ge3]) hlogQt_hi
    have hrhs : Real.log (5 * (Real.log X) ^ (1 / 5 : ℝ)) =
        Real.log 5 + (1 / 5 : ℝ) * Real.log (Real.log X) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hlogX_pos _).ne', Real.log_rpow hlogX_pos]
    rw [hrhs] at h
    have h5 : Real.log 5 ≤ 2 := by
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) (by linarith only [exp_two_ge] : (5 : ℝ) ≤ Real.exp 2)
    linarith only [h, h5]
  have hterm1 : Real.log (2 / η) = Real.log (4 / c_cl) + Real.log (Real.log Q_t) := by
    rw [show 2 / η = (4 / c_cl) * Real.log Q_t by dsimp only [η]; field_simp [hc_pos.ne']; ring,
      Real.log_mul (by positivity) (by linarith)]
  have hterm2 : Real.log (576 * (U + Real.log (8 / η))) ≤
      Real.log (576 * (100000 + Real.log (16 / c_cl))) + Real.log (Real.log Q_t) := by
    have h8η : Real.log (8 / η) = Real.log (16 / c_cl) + Real.log (Real.log Q_t) := by
      rw [show 8 / η = (16 / c_cl) * Real.log Q_t by dsimp only [η]; field_simp [hc_pos.ne']; ring,
        Real.log_mul (by positivity) (by linarith)]
    have hll_le_l : Real.log (Real.log Q_t) ≤ Real.log Q_t :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlog16_nn : 0 ≤ Real.log (16 / c_cl) := Real.log_nonneg (by
      have : (64 : ℝ) ≤ 16 / c_cl := (le_div_iff₀ hc_pos).mpr (by linarith)
      linarith)
    have hsum : U + Real.log (8 / η) ≤ (100000 + Real.log (16 / c_cl)) * Real.log Q_t := by
      rw [h8η]; dsimp only [U]; nlinarith only [hlogQt_ge3, hll_le_l, hlog16_nn]
    have hmul := Real.log_le_log (by
      have hnn : 0 ≤ Real.log (Real.log Q_t) := Real.log_nonneg (by linarith only [hlogQt_ge3])
      rw [h8η]; linarith only [hU_ge1, hlog16_nn, hnn]) (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 576))
    have hrhs : Real.log ((576 * (100000 + Real.log (16 / c_cl))) * Real.log Q_t) =
        Real.log (576 * (100000 + Real.log (16 / c_cl))) + Real.log (Real.log Q_t) :=
      Real.log_mul (by positivity) (by linarith only [hlogQt_ge3])
    rwa [← mul_assoc, hrhs] at hmul
  have hC2_ge : Real.log (4 / c_cl) + Real.log (576 * (100000 + Real.log (16 / c_cl))) + 10 ≤ C₂ :=
    le_max_right _ _
  have hllX_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith only [hlogX])
  linarith only [hlow, hterm1, hterm2, hlog_logQt, hC2_ge, hllX_nn]

/-- Regime 3 (`exp((log X)^{1/5}) < |t| ≤ X^2`): `-(7 / 10) * log log X - C₃ ≤ log ‖ψ.LFunction (1 + 1/log X + it)‖`
from `vk_LFunction_zfr` + Richert bound + `log_L_lower_from_zfr`. -/
theorem log_L_regime3 :
    ∃ C₃ : ℝ, 1 ≤ C₃ ∧
      ∀ (X : ℝ), Real.exp ((101 : ℝ) ^ 5) ≤ X →
        ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
          (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ t : ℝ, Real.exp ((Real.log X) ^ (1 / 5 : ℝ)) < |t| → |t| ≤ X ^ 2 →
            -(7 / 10 : ℝ) * Real.log (Real.log X) - C₃ ≤
              Real.log ‖ψ.LFunction (((1 + 1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨c_vk, hc_pos, hc_le, hzfr⟩ := vk_LFunction_zfr
  set C₃ : ℝ := max 1
    (Real.log (4 / c_vk) + Real.log (576 * (11000 + Real.log (16 / c_vk))) +
      (4 / 3) * Real.log 40 + 20)
  refine ⟨C₃, le_max_left _ _, fun X hX q _ ψ hq t ht_lo ht_hi => ?_⟩
  have hlogX_101 : (101 : ℝ) ^ 5 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogX_15 : 101 ≤ (Real.log X) ^ (1 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hlogX_101 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_natCast (101 : ℝ) 5, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have ht_101 : Real.exp 101 ≤ |t| := (Real.exp_le_exp.mpr hlogX_15).trans ht_lo.le
  have ht5 : 5 ≤ |t| := by
    have h1 : (5 : ℝ) ≤ Real.exp 101 :=
      (by linarith only [exp_three_ge] : (5 : ℝ) ≤ Real.exp 3).trans (Real.exp_le_exp.mpr (by norm_num))
    linarith
  set Lt : ℝ := Real.log (|t| + 3)
  set LLt : ℝ := Real.log Lt
  have hLt_ge101 : 101 ≤ Lt := by
    simpa [Lt, Real.log_exp] using Real.log_le_log (Real.exp_pos 101) (by linarith : Real.exp 101 ≤ |t| + 3)
  have hLt_pos : 0 < Lt := by linarith
  have hLLt_ge4 : 4 ≤ LLt := by
    have hexp4 : Real.exp 4 ≤ 101 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      have he2 : Real.exp 2 ≤ 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
      nlinarith only [he2, Real.exp_pos 2]
    simpa [LLt, Real.log_exp] using Real.log_le_log (Real.exp_pos 4) (hexp4.trans hLt_ge101)
  have hLLt_pos : 0 < LLt := by linarith only [hLLt_ge4]
  set η : ℝ := c_vk / (2 * (Lt ^ (2 / 3 : ℝ) * LLt ^ (1 / 3 : ℝ)))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hden_ge2 : 2 ≤ 2 * (Lt ^ (2 / 3 : ℝ) * LLt ^ (1 / 3 : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Lt ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith only [hLt_ge101]) (by norm_num)
    have h2 : (1 : ℝ) ≤ LLt ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith only [hLLt_ge4]) (by norm_num)
    nlinarith only [h1, h2]
  have hη_le : η ≤ 1 / 4 := (div_le_self hc_pos.le (by linarith)).trans hc_le
  set U : ℝ := 10100 + 2 * LLt
  have hU_ge1 : 1 ≤ U := by dsimp only [U]; linarith
  have hdisk_nz : ∀ w ∈ Metric.closedBall (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I) (3 * η / 4),
      ψ.LFunction w ≠ 0 := by
    intro w hw
    have hdist : ‖w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 3 * η / 4 := by
      simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
    have hre : |w.re - (1 + η / 4)| ≤ 3 * η / 4 := by
      simpa using (Complex.abs_re_le_norm (w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I))).trans hdist
    have him : |w.im - t| ≤ 3 * η / 4 := by
      simpa using (Complex.abs_im_le_norm (w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I))).trans hdist
    have hw_im_lo : |t| - 1 ≤ |w.im| := by
      have h1 := abs_sub_abs_le_abs_sub t w.im
      rw [abs_sub_comm] at h1; linarith
    have hw_exp100 : Real.exp 100 ≤ |w.im| := by
      have hgap : Real.exp 100 + 1 ≤ Real.exp 101 := by
        rw [show (101 : ℝ) = 100 + 1 by norm_num, Real.exp_add]
        have h100 : (1 : ℝ) ≤ Real.exp 100 := Real.one_le_exp (by norm_num)
        nlinarith only [h100, Real.exp_one_gt_d9]
      linarith only [hgap, ht_101, hw_im_lo]
    have hw_log_lo : (Real.log X) ^ (1 / 5 : ℝ) ≤ Real.log (|w.im| + 2) := by
      have h1 : Real.exp ((Real.log X) ^ (1 / 5 : ℝ)) ≤ |w.im| + 2 := by linarith
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
    have hq_vk : (q : ℝ) ≤ (Real.log (|w.im| + 2)) ^ (1 / 25 : ℝ) := by
      calc (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) := hq
        _ = ((Real.log X) ^ (1 / 5 : ℝ)) ^ (1 / 25 : ℝ) := by
            rw [← Real.rpow_mul hlogX_pos.le]; norm_num
        _ ≤ (Real.log (|w.im| + 2)) ^ (1 / 25 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hw_log_lo (by norm_num)
    have hw_im_hi : |w.im| + 2 ≤ |t| + 3 := by
      have h1 := abs_sub_abs_le_abs_sub w.im t
      linarith
    have hLw_le : Real.log (|w.im| + 2) ≤ Lt := Real.log_le_log (by positivity) hw_im_hi
    have hLw_pos : 0 < Real.log (|w.im| + 2) := lt_of_lt_of_le (by positivity) hw_log_lo
    have hLLw_le : Real.log (Real.log (|w.im| + 2)) ≤ LLt := Real.log_le_log hLw_pos hLw_le
    have hLLw_pos : 0 < Real.log (Real.log (|w.im| + 2)) := by
      have h2 : (2 : ℝ) ≤ Real.log (|w.im| + 2) := by linarith
      exact Real.log_pos (by linarith)
    have hre_ge : 1 - c_vk / ((Real.log (|w.im| + 2)) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log (|w.im| + 2))) ^ (1 / 3 : ℝ)) ≤ w.re := by
      have hden_le : (Real.log (|w.im| + 2)) ^ (2 / 3 : ℝ) * (Real.log (Real.log (|w.im| + 2))) ^ (1 / 3 : ℝ) ≤
          Lt ^ (2 / 3 : ℝ) * LLt ^ (1 / 3 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow hLw_pos.le hLw_le (by norm_num))
          (Real.rpow_le_rpow hLLw_pos.le hLLw_le (by norm_num)) (by positivity) (by positivity)
      have h1 : η / 2 ≤ c_vk / ((Real.log (|w.im| + 2)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (|w.im| + 2))) ^ (1 / 3 : ℝ)) := by
        calc η / 2 = c_vk / (4 * (Lt ^ (2 / 3 : ℝ) * LLt ^ (1 / 3 : ℝ))) := by dsimp only [η]; ring
          _ ≤ c_vk / (Lt ^ (2 / 3 : ℝ) * LLt ^ (1 / 3 : ℝ)) :=
              div_le_div_of_nonneg_left hc_pos.le (by positivity) (by linarith only [hden_ge2])
          _ ≤ _ := div_le_div_of_nonneg_left hc_pos.le (by positivity) hden_le
      linarith [(abs_le.mp hre).1]
    have h := hzfr q ψ hw_exp100 hq_vk hre_ge
    rwa [Complex.re_add_im w] at h
  have hdisk_ub : ∀ w ∈ Metric.closedBall (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I) (3 * η / 4),
      ‖ψ.LFunction w‖ ≤ Real.exp U := by
    intro w hw
    have hdist : ‖w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 3 * η / 4 := by
      simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
    have hre : |w.re - (1 + η / 4)| ≤ 3 * η / 4 := by
      simpa using (Complex.abs_re_le_norm (w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I))).trans hdist
    have him : |w.im - t| ≤ 3 * η / 4 := by
      simpa using (Complex.abs_im_le_norm (w - (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I))).trans hdist
    have hw_re_lo : 3 / 4 ≤ w.re := by linarith [(abs_le.mp hre).1]
    have hw_re_hi : w.re ≤ 2 := by linarith [(abs_le.mp hre).2]
    have hw_im4 : 4 ≤ |w.im| := by
      have h1 := abs_sub_abs_le_abs_sub t w.im
      rw [abs_sub_comm] at h1; linarith
    have hw_im_hi : |w.im| + 2 ≤ |t| + 3 := by
      have h1 := abs_sub_abs_le_abs_sub w.im t
      linarith
    have hrich := richert_LFunction_bound ψ hw_re_lo hw_re_hi hw_im4
    rw [Complex.re_add_im w] at hrich
    have hη_lt : η / 2 ≤ Lt ^ (-(2 / 3 : ℝ)) := by
      have hLL1 : (1 : ℝ) ≤ LLt ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hc1 : c_vk / 4 ≤ 1 := by linarith
      calc η / 2 = (c_vk / 4) / (Lt ^ (2 / 3 : ℝ) * LLt ^ (1 / 3 : ℝ)) := by dsimp only [η]; ring
        _ ≤ 1 / (Lt ^ (2 / 3 : ℝ) * 1) :=
            div_le_div₀ zero_le_one hc1 (by positivity) (mul_le_mul_of_nonneg_left hLL1 (by positivity))
        _ = Lt ^ (-(2 / 3 : ℝ)) := by rw [mul_one, one_div, Real.rpow_neg hLt_pos.le]
    have hmax_le : max 0 (1 - w.re) ≤ Lt ^ (-(2 / 3 : ℝ)) :=
      max_le (by positivity) (by linarith [(abs_le.mp hre).1])
    have hexp_le : (max 0 (1 - w.re)) ^ (3 / 2 : ℝ) * Lt ≤ 1 := by
      have h1 : (max 0 (1 - w.re)) ^ (3 / 2 : ℝ) ≤ Lt ^ (-1 : ℝ) := by
        calc (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)
            ≤ (Lt ^ (-(2 / 3 : ℝ))) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (le_max_left _ _) hmax_le (by norm_num)
          _ = Lt ^ (-1 : ℝ) := by rw [← Real.rpow_mul hLt_pos.le]; norm_num
      calc (max 0 (1 - w.re)) ^ (3 / 2 : ℝ) * Lt ≤ Lt ^ (-1 : ℝ) * Lt :=
            mul_le_mul_of_nonneg_right h1 hLt_pos.le
        _ = 1 := by rw [Real.rpow_neg_one]; field_simp [hLt_pos.ne']
    have hpow_le : (|w.im| + 2) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)) ≤ Real.exp 10000 := by
      have h1 : (|w.im| + 2) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)) ≤
          (|t| + 3) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hw_im_hi (by positivity)
      refine h1.trans ?_
      rw [Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_exp.mpr (by nlinarith only [hexp_le])
    have hq_le_Lt : (q : ℝ) ≤ Lt := by
      have h1 : (Real.log X) ^ (1 / 5 : ℝ) ≤ Lt := by
        simpa [Lt, Real.log_exp] using Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp ((Real.log X) ^ (1 / 5 : ℝ)) ≤ |t| + 3)
      calc (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) := hq
        _ ≤ (Real.log X) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ ≤ Lt := h1
    have hlogw_le : Real.log (|w.im| + 2) ≤ Lt := Real.log_le_log (by positivity) hw_im_hi
    have h100e : 100 * Real.exp 80 ≤ Real.exp 100 := by
      have h100 : (100 : ℝ) ≤ Real.exp 20 := by linarith only [exp_twenty_ge]
      calc 100 * Real.exp 80 ≤ Real.exp 20 * Real.exp 80 := mul_le_mul_of_nonneg_right h100 (Real.exp_pos _).le
        _ = Real.exp 100 := by rw [← Real.exp_add]; norm_num
    have hpow_nn : (0 : ℝ) ≤ (|w.im| + 2) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)) :=
      Real.rpow_nonneg (by linarith only [abs_nonneg w.im]) _
    have he100L_nn : (0 : ℝ) ≤ Real.exp 100 * Lt := mul_nonneg (Real.exp_pos 100).le hLt_pos.le
    calc ‖ψ.LFunction w‖
        ≤ Real.exp 100 * Lt * Real.exp 10000 * Lt := by
          refine hrich.trans ?_
          have h1 : 100 * Real.exp 80 * (q : ℝ) ≤ Real.exp 100 * Lt :=
            mul_le_mul h100e hq_le_Lt (Nat.cast_nonneg q) (Real.exp_pos 100).le
          have h2 : 100 * Real.exp 80 * (q : ℝ) *
              (|w.im| + 2) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)) ≤
              Real.exp 100 * Lt * Real.exp 10000 :=
            mul_le_mul h1 hpow_le hpow_nn he100L_nn
          exact mul_le_mul h2 hlogw_le (Real.log_nonneg (by linarith only [hw_im4]))
            (mul_nonneg he100L_nn (Real.exp_pos 10000).le)
      _ = Real.exp U := by
          dsimp only [U]
          rw [show (10100 : ℝ) + 2 * LLt = 100 + 10000 + (LLt + LLt) by ring,
            Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hLt_pos]
          ring
  have hlow := log_L_lower_from_zfr ψ hη_pos hη_le (one_div_pos.mpr hlogX_pos)
    ((div_le_one hlogX_pos).mpr (by linarith)) hU_ge1 ht5 hdisk_nz hdisk_ub
  have hLt_hi : Lt ≤ 3 * Real.log X := by
    have hX_ge3 : 3 ≤ X := by
      have : (3 : ℝ) ≤ Real.exp ((101 : ℝ) ^ 5) :=
        (by linarith only [exp_three_ge] : (3 : ℝ) ≤ Real.exp 3).trans
          (Real.exp_le_exp.mpr (by norm_num))
      linarith
    have ht3_le : |t| + 3 ≤ X ^ 3 := by
      have hX2 : 3 ≤ X ^ 2 := by nlinarith only [hX_ge3]
      have hX3 : 2 * X ^ 2 ≤ X ^ 3 := by nlinarith only [hX_ge3]
      linarith only [ht_hi, hX2, hX3]
    have h := Real.log_le_log (by linarith) ht3_le
    rwa [Real.log_pow] at h
  have hLLt_hi : LLt ≤ Real.log (Real.log X) + 2 := by
    have h := Real.log_le_log hLt_pos hLt_hi
    rw [Real.log_mul (by norm_num) hlogX_pos.ne'] at h
    have h3 : Real.log 3 ≤ 2 := by
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) (by linarith only [exp_two_ge] : (3 : ℝ) ≤ Real.exp 2)
    linarith
  have hterm1 : Real.log (2 / η) =
      Real.log (4 / c_vk) + (2 / 3 : ℝ) * LLt + (1 / 3 : ℝ) * Real.log LLt := by
    have hrew : 2 / η = (4 / c_vk) * (Lt ^ (2 / 3 : ℝ) * LLt ^ (1 / 3 : ℝ)) := by
      dsimp only [η]; field_simp [hc_pos.ne']; ring
    rw [hrew, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hLt_pos, Real.log_rpow hLLt_pos]
    ring
  have hterm2 : Real.log (576 * (U + Real.log (8 / η))) ≤
      Real.log (576 * (11000 + Real.log (16 / c_vk))) + Real.log LLt := by
    have h8η : Real.log (8 / η) = Real.log (16 / c_vk) + (2 / 3 : ℝ) * LLt + (1 / 3 : ℝ) * Real.log LLt := by
      have hrew : 8 / η = (16 / c_vk) * (Lt ^ (2 / 3 : ℝ) * LLt ^ (1 / 3 : ℝ)) := by
        dsimp only [η]; field_simp [hc_pos.ne']; ring
      rw [hrew, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hLt_pos, Real.log_rpow hLLt_pos]
      ring
    have hlogLL_le : Real.log LLt ≤ LLt := (Real.log_le_sub_one_of_pos hLLt_pos).trans (by linarith)
    have hlog16_nn : 0 ≤ Real.log (16 / c_vk) := Real.log_nonneg (by
      have : (64 : ℝ) ≤ 16 / c_vk := (le_div_iff₀ hc_pos).mpr (by linarith)
      linarith)
    have hsum : U + Real.log (8 / η) ≤ (11000 + Real.log (16 / c_vk)) * LLt := by
      rw [h8η]; dsimp only [U]; nlinarith only [hLLt_ge4, hlogLL_le, hlog16_nn]
    have hmul := Real.log_le_log (by
      have hnn : 0 ≤ Real.log LLt := Real.log_nonneg (by linarith only [hLLt_ge4])
      rw [h8η]; linarith only [hU_ge1, hlog16_nn, hLLt_pos, hnn])
      (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 576))
    rwa [← mul_assoc, Real.log_mul (by positivity) hLLt_pos.ne'] at hmul
  have hlogLL_lin : (4 / 3 : ℝ) * Real.log LLt ≤ (1 / 30 : ℝ) * LLt + (4 / 3 : ℝ) * Real.log 40 := by
    have h := log_le_mul_add (ε := 1 / 40) (y := LLt) (by norm_num) hLLt_pos
    rw [show (1 : ℝ) / (1 / 40 : ℝ) = 40 by norm_num] at h
    linarith only [h]
  have hC3_ge : Real.log (4 / c_vk) + Real.log (576 * (11000 + Real.log (16 / c_vk))) +
      (4 / 3) * Real.log 40 + 20 ≤ C₃ := le_max_right _ _
  linarith only [hlow, hterm1, hterm2, hlogLL_lin, hLLt_hi, hC3_ge]

/-- Concrete non-vacuity witness for `RegimeBounds`, jointly exercising `log_L_regime1`,
`log_L_regime2`, and `log_L_regime3` at `X = Real.exp (101 ^ 5)`, `q = 1`, `ψ = 1`. -/
example :
    ∃ C₁ C₂ C₃ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ 1 ≤ C₃ ∧
      let X : ℝ := Real.exp ((101 : ℝ) ^ 5);
      (-(1 / 100 : ℝ) * Real.log (Real.log X) - C₁ ≤
        Real.log ‖(1 : DirichletCharacter ℂ 1).LFunction (((1 + 1 / Real.log X : ℝ) : ℂ) + (0 : ℂ) * I)‖) ∧
      (-(1 / 2 : ℝ) * Real.log (Real.log X) - C₂ ≤
        Real.log ‖(1 : DirichletCharacter ℂ 1).LFunction (((1 + 1 / Real.log X : ℝ) : ℂ) + (10 : ℂ) * I)‖) ∧
      (-(7 / 10 : ℝ) * Real.log (Real.log X) - C₃ ≤
        Real.log ‖(1 : DirichletCharacter ℂ 1).LFunction (((1 + 1 / Real.log X : ℝ) : ℂ) + (X : ℂ) * I)‖) := by
  obtain ⟨C₁, hC₁, hr1⟩ := log_L_regime1
  obtain ⟨C₂, hC₂, hr2⟩ := log_L_regime2
  obtain ⟨C₃, hC₃, hr3⟩ := log_L_regime3
  set X : ℝ := Real.exp ((101 : ℝ) ^ 5)
  have hX100 : Real.exp 100 ≤ X := Real.exp_le_exp.mpr (by norm_num)
  have hlogX : Real.log X = (101 : ℝ) ^ 5 := Real.log_exp _
  have hq1 : ((1 : ℕ) : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) := by
    rw [Nat.cast_one, hlogX]; exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hL15 : (Real.log X) ^ (1 / 5 : ℝ) = 101 := by
    rw [hlogX, ← Real.rpow_natCast (101 : ℝ) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h10_le : |(10 : ℝ)| ≤ Real.exp ((Real.log X) ^ (1 / 5 : ℝ)) := by
    rw [hL15, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    exact (by linarith only [exp_three_ge] : (10 : ℝ) ≤ Real.exp 3).trans (Real.exp_le_exp.mpr (by norm_num))
  have hX_pos : 0 < X := Real.exp_pos _
  have hX_gt : Real.exp ((Real.log X) ^ (1 / 5 : ℝ)) < |X| := by
    rw [hL15, abs_of_pos hX_pos]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hX_le2 : |X| ≤ X ^ 2 := by
    rw [abs_of_pos hX_pos]
    have h1 : (1 : ℝ) ≤ X := Real.one_le_exp (by norm_num)
    nlinarith only [h1]
  refine ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, ?_, ?_, ?_⟩
  · simpa using hr1 X hX100 1 1 DirichletCharacter.isPrimitive_one_level_one hq1 0 (by norm_num)
  · simpa using hr2 X hX100 1 1 hq1 10 (by norm_num) h10_le
  · simpa using hr3 X le_rfl 1 1 hq1 X hX_gt hX_le2

end BallotBessel.NonPretentious
