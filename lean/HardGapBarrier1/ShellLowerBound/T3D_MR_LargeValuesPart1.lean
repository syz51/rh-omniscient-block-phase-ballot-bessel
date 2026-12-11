/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.Calculus.MeanValue
import Foundations.LibANTGL1.DirichletPolyMeanValue

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Large Values Part 1 (`T3D_MR_LargeValuesPart1`)
Pure-Mathlib MR16 Lemmas 7–8 (`sobolev_sq_le_integral`, `well_spaced_dirichlet_mean_value`,
`card_prime_tuple_prod_eq_le`, `prime_dirichlet_large_values`).
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- 1D Sobolev inequality on `[t₀ - 1/2, t₀ + 1/2]`: for any `C¹` function `f : ℝ → ℂ`,
`‖f t₀‖² ≤ 2 ∫_{t₀-1/2}^{t₀+1/2} ‖f u‖² du + ∫_{t₀-1/2}^{t₀+1/2} ‖f' u‖² du`. -/
lemma sobolev_sq_le_integral {f f' : ℝ → ℂ} {t₀ : ℝ}
    (hderiv : ∀ u ∈ Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), HasDerivAt f (f' u) u)
    (hf' : ContinuousOn f' (Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2))) :
    ‖f t₀‖ ^ 2 ≤
      2 * (∫ u in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), ‖f u‖ ^ 2) +
      ∫ u in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), ‖f' u‖ ^ 2 := by
  set a : ℝ := t₀ - 1 / 2
  set b : ℝ := t₀ + 1 / 2
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun u hu =>
    (hderiv u hu).continuousAt.continuousWithinAt
  have hnorm_deriv : ∀ u ∈ Set.Icc a b,
      HasDerivAt (fun s : ℝ => ‖f s‖ ^ 2) (2 * (f u * starRingEnd ℂ (f' u)).re) u := by
    intro u hu
    have h1 : HasDerivAt (fun s : ℝ => f s * starRingEnd ℂ (f s))
        (f' u * starRingEnd ℂ (f u) + f u * starRingEnd ℂ (f' u)) u := by
      have hconj : HasDerivAt (fun s : ℝ => starRingEnd ℂ (f s)) (starRingEnd ℂ (f' u)) u := by
        have hclm := Complex.conjCLE.hasFDerivAt (x := f u)
        exact hclm.comp_hasDerivAt u (hderiv u hu)
      exact (hderiv u hu).mul hconj
    have hre : HasDerivAt (fun s : ℝ => (f s * starRingEnd ℂ (f s)).re)
        (f' u * starRingEnd ℂ (f u) + f u * starRingEnd ℂ (f' u)).re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h1
    have hfun_eq : (fun s : ℝ => ‖f s‖ ^ 2) = (fun s : ℝ => (f s * starRingEnd ℂ (f s)).re) := by
      funext s
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hval_eq : (f' u * starRingEnd ℂ (f u) + f u * starRingEnd ℂ (f' u)).re =
        2 * (f u * starRingEnd ℂ (f' u)).re := by
      rw [Complex.add_re]
      have hsym : (f' u * starRingEnd ℂ (f u)).re = (f u * starRingEnd ℂ (f' u)).re := by
        have := Complex.conj_re (f' u * starRingEnd ℂ (f u))
        simp only [map_mul, Complex.conj_conj, mul_comm] at this
        linarith
      linarith
    rw [hfun_eq, ← hval_eq]; exact hre
  have hg_cont : ContinuousOn (fun u : ℝ => 2 * (f u * starRingEnd ℂ (f' u)).re) (Set.Icc a b) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (hf_cont.mul (Complex.continuous_conj.comp_continuousOn hf')))
  have hpt : ∀ u ∈ Set.Icc a b,
      ‖f t₀‖ ^ 2 ≤ ‖f u‖ ^ 2 + ∫ s in a..b, (‖f s‖ ^ 2 + ‖f' s‖ ^ 2) := by
    intro u hu
    have hsub_uIcc : Set.uIcc u t₀ ⊆ Set.Icc a b :=
      Set.uIcc_subset_Icc hu ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hnorm_deriv s (hsub_uIcc hs))
      ((hg_cont.mono hsub_uIcc).intervalIntegrable)
    have hdiff : ‖f t₀‖ ^ 2 - ‖f u‖ ^ 2 ≤ |∫ s in u..t₀, 2 * (f s * starRingEnd ℂ (f' s)).re| := by
      rw [← hftc]; exact le_abs_self _
    have habs_le : |∫ s in u..t₀, 2 * (f s * starRingEnd ℂ (f' s)).re| ≤
        ∫ s in a..b, (‖f s‖ ^ 2 + ‖f' s‖ ^ 2) := by
      have hpw : ∀ s ∈ Set.Icc a b, |2 * (f s * starRingEnd ℂ (f' s)).re| ≤ ‖f s‖ ^ 2 + ‖f' s‖ ^ 2 := by
        intro s _
        calc |2 * (f s * starRingEnd ℂ (f' s)).re|
            = 2 * |(f s * starRingEnd ℂ (f' s)).re| := by rw [abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 2 * ‖f s * starRingEnd ℂ (f' s)‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
          _ = 2 * (‖f s‖ * ‖f' s‖) := by rw [norm_mul, Complex.norm_conj]
          _ ≤ ‖f s‖ ^ 2 + ‖f' s‖ ^ 2 := by nlinarith [sq_nonneg (‖f s‖ - ‖f' s‖)]
      have hint_sq : IntervalIntegrable (fun s : ℝ => ‖f s‖ ^ 2 + ‖f' s‖ ^ 2) volume a b :=
        (((hf_cont.norm.pow 2).add (hf'.norm.pow 2)).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
      rcases le_total u t₀ with hut | htu
      · have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hut (f := fun s => 2 * (f s * starRingEnd ℂ (f' s)).re)
        have h2 : ∫ s in u..t₀, |2 * (f s * starRingEnd ℂ (f' s)).re| ≤
            ∫ s in u..t₀, (‖f s‖ ^ 2 + ‖f' s‖ ^ 2) :=
          intervalIntegral.integral_mono_on hut
            ((hg_cont.abs.mono (by rw [Set.uIcc_of_le hut]; exact Set.Icc_subset_Icc hu.1 (by dsimp only [b]; linarith))).intervalIntegrable)
            (hint_sq.mono_set (by rw [Set.uIcc_of_le hut, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hu.1 (by dsimp only [b]; linarith)))
            (fun s hs => hpw s ⟨le_trans hu.1 hs.1, le_trans hs.2 (by dsimp only [b]; linarith)⟩)
        have h3 : ∫ s in u..t₀, (‖f s‖ ^ 2 + ‖f' s‖ ^ 2) ≤ ∫ s in a..b, (‖f s‖ ^ 2 + ‖f' s‖ ^ 2) := by
          rw [intervalIntegral.integral_of_le hut, intervalIntegral.integral_of_le hab]
          exact setIntegral_mono_set (hint_sq.1) (Filter.Eventually.of_forall fun s => by positivity)
            (Filter.Eventually.of_forall fun s hs => ⟨lt_of_le_of_lt hu.1 hs.1, le_trans hs.2 (by dsimp only [b]; linarith)⟩)
        linarith
      · rw [intervalIntegral.integral_symm t₀ u, abs_neg]
        have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) htu (f := fun s => 2 * (f s * starRingEnd ℂ (f' s)).re)
        have h2 : ∫ s in t₀..u, |2 * (f s * starRingEnd ℂ (f' s)).re| ≤
            ∫ s in t₀..u, (‖f s‖ ^ 2 + ‖f' s‖ ^ 2) :=
          intervalIntegral.integral_mono_on htu
            ((hg_cont.abs.mono (by rw [Set.uIcc_of_le htu]; exact Set.Icc_subset_Icc (by dsimp only [a]; linarith) hu.2)).intervalIntegrable)
            (hint_sq.mono_set (by rw [Set.uIcc_of_le htu, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc (by dsimp only [a]; linarith) hu.2))
            (fun s hs => hpw s ⟨le_trans (by dsimp only [a]; linarith) hs.1, le_trans hs.2 hu.2⟩)
        have h3 : ∫ s in t₀..u, (‖f s‖ ^ 2 + ‖f' s‖ ^ 2) ≤ ∫ s in a..b, (‖f s‖ ^ 2 + ‖f' s‖ ^ 2) := by
          rw [intervalIntegral.integral_of_le htu, intervalIntegral.integral_of_le hab]
          exact setIntegral_mono_set (hint_sq.1) (Filter.Eventually.of_forall fun s => by positivity)
            (Filter.Eventually.of_forall fun s hs => ⟨lt_of_le_of_lt (by dsimp only [a]; linarith) hs.1, le_trans hs.2 hu.2⟩)
        linarith
    linarith
  have hint_f2 : IntervalIntegrable (fun u : ℝ => ‖f u‖ ^ 2) volume a b :=
    ((hf_cont.norm.pow 2).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hint_f'2 : IntervalIntegrable (fun u : ℝ => ‖f' u‖ ^ 2) volume a b :=
    ((hf'.norm.pow 2).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hint_sum := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hint_f2.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hint_f2 intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hint_f2 hint_f'2] at hint_sum
  have hba : b - a = 1 := by dsimp only [a, b]; ring
  rw [hba, one_mul, one_mul] at hint_sum
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
  linarith

/-- **MR16 Lemma 7 (Well-spaced mean value theorem):**
There is a universal constant `C_MV > 0` such that for any `1 ≤ N₁ ≤ N₂`, any coefficients
`a : ℕ → ℂ`, any `T ≥ 0`, and any `1`-separated finite set `𝒯 ⊆ [-T, T]`:
`∑_{t ∈ 𝒯} ‖∑_{n ∈ Icc N₁ N₂} a n * n^{-it}‖² ≤ C_MV * (T + 1 + N₂) * (2 + (log (N₂ / N₁))²) * ∑_{n ∈ Icc N₁ N₂} ‖a n‖²`. -/
theorem well_spaced_dirichlet_mean_value :
    ∃ C_MV : ℝ, 0 < C_MV ∧
      ∀ (N₁ N₂ : ℕ), 1 ≤ N₁ → N₁ ≤ N₂ →
        ∀ (a : ℕ → ℂ) (T : ℝ), 0 ≤ T →
          ∀ (𝒯 : Finset ℝ),
            (∀ t ∈ 𝒯, |t| ≤ T) →
            (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
            ∑ t ∈ 𝒯, ‖∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
              C_MV * (T + 1 + (N₂ : ℝ)) * (2 + (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) *
                ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hmv⟩ := Foundations.LibANTGL1.dirichlet_poly_t_mean_value
  refine ⟨2 * (1 + C * (2 * Real.pi)), by positivity,
    fun N₁ N₂ hN₁ hN₁₂ a T hT 𝒯 h𝒯_bd h𝒯_sep => ?_⟩
  have hN₂ : 1 ≤ N₂ := le_trans hN₁ hN₁₂
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁
  set b : ℕ → ℂ := fun n => if N₁ ≤ n ∧ n ≤ N₂ then a n else 0
  set b' : ℕ → ℂ := fun n => if N₁ ≤ n ∧ n ≤ N₂ then
      (-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I * a n else 0
  set F : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc N₁ N₂, a n * ((n : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I)
  set F' : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc N₁ N₂,
    (-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I * a n * ((n : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I)
  have hF_norm : ∀ t : ℝ, ‖F t‖ = ‖∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ := by
    intro t
    have hfac : F t = ((N₁ : ℂ) ^ ((t : ℂ) * I)) *
        ∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I) := by
      dsimp only [F]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 0 < n)
      have hdiv : ((n : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I) =
          (n : ℂ) ^ (-(t : ℂ) * I) * (N₁ : ℂ) ^ ((t : ℂ) * I) := by
        have hpos1 : (n : ℝ) / (N₁ : ℝ) ≠ 0 := (div_pos hn_pos hN₁_pos).ne'
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos1),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hN₁_pos.ne'),
          ← Complex.ofReal_log (div_pos hn_pos hN₁_pos).le,
          ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hN₁_pos.le,
          Real.log_div hn_pos.ne' hN₁_pos.ne', ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hdiv]; ring
    rw [hfac, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < N₁)]
    have hre : ((t : ℂ) * I).re = 0 := by simp
    rw [hre, Real.rpow_zero, one_mul]
  have hF_dp : ∀ t : ℝ, ‖F t‖ = ‖Foundations.LibANTGL1.dirichletPoly N₂ b t‖ := by
    intro t
    rw [hF_norm t]
    unfold Foundations.LibANTGL1.dirichletPoly
    apply congrArg norm
    have hsub : Finset.Icc N₁ N₂ ⊆ Finset.Icc 1 N₂ := fun n hn =>
      Finset.mem_Icc.mpr ⟨le_trans hN₁ (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have h := Finset.mem_Icc.mp hn
      have hmul_eq : -(I * (t : ℂ)) = -(t : ℂ) * I := by ring
      simp only [b, h, and_self, ↓reduceIte]
      rw [hmul_eq]
    · intro n _ hnot
      have : ¬ (N₁ ≤ n ∧ n ≤ N₂) := fun h => hnot (Finset.mem_Icc.mpr h)
      simp [b, this]
  have hF'_dp : ∀ t : ℝ, ‖F' t‖ = ‖Foundations.LibANTGL1.dirichletPoly N₂ b' t‖ := by
    intro t
    have hfac : F' t = ((N₁ : ℂ) ^ ((t : ℂ) * I)) *
        Foundations.LibANTGL1.dirichletPoly N₂ b' t := by
      dsimp only [F']; unfold Foundations.LibANTGL1.dirichletPoly
      have hsub : Finset.Icc N₁ N₂ ⊆ Finset.Icc 1 N₂ := fun n hn =>
        Finset.mem_Icc.mpr ⟨le_trans hN₁ (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩
      rw [← Finset.sum_subset hsub, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have h := Finset.mem_Icc.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hdiv : ((n : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I) =
            (n : ℂ) ^ (-(t : ℂ) * I) * (N₁ : ℂ) ^ ((t : ℂ) * I) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hn_pos hN₁_pos).ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hN₁_pos.ne'),
            ← Complex.ofReal_log (div_pos hn_pos hN₁_pos).le,
            ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hN₁_pos.le,
            Real.log_div hn_pos.ne' hN₁_pos.ne', ← Complex.exp_add]
          congr 1; push_cast; ring
        simp only [b', h, and_self, ↓reduceIte]
        rw [hdiv, show -(I * (t : ℂ)) = -(t : ℂ) * I by ring]; ring
      · intro n hn hnot
        have : ¬ (N₁ ≤ n ∧ n ≤ N₂) := fun h => hnot (Finset.mem_Icc.mpr h)
        simp [b', this]
    rw [hfac, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < N₁)]
    have hre : ((t : ℂ) * I).re = 0 := by simp
    rw [hre, Real.rpow_zero, one_mul]
  have hderivF : ∀ u : ℝ, HasDerivAt F (F' u) u := by
    intro u
    have hterm : ∀ n ∈ Finset.Icc N₁ N₂,
        HasDerivAt (fun t : ℝ => a n * ((n : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I))
          ((-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I * a n * ((n : ℂ) / (N₁ : ℂ)) ^ (-(u : ℂ) * I)) u := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 0 < n)
      have hr_pos : 0 < (n : ℝ) / (N₁ : ℝ) := div_pos hn_pos hN₁_pos
      have hrew : (fun t : ℝ => a n * ((n : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I)) =
          (fun t : ℝ => a n * Complex.exp (((-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I) * (t : ℂ))) := by
        funext t
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
          ← Complex.ofReal_log hr_pos.le]
        congr 2; ring
      rw [hrew]
      have h1 : HasDerivAt (fun t : ℝ => ((-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I) * (t : ℂ))
          ((-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul ((-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I)
      have h2 := (h1.cexp).const_mul (a n)
      have heq_val : a n * (Complex.exp ((-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I * (u : ℂ)) *
          ((-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I)) =
          (-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I * a n * ((n : ℂ) / (N₁ : ℂ)) ^ (-(u : ℂ) * I) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
          ← Complex.ofReal_log hr_pos.le]
        have harg : ((-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I) * (u : ℂ) =
            ((Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * (-(u : ℂ) * I) := by ring
        rw [harg]; ring
      exact h2.congr_deriv heq_val
    simpa [F, F'] using HasDerivAt.fun_sum hterm
  have hcontF' : Continuous F' := by
    dsimp only [F']
    have hterm : ∀ n ∈ Finset.Icc N₁ N₂,
        Continuous (fun t : ℝ =>
          (-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I * a n * ((n : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I)) := fun n hn => by
      have hne : ((n : ℂ) / (N₁ : ℂ)) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega))
        (Nat.cast_ne_zero.mpr (by omega))
      exact continuous_const.mul (Continuous.const_cpow (Complex.continuous_ofReal.neg.mul continuous_const) (Or.inl hne))
    have haux : ∀ s : Finset ℕ,
        (∀ n ∈ s, Continuous (fun t : ℝ =>
          (-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I * a n * ((n : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I))) →
        Continuous (fun t : ℝ => ∑ n ∈ s,
          (-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I * a n * ((n : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using continuous_const
      | @insert k s hk ih =>
        intro hmem
        have h1 := hmem k (Finset.mem_insert_self k s)
        have h2 := ih (fun n hn => hmem n (Finset.mem_insert_of_mem hn))
        have heq : (fun t : ℝ => ∑ n ∈ insert k s,
            (-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I * a n * ((n : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I)) =
          (fun t : ℝ =>
            (-(Real.log ((k : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I * a k * ((k : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I) +
            ∑ n ∈ s, (-(Real.log ((n : ℝ) / (N₁ : ℝ)) : ℝ) : ℂ) * I * a n * ((n : ℂ) / (N₁ : ℂ)) ^ (-(t : ℂ) * I)) :=
          funext fun t => Finset.sum_insert hk
        rw [heq]; exact h1.add h2
    exact haux (Finset.Icc N₁ N₂) hterm
  -- Apply Sobolev to each `t ∈ 𝒯` and sum disjoint intervals inside `[-(T + 1), T + 1]`
  have hsob_sum : ∑ t ∈ 𝒯, ‖F t‖ ^ 2 ≤
      2 * (∫ u in Set.Icc (-(T + 1)) (T + 1), ‖F u‖ ^ 2) +
      ∫ u in Set.Icc (-(T + 1)) (T + 1), ‖F' u‖ ^ 2 := by
    have hpt : ∀ t ∈ 𝒯, ‖F t‖ ^ 2 ≤
        2 * (∫ u in Set.Ioo (t - 1 / 2) (t + 1 / 2), ‖F u‖ ^ 2) +
        ∫ u in Set.Ioo (t - 1 / 2) (t + 1 / 2), ‖F' u‖ ^ 2 := fun t _ => by
      have hs := sobolev_sq_le_integral (t₀ := t) (fun u _ => hderivF u) hcontF'.continuousOn
      rwa [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Icc,
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Icc] at hs
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdisj : Set.PairwiseDisjoint (𝒯 : Set ℝ) (fun t => Set.Ioo (t - 1 / 2) (t + 1 / 2)) := by
      intro t₁ ht₁ t₂ ht₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro u hu1 hu2
      have hsep := h𝒯_sep t₁ ht₁ t₂ ht₂ hne
      rcases le_total t₁ t₂ with hle | hge
      · rw [abs_of_nonpos (by linarith)] at hsep; linarith [hu1.2, hu2.1]
      · rw [abs_of_nonneg (by linarith)] at hsep; linarith [hu2.2, hu1.1]
    have hsub_U : (⋃ t ∈ 𝒯, Set.Ioo (t - 1 / 2) (t + 1 / 2)) ⊆ Set.Icc (-(T + 1)) (T + 1) := by
      intro u hu
      simp only [Set.mem_iUnion] at hu
      obtain ⟨t, ht, hu1, hu2⟩ := hu
      have htb := abs_le.mp (h𝒯_bd t ht)
      exact ⟨by linarith, by linarith⟩
    have hcontF : Continuous F :=
      continuous_iff_continuousAt.mpr fun u => (hderivF u).continuousAt
    have hIntF : IntegrableOn (fun u : ℝ => ‖F u‖ ^ 2) (Set.Icc (-(T + 1)) (T + 1)) :=
      (hcontF.norm.pow 2).continuousOn.integrableOn_Icc
    have hIntF' : IntegrableOn (fun u : ℝ => ‖F' u‖ ^ 2) (Set.Icc (-(T + 1)) (T + 1)) :=
      (hcontF'.norm.pow 2).continuousOn.integrableOn_Icc
    have hsum1 : ∑ t ∈ 𝒯, ∫ u in Set.Ioo (t - 1 / 2) (t + 1 / 2), ‖F u‖ ^ 2 ≤
        ∫ u in Set.Icc (-(T + 1)) (T + 1), ‖F u‖ ^ 2 := by
      rw [← integral_biUnion_finset 𝒯 (fun t _ => measurableSet_Ioo) hdisj
        (fun t ht => hIntF.mono_set (fun u hu => hsub_U (Set.mem_biUnion ht hu)))]
      exact setIntegral_mono_set hIntF (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hu => hsub_U hu)
    have hsum2 : ∑ t ∈ 𝒯, ∫ u in Set.Ioo (t - 1 / 2) (t + 1 / 2), ‖F' u‖ ^ 2 ≤
        ∫ u in Set.Icc (-(T + 1)) (T + 1), ‖F' u‖ ^ 2 := by
      rw [← integral_biUnion_finset 𝒯 (fun t _ => measurableSet_Ioo) hdisj
        (fun t ht => hIntF'.mono_set (fun u hu => hsub_U (Set.mem_biUnion ht hu)))]
      exact setIntegral_mono_set hIntF' (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hu => hsub_U hu)
    linarith
  -- Apply `dirichlet_poly_t_mean_value` to `b` and `b'` on `[-(T + 1), T + 1]`
  obtain ⟨θ₁, hθ₁, hint1⟩ := hmv N₂ hN₂ b (-(T + 1)) (T + 1) (by linarith)
  obtain ⟨θ₂, hθ₂, hint2⟩ := hmv N₂ hN₂ b' (-(T + 1)) (T + 1) (by linarith)
  have hI1 : ∫ u in Set.Icc (-(T + 1)) (T + 1), ‖F u‖ ^ 2 ≤
      2 * (1 + C * (2 * Real.pi)) * (T + 1 + (N₂ : ℝ)) * ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by
    have heq : (∫ u in Set.Icc (-(T + 1)) (T + 1), ‖F u‖ ^ 2) =
        ∫ u in Set.Icc (-(T + 1)) (T + 1), ‖Foundations.LibANTGL1.dirichletPoly N₂ b u‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc fun u _ => by rw [hF_dp u]
    rw [heq, hint1]
    have hb_sum : ∑ n ∈ Finset.Icc 1 N₂, ‖b n‖ ^ 2 = ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by
      have hsub : Finset.Icc N₁ N₂ ⊆ Finset.Icc 1 N₂ := fun n hn =>
        Finset.mem_Icc.mpr ⟨le_trans hN₁ (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => by simp [b, Finset.mem_Icc.mp hn]
      · intro n _ hnot; have : ¬ (N₁ ≤ n ∧ n ≤ N₂) := fun h => hnot (Finset.mem_Icc.mpr h); simp [b, this]
    rw [hb_sum]
    have hcoef : (T + 1 - -(T + 1)) + θ₁ * (2 * Real.pi * (N₂ : ℝ)) ≤
        2 * (1 + C * (2 * Real.pi)) * (T + 1 + (N₂ : ℝ)) := by
      have hθle : θ₁ ≤ C := (abs_le.mp hθ₁).2
      have h2piN : 0 ≤ 2 * Real.pi * (N₂ : ℝ) := by positivity
      have h1 : θ₁ * (2 * Real.pi * (N₂ : ℝ)) ≤ C * (2 * Real.pi * (N₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right hθle h2piN
      have h2 : 2 * (1 + C * (2 * Real.pi)) * (T + 1 + (N₂ : ℝ)) =
          2 * (T + 1) + 2 * (N₂ : ℝ) + 2 * C * (2 * Real.pi) * (T + 1) +
            2 * (C * (2 * Real.pi * (N₂ : ℝ))) := by ring
      have h3 : 0 ≤ 2 * C * (2 * Real.pi) * (T + 1) := by positivity
      have h4 : 0 ≤ C * (2 * Real.pi * (N₂ : ℝ)) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) N₂]
    exact mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hI2 : ∫ u in Set.Icc (-(T + 1)) (T + 1), ‖F' u‖ ^ 2 ≤
      2 * (1 + C * (2 * Real.pi)) * (T + 1 + (N₂ : ℝ)) *
        (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2 * ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by
    have heq : (∫ u in Set.Icc (-(T + 1)) (T + 1), ‖F' u‖ ^ 2) =
        ∫ u in Set.Icc (-(T + 1)) (T + 1), ‖Foundations.LibANTGL1.dirichletPoly N₂ b' u‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc fun u _ => by rw [hF'_dp u]
    rw [heq, hint2]
    have hb'_sum : ∑ n ∈ Finset.Icc 1 N₂, ‖b' n‖ ^ 2 ≤
        (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2 * ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by
      have hsub : Finset.Icc N₁ N₂ ⊆ Finset.Icc 1 N₂ := fun n hn =>
        Finset.mem_Icc.mpr ⟨le_trans hN₁ (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩
      rw [← Finset.sum_subset hsub, Finset.mul_sum]
      · refine Finset.sum_le_sum fun n hn => ?_
        have h := Finset.mem_Icc.mp hn
        simp only [b', h, and_self, ↓reduceIte, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_I, mul_one, mul_pow, sq_abs]
        have hlog_nn : 0 ≤ Real.log ((n : ℝ) / (N₁ : ℝ)) :=
          Real.log_nonneg ((one_le_div hN₁_pos).mpr (by exact_mod_cast h.1))
        have hlog_le : Real.log ((n : ℝ) / (N₁ : ℝ)) ≤ Real.log ((N₂ : ℝ) / (N₁ : ℝ)) :=
          Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < n)) hN₁_pos)
            (div_le_div_of_nonneg_right (by exact_mod_cast h.2) hN₁_pos.le)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _)
      · intro n _ hnot; have : ¬ (N₁ ≤ n ∧ n ≤ N₂) := fun h => hnot (Finset.mem_Icc.mpr h); simp [b', this]
    have hcoef : (T + 1 - -(T + 1)) + θ₂ * (2 * Real.pi * (N₂ : ℝ)) ≤
        2 * (1 + C * (2 * Real.pi)) * (T + 1 + (N₂ : ℝ)) := by
      have hθle : θ₂ ≤ C := (abs_le.mp hθ₂).2
      have h2piN : 0 ≤ 2 * Real.pi * (N₂ : ℝ) := by positivity
      have h1 : θ₂ * (2 * Real.pi * (N₂ : ℝ)) ≤ C * (2 * Real.pi * (N₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right hθle h2piN
      have h2 : 2 * (1 + C * (2 * Real.pi)) * (T + 1 + (N₂ : ℝ)) =
          2 * (T + 1) + 2 * (N₂ : ℝ) + 2 * C * (2 * Real.pi) * (T + 1) +
            2 * (C * (2 * Real.pi * (N₂ : ℝ))) := by ring
      have h3 : 0 ≤ 2 * C * (2 * Real.pi) * (T + 1) := by positivity
      have h4 : 0 ≤ C * (2 * Real.pi * (N₂ : ℝ)) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) N₂]
    have hnn_int : 0 ≤ ((T + 1) - -(T + 1) + θ₂ * (2 * Real.pi * (N₂ : ℝ))) *
        ∑ n ∈ Finset.Icc 1 N₂, ‖b' n‖ ^ 2 := by
      rw [← hint2]; exact setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    by_cases hsum0 : ∑ n ∈ Finset.Icc 1 N₂, ‖b' n‖ ^ 2 = 0
    · rw [hsum0, mul_zero]; positivity
    · have hsum_pos : 0 < ∑ n ∈ Finset.Icc 1 N₂, ‖b' n‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hsum0)
      have hcoef_nn : 0 ≤ (T + 1 - -(T + 1)) + θ₂ * (2 * Real.pi * (N₂ : ℝ)) :=
        nonneg_of_mul_nonneg_left hnn_int hsum_pos
      calc ((T + 1 - -(T + 1)) + θ₂ * (2 * Real.pi * (N₂ : ℝ))) * ∑ n ∈ Finset.Icc 1 N₂, ‖b' n‖ ^ 2
          ≤ (2 * (1 + C * (2 * Real.pi)) * (T + 1 + (N₂ : ℝ))) *
              ((Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2 * ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2) :=
            mul_le_mul hcoef hb'_sum hsum_pos.le (by positivity)
        _ = 2 * (1 + C * (2 * Real.pi)) * (T + 1 + (N₂ : ℝ)) *
              (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2 * ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by ring
  have hsum_eq : ∑ t ∈ 𝒯, ‖∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 =
      ∑ t ∈ 𝒯, ‖F t‖ ^ 2 := Finset.sum_congr rfl fun t _ => by rw [hF_norm t]
  rw [hsum_eq]
  have hcomb : 2 * (2 * (1 + C * (2 * Real.pi)) * (T + 1 + (N₂ : ℝ)) * ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2) +
      2 * (1 + C * (2 * Real.pi)) * (T + 1 + (N₂ : ℝ)) * (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2 *
        ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 =
      2 * (1 + C * (2 * Real.pi)) * (T + 1 + (N₂ : ℝ)) * (2 + (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) *
        ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by ring
  linarith

/-- Fiber cardinality bound by unique prime factorization: the number of `k`-tuples of primes
with product `m` is at most `k!`. -/
lemma card_prime_tuple_prod_eq_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (k m : ℕ) :
    ((Fintype.piFinset (fun _ : Fin k => S)).filter (fun u => ∏ i : Fin k, u i = m)).card ≤ k.factorial := by
  set F := (Fintype.piFinset (fun _ : Fin k => S)).filter (fun u => ∏ i : Fin k, u i = m)
  by_cases hne : F.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hperm : ∀ u ∈ F, ∃ σ : Equiv.Perm (Fin k), u = u₀ ∘ σ := by
      intro u hu
      have hu_mem : ∀ i : Fin k, u i ∈ S := fun i => (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) i
      have hu0_mem : ∀ i : Fin k, u₀ i ∈ S := fun i => (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu₀).1) i
      have hprod_eq : ∏ i : Fin k, u i = ∏ i : Fin k, u₀ i :=
        (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hu₀).2.symm
      have hfin_val : ((List.finRange k : List (Fin k)) : Multiset (Fin k)) = (Finset.univ : Finset (Fin k)).val :=
        congrArg Finset.val (show (⟨↑(List.finRange k), by simpa using List.nodup_finRange k⟩ : Finset (Fin k)) = Finset.univ by
          ext i; simp)
      have hlist_eq : ((List.finRange k).map u).Perm ((List.finRange k).map u₀) := by
        have hp1 : ((List.finRange k).map u).prod = ∏ i : Fin k, u i := by
          rw [← Multiset.prod_coe, ← Multiset.map_coe, hfin_val]; rfl
        have hp2 : ((List.finRange k).map u₀).prod = ∏ i : Fin k, u₀ i := by
          rw [← Multiset.prod_coe, ← Multiset.map_coe, hfin_val]; rfl
        have h1' : ((List.finRange k).map u).Perm (∏ i : Fin k, u i).primeFactorsList :=
          Nat.primeFactorsList_unique hp1 (fun p hp => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp; exact hS _ (hu_mem i))
        have h2' : ((List.finRange k).map u₀).Perm (∏ i : Fin k, u₀ i).primeFactorsList :=
          Nat.primeFactorsList_unique hp2 (fun p hp => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp; exact hS _ (hu0_mem i))
        rw [hprod_eq] at h1'
        exact h1'.trans h2'.symm
      obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin k), ∀ i, u i = u₀ (σ i) := by
        have hcount_fib : ∀ (f : Fin k → ℕ) (x : ℕ),
            (Finset.univ.filter (fun i : Fin k => f i = x)).card =
              ((List.finRange k).map f).count x := fun f x => by
          rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
          change (Multiset.filter (fun i : Fin k => f i = x) Finset.univ.val).card = _
          rw [← hfin_val, Multiset.filter_coe, Multiset.coe_card]
          congr 1
        have hcard_fib : ∀ x : ℕ, (Finset.univ.filter (fun i : Fin k => u i = x)).card =
            (Finset.univ.filter (fun i : Fin k => u₀ i = x)).card := fun x => by
          rw [hcount_fib u x, hcount_fib u₀ x, hlist_eq.count_eq]
        have hfib_equiv : ∀ x : ℕ,
            {i : Fin k // u i = x} ≃ {i : Fin k // u₀ i = x} := fun x =>
          Fintype.equivOfCardEq (by
            simpa [Fintype.card_subtype] using hcard_fib x)
        let e1 : Fin k ≃ Σ x : ℕ, {i : Fin k // u i = x} :=
          { toFun := fun i => ⟨u i, ⟨i, rfl⟩⟩
            invFun := fun p => p.2.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨x, ⟨i, hi⟩⟩ => by subst hi; rfl }
        let e2 : Fin k ≃ Σ x : ℕ, {i : Fin k // u₀ i = x} :=
          { toFun := fun i => ⟨u₀ i, ⟨i, rfl⟩⟩
            invFun := fun p => p.2.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨x, ⟨i, hi⟩⟩ => by subst hi; rfl }
        let σ : Equiv.Perm (Fin k) := e1.trans ((Equiv.sigmaCongrRight hfib_equiv).trans e2.symm)
        refine ⟨σ, fun i => ?_⟩
        change u i = u₀ (hfib_equiv (u i) ⟨i, rfl⟩).1
        exact (hfib_equiv (u i) ⟨i, rfl⟩).2.symm
      exact ⟨σ, funext hσ⟩
    have hsub : F ⊆ Finset.univ.image (fun σ : Equiv.Perm (Fin k) => u₀ ∘ σ) := fun u hu => by
      obtain ⟨σ, rfl⟩ := hperm u hu
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩
    calc F.card ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin k) => u₀ ∘ σ)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
      _ = k.factorial := by simp [Fintype.card_perm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- **MR16 Lemma 8 (Large-values count for prime Dirichlet polynomials):**
There exists a universal constant `C_MV > 0` such that for any prime set `S ⊆ Icc N₁ N₂`
(`1 ≤ N₁ ≤ N₂`), any coefficients `a : ℕ → ℂ`, any `T ≥ 0`, any `1`-separated `𝒯 ⊆ [-T, T]`,
any `V > 0` with `∀ t ∈ 𝒯, V ≤ ‖∑_{p ∈ S} a p * p^{-it}‖`, and any `k ≥ 1`:
`(𝒯.card : ℝ) ≤ C_MV * V ^ (-(2 * k : ℤ)) * (T + 1 + (N₂ : ℝ) ^ k) * (2 + (k * log (N₂ / N₁)) ^ 2) * (k.factorial : ℝ) * (∑_{p ∈ S} ‖a p‖ ^ 2) ^ k`. -/
theorem prime_dirichlet_large_values :
    ∃ C_MV : ℝ, 0 < C_MV ∧
      ∀ (N₁ N₂ : ℕ), 1 ≤ N₁ → N₁ ≤ N₂ →
        ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → S ⊆ Finset.Icc N₁ N₂ →
          ∀ (a : ℕ → ℂ) (T V : ℝ), 0 ≤ T → 0 < V →
            ∀ (𝒯 : Finset ℝ),
              (∀ t ∈ 𝒯, |t| ≤ T) →
              (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
              (∀ t ∈ 𝒯, V ≤ ‖∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)‖) →
              ∀ (k : ℕ), 1 ≤ k →
                (𝒯.card : ℝ) * V ^ (2 * k) ≤
                  C_MV * (T + 1 + (N₂ : ℝ) ^ k) *
                    (2 + ((k : ℝ) * Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) *
                    (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k := by
  obtain ⟨C_MV, hC_MV, hmv7⟩ := well_spaced_dirichlet_mean_value
  refine ⟨C_MV, hC_MV, fun N₁ N₂ hN₁ hN₁₂ S hS_pr hS_sub a T V hT hV 𝒯 h𝒯_bd h𝒯_sep h𝒯_V k hk => ?_⟩
  set U := Fintype.piFinset (fun _ : Fin k => S)
  set c : ℕ → ℂ := fun m => ∑ u ∈ U.filter (fun u => ∏ i : Fin k, u i = m), ∏ i : Fin k, a (u i)
  have hmaps : ∀ u ∈ U, (∏ i : Fin k, u i) ∈ Finset.Icc (N₁ ^ k) (N₂ ^ k) := fun u hu => by
    have hmem : ∀ i : Fin k, u i ∈ Finset.Icc N₁ N₂ := fun i => hS_sub ((Fintype.mem_piFinset.mp hu) i)
    exact Finset.mem_Icc.mpr ⟨by calc N₁ ^ k = ∏ _i : Fin k, N₁ := by simp
        _ ≤ ∏ i : Fin k, u i := by gcongr with i _; exact (Finset.mem_Icc.mp (hmem i)).1,
      by calc ∏ i : Fin k, u i ≤ ∏ _i : Fin k, N₂ := by gcongr with i _; exact (Finset.mem_Icc.mp (hmem i)).2
        _ = N₂ ^ k := by simp⟩
  have hpow_eq : ∀ t : ℝ, (∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)) ^ k =
      ∑ m ∈ Finset.Icc (N₁ ^ k) (N₂ ^ k), c m * (m : ℂ) ^ (-(t : ℂ) * I) := by
    intro t
    have hprod_expand : (∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)) ^ k =
        ∑ u ∈ U, ∏ i : Fin k, a (u i) * (u i : ℂ) ^ (-(t : ℂ) * I) := by
      calc (∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)) ^ k
          = ∏ _i : Fin k, ∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ u ∈ U, ∏ i : Fin k, a (u i) * (u i : ℂ) ^ (-(t : ℂ) * I) := by
              simpa [U] using Finset.prod_univ_sum (t := fun _ : Fin k => S)
                (f := fun (_ : Fin k) (p : ℕ) => a p * (p : ℂ) ^ (-(t : ℂ) * I))
    rw [hprod_expand]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [c]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.prod_mul_distrib]
    have hprod_m : ∏ i : Fin k, u i = m := (Finset.mem_filter.mp hu).2
    have hcpow_prod : ∏ i : Fin k, (u i : ℂ) ^ (-(t : ℂ) * I) = (m : ℂ) ^ (-(t : ℂ) * I) := by
      rw [← hprod_m]
      have hpos : ∀ i : Fin k, (0 : ℝ) < (u i : ℝ) := fun i => by
        exact_mod_cast (hS_pr _ ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) i)).pos
      have hprod_pos : (0 : ℝ) < ((∏ i : Fin k, u i : ℕ) : ℝ) := by
        rw [Nat.cast_prod]; exact Finset.prod_pos fun i _ => hpos i
      have h1 : ∀ i : Fin k, (u i : ℂ) ^ (-(t : ℂ) * I) =
          Complex.exp ((Real.log (u i : ℝ) : ℂ) * (-(t : ℂ) * I)) := fun i => by
        rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos i).ne'),
          ← Complex.ofReal_log (hpos i).le]
      simp_rw [h1, ← Complex.exp_sum, ← Finset.sum_mul]
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hprod_pos.ne'),
        ← Complex.ofReal_log hprod_pos.le, Nat.cast_prod,
        Real.log_prod (fun i _ => (hpos i).ne'), Complex.ofReal_sum]
    rw [hcpow_prod]
  have hc_l2 : ∑ m ∈ Finset.Icc (N₁ ^ k) (N₂ ^ k), ‖c m‖ ^ 2 ≤
      (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k := by
    have hpt : ∀ m ∈ Finset.Icc (N₁ ^ k) (N₂ ^ k), ‖c m‖ ^ 2 ≤
        (k.factorial : ℝ) * ∑ u ∈ U.filter (fun u => ∏ i : Fin k, u i = m), ∏ i : Fin k, ‖a (u i)‖ ^ 2 := by
      intro m _
      have h1 : ‖c m‖ ≤ ∑ u ∈ U.filter (fun u => ∏ i : Fin k, u i = m), (1 : ℝ) * ‖∏ i : Fin k, a (u i)‖ := by
        dsimp only [c]; refine (norm_sum_le _ _).trans ?_; simp
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (U.filter (fun u => ∏ i : Fin k, u i = m))
        (fun _ => (1 : ℝ)) (fun u => ‖∏ i : Fin k, a (u i)‖)
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsq : ‖c m‖ ^ 2 ≤ ((U.filter (fun u => ∏ i : Fin k, u i = m)).card : ℝ) *
          ∑ u ∈ U.filter (fun u => ∏ i : Fin k, u i = m), ‖∏ i : Fin k, a (u i)‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
      have hcard_le : ((U.filter (fun u => ∏ i : Fin k, u i = m)).card : ℝ) ≤ (k.factorial : ℝ) := by
        exact_mod_cast card_prime_tuple_prod_eq_le S hS_pr k m
      have hprod_norm : ∀ u : Fin k → ℕ, ‖∏ i : Fin k, a (u i)‖ ^ 2 = ∏ i : Fin k, ‖a (u i)‖ ^ 2 := fun u => by
        rw [norm_prod, Finset.prod_pow]
      simp_rw [hprod_norm] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _))
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
    have hprod_sum : ∑ u ∈ U, ∏ i : Fin k, ‖a (u i)‖ ^ 2 = (∑ p ∈ S, ‖a p‖ ^ 2) ^ k := by
      symm
      calc (∑ p ∈ S, ‖a p‖ ^ 2) ^ k
          = ∏ _i : Fin k, ∑ p ∈ S, ‖a p‖ ^ 2 := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ u ∈ U, ∏ i : Fin k, ‖a (u i)‖ ^ 2 :=
              Finset.prod_univ_sum (t := fun _ : Fin k => S) (f := fun (_ : Fin k) (p : ℕ) => ‖a p‖ ^ 2)
    rw [hprod_sum]
  have hlower : (𝒯.card : ℝ) * V ^ (2 * k) ≤
      ∑ t ∈ 𝒯, ‖∑ m ∈ Finset.Icc (N₁ ^ k) (N₂ ^ k), c m * (m : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
    calc (𝒯.card : ℝ) * V ^ (2 * k)
        = ∑ _t ∈ 𝒯, V ^ (2 * k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ 𝒯, ‖∑ m ∈ Finset.Icc (N₁ ^ k) (N₂ ^ k), c m * (m : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [← hpow_eq t, norm_pow, ← pow_mul, mul_comm k 2]
          exact pow_le_pow_left₀ hV.le (h𝒯_V t ht) (2 * k)
  have hmv_k := hmv7 (N₁ ^ k) (N₂ ^ k) (one_le_pow₀ hN₁) (Nat.pow_le_pow_left hN₁₂ k) c T hT 𝒯 h𝒯_bd h𝒯_sep
  have hlog_pow : Real.log (((N₂ ^ k : ℕ) : ℝ) / ((N₁ ^ k : ℕ) : ℝ)) =
      (k : ℝ) * Real.log ((N₂ : ℝ) / (N₁ : ℝ)) := by
    push_cast; rw [← div_pow, Real.log_pow]
  rw [hlog_pow, Nat.cast_pow] at hmv_k
  calc (𝒯.card : ℝ) * V ^ (2 * k)
      ≤ C_MV * (T + 1 + (N₂ : ℝ) ^ k) * (2 + ((k : ℝ) * Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) *
          ∑ m ∈ Finset.Icc (N₁ ^ k) (N₂ ^ k), ‖c m‖ ^ 2 := hlower.trans hmv_k
    _ ≤ C_MV * (T + 1 + (N₂ : ℝ) ^ k) * (2 + ((k : ℝ) * Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) *
          ((k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_left hc_l2 (by positivity)
    _ = C_MV * (T + 1 + (N₂ : ℝ) ^ k) * (2 + ((k : ℝ) * Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) *
          (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k := by ring

/-- Non-vacuity witness for `T3D_MR_LargeValuesPart1`. -/
example : ((Fintype.piFinset (fun _ : Fin 2 => ({2, 3} : Finset ℕ))).filter
    (fun u => ∏ i : Fin 2, u i = 6)).card ≤ (2 : ℕ).factorial :=
  card_prime_tuple_prod_eq_le {2, 3} (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide) 2 6

end HardGapBarrier1.ShellLowerBound
