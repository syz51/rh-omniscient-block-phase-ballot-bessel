/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib
import FormalMath.RiemannJensen.Analysis.ZetaBounds

set_option autoImplicit false

/-!
# Track 3D — Hadamard Three-Circles, `zetaLogSeries`, and Compact Strip Bounds (`T3D_RHNonPretentiousPart1`)

Pure-Mathlib helper module (zero `sorry`, zero custom axioms) providing:
1. Self-contained `q = 1` Hadamard three-circles annulus bound (`hadamard_three_circles_annulus`),
2. Dirichlet-series logarithm `zetaLogSeries` of `ζ(s)` on `Re s > 1` with norm and vertical-line bounds,
3. Ball uniqueness from equal exponentials (`eq_on_ball_of_exp_eq`),
4. Two-sided compact-strip bounds on `1 < σ ≤ 2`, `|τ| ≤ 4` (`zeta_compact_strip_bounds`).
-/

namespace HardGapBarrier1.ShellLowerBound

open Complex Real Filter Topology

/-- Self-contained `q = 1` Hadamard three-circles inequality on an annulus:
applying the maximum modulus principle to `z ↦ f z / z ^ p` with
`p = ⌊log(M₃ / M₁) / log(r₃ / r₁)⌋₊` yields a sharp three-circles bound up to a factor `r₃ / r₁`. -/
lemma hadamard_three_circles_annulus {f : ℂ → ℂ} {r₁ r₂ r₃ R M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) (h3R : r₃ < R)
    (hM₁ : 0 < M₁) (hM13 : M₁ ≤ M₃)
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R))
    (hb₁ : ∀ z : ℂ, ‖z‖ = r₁ → ‖f z‖ ≤ M₁)
    (hb₃ : ∀ z : ℂ, ‖z‖ = r₃ → ‖f z‖ ≤ M₃) :
    ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ r₂ →
      ‖f z‖ ≤ (r₃ / r₁) * M₁ * (M₃ / M₁) ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  intro z hz₁ hz₂
  have h13 : r₁ < r₃ := lt_trans h12 h23
  have hr₂ : 0 < r₂ := lt_trans hr₁ h12
  have hr₃ : 0 < r₃ := lt_trans hr₂ h23
  have hrat31_gt1 : 1 < r₃ / r₁ := (one_lt_div hr₁).mpr h13
  have hrat21_gt1 : 1 < r₂ / r₁ := (one_lt_div hr₁).mpr h12
  have hlog31_pos : 0 < Real.log (r₃ / r₁) := Real.log_pos hrat31_gt1
  have hlog21_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos hrat21_gt1
  have hMrat_ge1 : 1 ≤ M₃ / M₁ := (one_le_div hM₁).mpr hM13
  have hlogM_nonneg : 0 ≤ Real.log (M₃ / M₁) := Real.log_nonneg hMrat_ge1
  set α : ℝ := Real.log (M₃ / M₁) / Real.log (r₃ / r₁)
  have hα_nn : 0 ≤ α := div_nonneg hlogM_nonneg hlog31_pos.le
  set p : ℕ := ⌊α⌋₊
  have hp_le : (p : ℝ) ≤ α := Nat.floor_le hα_nn
  have hα_lt : α < (p : ℝ) + 1 := Nat.lt_floor_add_one α
  have hM3_le : M₃ / r₃ ^ p ≤ (r₃ / r₁) * (M₁ / r₁ ^ p) := by
    have hlog_lt : Real.log (M₃ / M₁) < ((p : ℝ) + 1) * Real.log (r₃ / r₁) := by
      have h := (div_lt_iff₀ hlog31_pos).mp hα_lt
      linarith
    have hexp_le : M₃ / M₁ ≤ (r₃ / r₁) ^ (p + 1) := by
      have h1 : Real.exp (Real.log (M₃ / M₁)) ≤ Real.exp (((p : ℝ) + 1) * Real.log (r₃ / r₁)) :=
        Real.exp_le_exp.mpr hlog_lt.le
      rw [Real.exp_log (div_pos (lt_of_lt_of_le hM₁ hM13) hM₁),
        show ((p : ℝ) + 1) * Real.log (r₃ / r₁) = Real.log (r₃ / r₁) * ((p + 1 : ℕ) : ℝ) by push_cast; ring,
        ← Real.rpow_def_of_pos (by positivity), Real.rpow_natCast] at h1
      exact h1
    rw [div_pow, pow_succ, div_le_iff₀ hM₁] at hexp_le
    rw [div_le_iff₀ (pow_pos hr₃ p)]
    have hrew : (r₃ / r₁) * (M₁ / r₁ ^ p) * r₃ ^ p = r₃ ^ p * r₃ / (r₁ ^ p * r₁) * M₁ := by
      field_simp [hr₁.ne', hr₃.ne']
    rw [hrew]; exact hexp_le
  set C : ℝ := (r₃ / r₁) * (M₁ / r₁ ^ p)
  have hstep : ‖f z‖ ≤ C * r₂ ^ p := by
    by_cases hzeq : ‖z‖ = r₁
    · have hle1 : ‖f z‖ ≤ M₁ := hb₁ z hzeq
      have hpow_le : r₁ ^ p ≤ r₂ ^ p := pow_le_pow_left₀ hr₁.le h12.le p
      have h1 : M₁ ≤ (r₃ / r₁) * M₁ := le_mul_of_one_le_left hM₁.le hrat31_gt1.le
      have h2 : (r₃ / r₁) * M₁ ≤ C * r₂ ^ p := by
        dsimp only [C]
        rw [show (r₃ / r₁) * (M₁ / r₁ ^ p) * r₂ ^ p = ((r₃ / r₁) * M₁) * (r₂ ^ p / r₁ ^ p) by ring]
        exact le_mul_of_one_le_right (by positivity) ((one_le_div (pow_pos hr₁ p)).mpr hpow_le)
      exact hle1.trans (h1.trans h2)
    · have hz_gt : r₁ < ‖z‖ := lt_of_le_of_ne hz₁ (Ne.symm hzeq)
      set U : Set ℂ := Metric.ball (0 : ℂ) r₃ \ Metric.closedBall (0 : ℂ) r₁
      set g : ℂ → ℂ := fun w => f w / w ^ p
      have hU_open : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
      have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.sdiff_subset
      have hcl_sub : closure U ⊆ Metric.closedBall (0 : ℂ) r₃ \ Metric.ball (0 : ℂ) r₁ :=
        closure_minimal (fun w hw => ⟨Metric.ball_subset_closedBall hw.1, fun hb => hw.2 (Metric.ball_subset_closedBall hb)⟩)
          (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball)
      have hcl_ballR : closure U ⊆ Metric.ball (0 : ℂ) R := fun w hw =>
        Metric.closedBall_subset_ball h3R (hcl_sub hw).1
      have hcl_ne0 : ∀ w ∈ closure U, w ≠ 0 := fun w hw h0 => by
        have hnot : w ∉ Metric.ball (0 : ℂ) r₁ := (hcl_sub hw).2
        subst h0; exact hnot (Metric.mem_ball_self hr₁)
      have hg_diff : DiffContOnCl ℂ g U := by
        have hf_on : DifferentiableOn ℂ f (closure U) :=
          (hf.differentiableOn).mono hcl_ballR
        have hp_on : DifferentiableOn ℂ (fun w : ℂ => w ^ p) (closure U) :=
          (differentiable_pow p).differentiableOn
        have hg_cl : DifferentiableOn ℂ g (closure U) :=
          hf_on.div hp_on (fun w hw => pow_ne_zero p (hcl_ne0 w hw))
        exact ⟨hg_cl.mono subset_closure, hg_cl.continuousOn⟩
      have hfront : ∀ w ∈ frontier U, ‖g w‖ ≤ C := by
        intro w hw
        have hw_cl : w ∈ closure U := hw.1
        have hw_notU : w ∉ U := by
          have hw2 := hw.2
          rwa [hU_open.interior_eq] at hw2
        have hw_le3 : ‖w‖ ≤ r₃ := by simpa [Metric.mem_closedBall] using (hcl_sub hw_cl).1
        have hw_ge1 : r₁ ≤ ‖w‖ := by
          have := (hcl_sub hw_cl).2; simpa [Metric.mem_ball, not_lt] using this
        have hcases : ‖w‖ = r₁ ∨ ‖w‖ = r₃ := by
          by_cases hlt3 : ‖w‖ < r₃
          · left; apply le_antisymm _ hw_ge1
            by_contra hgt1; push Not at hgt1
            exact hw_notU ⟨by simpa [Metric.mem_ball] using hlt3, by simpa [Metric.mem_closedBall, not_le] using hgt1⟩
          · right; exact le_antisymm hw_le3 (not_lt.mp hlt3)
        rcases hcases with heq1 | heq3
        · dsimp only [g]; rw [norm_div, norm_pow, heq1]
          exact (div_le_div_of_nonneg_right (hb₁ w heq1) (pow_nonneg hr₁.le p)).trans
            (le_mul_of_one_le_left (by positivity) hrat31_gt1.le)
        · dsimp only [g]; rw [norm_div, norm_pow, heq3]
          exact (div_le_div_of_nonneg_right (hb₃ w heq3) (pow_nonneg hr₃.le p)).trans hM3_le
      have hzU : z ∈ closure U := subset_closure ⟨by simpa [Metric.mem_ball] using lt_of_le_of_lt hz₂ h23,
        by simpa [Metric.mem_closedBall, not_le] using hz_gt⟩
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_diff hfront hzU
      dsimp only [g] at hmax
      rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (lt_of_lt_of_le hr₁ hz₁) p)] at hmax
      exact hmax.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz₂ p) (by positivity))
  have hpow_rpow : (r₂ / r₁) ^ p ≤ (M₃ / M₁) ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    calc Real.log (r₂ / r₁) * (p : ℝ)
        ≤ Real.log (r₂ / r₁) * α := mul_le_mul_of_nonneg_left hp_le hlog21_pos.le
      _ = Real.log (M₃ / M₁) * (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by dsimp only [α]; ring
  calc ‖f z‖ ≤ C * r₂ ^ p := hstep
    _ = (r₃ / r₁) * M₁ * (r₂ / r₁) ^ p := by dsimp only [C]; rw [div_pow]; ring
    _ ≤ (r₃ / r₁) * M₁ * (M₃ / M₁) ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) :=
        mul_le_mul_of_nonneg_left hpow_rpow (by positivity)

/-- The Dirichlet-series logarithm of `ζ(s)` on `Re s > 1`:
`zetaLogSeries s = ∑' n, (Λ(n) / log n) / n^s`. -/
noncomputable def zetaLogSeries (s : ℂ) : ℂ :=
  LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) s

/-- `exp (zetaLogSeries s) = riemannZeta s` for `Re s > 1`. -/
lemma exp_zetaLogSeries {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (zetaLogSeries s) = riemannZeta s := by
  have h := riemannZeta_eq_exp_LSeries hs
  unfold zetaLogSeries
  convert h using 3 with n
  simp [Complex.ofReal_div]

/-- Termwise bound `0 ≤ Λ(n) / log n ≤ 1` for all `n : ℕ`. -/
lemma vonMangoldt_div_log_mem_Icc (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ∧
    ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 := by
  rcases le_or_gt n 1 with hn | hn
  · interval_cases n <;> simp
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    exact ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog.le,
      (div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log⟩

/-- `zetaLogSeries` is absolutely summable for every `Re s > 1`. -/
lemma LSeriesSummable_zetaLogSeries {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
    rw [Complex.norm_real, Real.norm_of_nonneg (vonMangoldt_div_log_mem_Icc n).1]
    exact (vonMangoldt_div_log_mem_Icc n).2) hs

/-- `zetaLogSeries` is differentiable on `{s | 1 < s.re}`. -/
lemma differentiableOn_zetaLogSeries :
    DifferentiableOn ℂ zetaLogSeries {s : ℂ | 1 < s.re} := by
  intro s hs
  have habs : LSeries.abscissaOfAbsConv
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    exact LSeriesSummable_zetaLogSeries (by simpa using hx)
  have hlt : LSeries.abscissaOfAbsConv
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) < s.re :=
    lt_of_le_of_lt habs (by exact_mod_cast hs)
  exact (LSeries_hasDerivAt hlt).differentiableAt.differentiableWithinAt

/-- Upper bound `‖zetaLogSeries s‖ ≤ Real.log s.re - Real.log (s.re - 1)` for `Re s > 1`. -/
lemma norm_zetaLogSeries_le {s : ℂ} (hs : 1 < s.re) :
    ‖zetaLogSeries s‖ ≤ Real.log s.re - Real.log (s.re - 1) := by
  have hsum := LSeriesSummable_zetaLogSeries hs
  have hterm : ∀ n : ℕ,
      ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k / Real.log (k : ℝ) : ℝ) : ℂ)) s n‖ =
      ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ s.re * Real.log (n : ℝ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (vonMangoldt_div_log_mem_Icc n).1,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      ring
  have hle_tsum : ‖zetaLogSeries s‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ s.re * Real.log (n : ℝ)) := by
    unfold zetaLogSeries LSeries
    calc ‖∑' n, LSeries.term _ s n‖
        ≤ ∑' n, ‖LSeries.term _ s n‖ := norm_tsum_le_tsum_norm hsum.norm
      _ = ∑' n, ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ s.re * Real.log (n : ℝ)) := by
          simp_rw [hterm]
  rw [← log_riemannZeta_eq hs] at hle_tsum
  exact hle_tsum.trans (RiemannJensen.log_re_riemannZeta_le_log_sub_log_sub_one hs)

/-- On the vertical line `Re s = 3/2`, `‖zetaLogSeries s‖ ≤ log 3` and `1/3 ≤ ‖ζ(s)‖ ≤ 3`. -/
lemma zeta_bounds_three_halves (τ : ℝ) :
    ‖zetaLogSeries ((3 / 2 : ℝ) + (τ : ℂ) * I)‖ ≤ Real.log 3 ∧
    (1 / 3 : ℝ) ≤ ‖riemannZeta ((3 / 2 : ℝ) + (τ : ℂ) * I)‖ ∧
    ‖riemannZeta ((3 / 2 : ℝ) + (τ : ℂ) * I)‖ ≤ 3 := by
  set s : ℂ := (3 / 2 : ℝ) + (τ : ℂ) * I
  have hre : s.re = 3 / 2 := by simp [s]
  have hs : 1 < s.re := by linarith
  have hlog : ‖zetaLogSeries s‖ ≤ Real.log 3 := by
    have h := norm_zetaLogSeries_le hs
    rw [hre] at h
    have heq : Real.log (3 / 2 : ℝ) - Real.log (3 / 2 - 1 : ℝ) = Real.log 3 := by
      rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hnorm : ‖riemannZeta s‖ = Real.exp (zetaLogSeries s).re := by
    rw [← exp_zetaLogSeries hs, Complex.norm_exp]
  have habs : |(zetaLogSeries s).re| ≤ Real.log 3 :=
    (Complex.abs_re_le_norm _).trans hlog
  refine ⟨hlog, ?_, ?_⟩
  · rw [hnorm]
    calc (1 / 3 : ℝ) = Real.exp (-Real.log 3) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
      _ ≤ Real.exp (zetaLogSeries s).re := Real.exp_le_exp.mpr (abs_le.mp habs).1
  · rw [hnorm]
    calc Real.exp (zetaLogSeries s).re ≤ Real.exp (Real.log 3) := Real.exp_le_exp.mpr (abs_le.mp habs).2
      _ = 3 := Real.exp_log (by norm_num)

/-- Two differentiable functions on a ball with equal exponentials and equal value at `0` are equal. -/
lemma eq_on_ball_of_exp_eq {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r))
    (hexp : ∀ w ∈ Metric.ball (0 : ℂ) r, Complex.exp (f w) = Complex.exp (g w))
    (h0 : f 0 = g 0) :
    ∀ w ∈ Metric.ball (0 : ℂ) r, f w = g w := by
  set h : ℂ → ℂ := fun w => f w - g w
  have hh : DifferentiableOn ℂ h (Metric.ball 0 r) := hf.sub hg
  have he1 : ∀ w ∈ Metric.ball (0 : ℂ) r, Complex.exp (h w) = 1 := fun w hw => by
    dsimp only [h]; rw [Complex.exp_sub, hexp w hw, div_self (Complex.exp_ne_zero _)]
  have hderiv0 : ∀ w ∈ Metric.ball (0 : ℂ) r, fderivWithin ℂ h (Metric.ball 0 r) w = 0 := by
    intro w hw
    have hnhd : Metric.ball (0 : ℂ) r ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
    have hhd : HasDerivAt h (deriv h w) w := (hh.differentiableAt hnhd).hasDerivAt
    have hcomp : HasDerivAt (fun z => Complex.exp (h z)) (Complex.exp (h w) * deriv h w) w :=
      (Complex.hasDerivAt_exp (h w)).comp w hhd
    have hconst : (fun z => Complex.exp (h z)) =ᶠ[𝓝 w] fun _ => (1 : ℂ) :=
      Filter.eventually_of_mem hnhd he1
    have h0' : Complex.exp (h w) * deriv h w = 0 := by
      have h1 := (hcomp.congr_of_eventuallyEq hconst.symm).deriv
      simpa using h1.symm
    have hdw : deriv h w = 0 := (mul_eq_zero.mp h0').resolve_left (Complex.exp_ne_zero _)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hhd.hasFDerivAt.fderiv, hdw]
    exact ContinuousLinearMap.toSpanSingleton_zero ℂ
  intro w hw
  have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_ball (0 : ℂ) r) hh hderiv0 hw
    (Metric.mem_ball_self hr)
  have h0' : h 0 = 0 := by dsimp only [h]; exact sub_eq_zero.mpr h0
  exact sub_eq_zero.mp (hc.trans h0')

/-- Compact-strip two-sided bounds for `ζ(σ + iτ)` on `1 < σ ≤ 2`, `|τ| ≤ 4`. -/
theorem zeta_compact_strip_bounds :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → |τ| ≤ 4 →
        c_lo ≤ ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ∧
        ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
          c_hi / ‖((σ - 1 : ℝ) : ℂ) + (τ : ℂ) * I‖ := by
  set K : Set ℂ := {s : ℂ | 1 ≤ s.re ∧ s.re ≤ 2 ∧ -4 ≤ s.im ∧ s.im ≤ 4}
  have hK_eq : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-4 : ℝ) 4) := by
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
      have hres : Tendsto F (𝓝[≠] (1 : ℂ)) (𝓝 (F 1)) := by
        simp only [F, Function.update_self]
        refine riemannZeta_residue_one.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => ?_)
        simp [Function.update_of_ne hz]
      exact (continuousAt_iff_punctured_nhds.mpr hres).continuousWithinAt
    · have hd : ContinuousAt (fun z => (z - 1) * riemannZeta z) s :=
        ((continuousAt_id.sub continuousAt_const).mul (differentiableAt_riemannZeta hs1).continuousAt)
      have heq : F =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hs1) fun z hz => Function.update_of_ne hz _ _
      exact (hd.congr heq.symm).continuousWithinAt
  have hF_nz : ∀ s ∈ K, F s ≠ 0 := by
    intro s hs
    by_cases hs1 : s = 1
    · subst hs1; simp [F]
    · simp only [F, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs.1)
  obtain ⟨s_min, hs_minK, hmin⟩ := hK_comp.exists_isMinOn hK_ne (continuous_norm.comp_continuousOn hF_cont)
  obtain ⟨s_max, hs_maxK, hmax⟩ := hK_comp.exists_isMaxOn hK_ne (continuous_norm.comp_continuousOn hF_cont)
  have hc_min_pos : 0 < ‖F s_min‖ := norm_pos_iff.mpr (hF_nz s_min hs_minK)
  have hc_max_pos : 0 < ‖F s_max‖ := norm_pos_iff.mpr (hF_nz s_max hs_maxK)
  refine ⟨‖F s_min‖ / 5, ‖F s_max‖, by positivity, hc_max_pos, fun σ τ hσ1 hσ2 hτ => ?_⟩
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hsK : s ∈ K := by
    refine ⟨by simp [s]; linarith, by simp [s]; linarith, ?_, ?_⟩ <;>
    · simp [s]; linarith [(abs_le.mp hτ).1, (abs_le.mp hτ).2]
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hFs : F s = (s - 1) * riemannZeta s := Function.update_of_ne hs1 _ _
  have hs_sub : s - 1 = ((σ - 1 : ℝ) : ℂ) + (τ : ℂ) * I := by dsimp only [s]; push_cast; ring
  have hsub_pos : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
  have hsub_le5 : ‖s - 1‖ ≤ 5 := by
    calc ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im (s - 1)
      _ = |σ - 1| + |τ| := by simp [hs_sub]
      _ ≤ 1 + 4 := by rw [abs_of_pos (by linarith)]; linarith
      _ = 5 := by norm_num
  have hlo : ‖F s_min‖ ≤ ‖s - 1‖ * ‖riemannZeta s‖ := by
    have h0 : ‖F s_min‖ ≤ ‖F s‖ := hmin hsK
    rwa [hFs, norm_mul] at h0
  have hhi : ‖s - 1‖ * ‖riemannZeta s‖ ≤ ‖F s_max‖ := by
    have h0 : ‖F s‖ ≤ ‖F s_max‖ := hmax hsK
    rwa [hFs, norm_mul] at h0
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    calc ‖F s_min‖ ≤ ‖s - 1‖ * ‖riemannZeta s‖ := hlo
      _ ≤ 5 * ‖riemannZeta s‖ := mul_le_mul_of_nonneg_right hsub_le5 (norm_nonneg _)
      _ = ‖riemannZeta s‖ * 5 := mul_comm _ _
  · rw [← hs_sub, le_div_iff₀ hsub_pos, mul_comm]; exact hhi

/-- Non-vacuity witness for `T3D_RHNonPretentiousPart1`. -/
example : ‖zetaLogSeries ((3 / 2 : ℝ) + (4 : ℂ) * I)‖ ≤ Real.log 3 :=
  (zeta_bounds_three_halves 4).1

end HardGapBarrier1.ShellLowerBound
