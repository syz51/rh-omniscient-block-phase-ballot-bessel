/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.ShellDiagonalAsymp
import BallotBessel.ChowlaShell.FejerDirichletL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Sided Plancherel Shell Kernel & Exact Overlap (`TwoSidedShellKernel`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) analytic kernel
for the 2-sided `TT25` Plancherel shell covariance (`Verified Spec #16224`):
1. `fejerWindowShifted`: `W(u) = fejerWindow (u - 1)` supported on `[1, 2]` with `∫_ℝ W = 1` and
   `W(t / T₀) = fejerWindow ((t - T₀) / T₀)`.
2. `shellPolyWeight`, `shellInnerProd`: weighted shell Dirichlet polynomial `D_sh(t; ω)` and exact
   logarithmic overlap `⟨ΔV_{ω₁}, ΔV_{ω₂}⟩`, specializing to `shellPoly` and `max 0 (log 2 - |ω₁ - ω₂|)`
   for `a = 1, b = 2, V = 1`, together with `shellInnerProd_lipschitz`.
3. `two_sided_plancherel_expand`: exact 2-sided Plancherel identity on `ℝ` against `W(t / T₀)`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-! ## Part 1: Shifted Fejér Window `W(u)` on `ℝ` & Weighted Shell Definitions -/

/-- Shifted Fejér triangle window `W(u) = fejerWindow (u - 1)`, supported on `[1, 2]` with `∫_ℝ W = 1`. -/
def fejerWindowShifted (u : ℝ) : ℝ :=
  fejerWindow (u - 1)

lemma fejerWindowShifted_nonneg (u : ℝ) : 0 ≤ fejerWindowShifted u :=
  fejerWindow_nonneg (u - 1)

lemma fejerWindowShifted_le_two (u : ℝ) : fejerWindowShifted u ≤ 2 :=
  fejerWindow_le_two (u - 1)

lemma fejerWindowShifted_eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Set.Icc (1 : ℝ) 2) :
    fejerWindowShifted u = 0 := by
  unfold fejerWindowShifted fejerWindow
  refine max_eq_left ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hu
  rcases hu with hlt | hgt
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

lemma fejerWindowShifted_div {T₀ t : ℝ} (hT : 0 < T₀) :
    fejerWindowShifted (t / T₀) = fejerWindow ((t - T₀) / T₀) := by
  unfold fejerWindowShifted; congr 1; field_simp [hT.ne']

/-- Exact `ℝ`-integral reduction to `[T₀, 2 T₀]` for `fejerWindowShifted (t / T₀) * F t`. -/
lemma integral_fejerWindowShifted_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T₀ : ℝ} (hT : 0 < T₀) {F : ℝ → E} (_hF : Continuous F) :
    ∫ t : ℝ, fejerWindowShifted (t / T₀) • F t =
      ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) • F t := by
  have hsupp : Function.support (fun t : ℝ => fejerWindowShifted (t / T₀) • F t) ⊆ Set.Icc T₀ (2 * T₀) := by
    intro t ht
    by_contra hnot
    have hnot12 : t / T₀ ∉ Set.Icc (1 : ℝ) 2 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot ⊢
      rcases hnot with h1 | h2
      · left; exact (div_lt_one hT).mpr h1
      · right; exact (lt_div_iff₀ hT).mpr (by linarith)
    have hz := fejerWindowShifted_eq_zero_of_not_mem hnot12
    exact ht (by simp [hz])
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc T₀ (2 * T₀))
    (fun t ht => by
      by_contra hne; exact ht (hsupp hne)),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  exact intervalIntegral.integral_congr fun t _ => by rw [fejerWindowShifted_div hT]

/-- Exact unit mass `∫ u : ℝ, fejerWindowShifted u = 1`. -/
lemma integral_fejerWindowShifted_real : ∫ u : ℝ, fejerWindowShifted u = 1 := by
  have h1 := integral_fejerWindowShifted_mul (T₀ := (1 : ℝ)) zero_lt_one (F := fun _ => (1 : ℝ)) continuous_const
  simp only [div_one, smul_eq_mul, mul_one] at h1
  rw [h1]
  have hsub := intervalIntegral.integral_comp_sub_right (f := fejerWindow) (a := (1 : ℝ)) (b := 2) (1 : ℝ)
  rw [show (1 : ℝ) - 1 = 0 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] at hsub
  rw [hsub, integral_fejerWindow]

/-- Weighted shell Möbius Dirichlet polynomial on `(a * X₁, b * X₁]` (`X₁ = e^ω T₀ / (2π)`). -/
def shellPolyWeight (a b : ℝ) (V : ℝ → ℝ) (ω T₀ t : ℝ) : ℂ :=
  let X₁ : ℝ := Real.exp ω * T₀ / (2 * Real.pi)
  ∑ n ∈ Finset.Ioc ⌊a * X₁⌋₊ ⌊b * X₁⌋₊,
    (ArithmeticFunction.moebius n : ℂ) * ((V ((n : ℝ) / X₁) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (n : ℂ) ^ (-(Complex.I * (t : ℂ)))

lemma continuous_shellPolyWeight (a b : ℝ) (V : ℝ → ℝ) (ω T₀ : ℝ) :
    Continuous (shellPolyWeight a b V ω T₀) := by
  unfold shellPolyWeight
  dsimp only
  have hterm : ∀ n ∈ Finset.Ioc ⌊a * (Real.exp ω * T₀ / (2 * Real.pi))⌋₊
      ⌊b * (Real.exp ω * T₀ / (2 * Real.pi))⌋₊,
      Continuous (fun t : ℝ =>
        (ArithmeticFunction.moebius n : ℂ) *
          ((V ((n : ℝ) / (Real.exp ω * T₀ / (2 * Real.pi))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := fun n hn => by
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hrew : (fun t : ℝ => (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
        fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * (-(Complex.I * (t : ℂ)))) := by
      funext t; exact Complex.cpow_def_of_ne_zero hne _
    exact continuous_const.mul (hrew ▸ Complex.continuous_exp.comp (by fun_prop))
  revert hterm
  generalize Finset.Ioc ⌊a * (Real.exp ω * T₀ / (2 * Real.pi))⌋₊
    ⌊b * (Real.exp ω * T₀ / (2 * Real.pi))⌋₊ = S
  induction S using Finset.induction_on with
  | empty => intro _; simp only [Finset.sum_empty]; exact continuous_const
  | insert n s hns ih =>
    intro h
    simp only [Finset.sum_insert hns]
    exact (h n (Finset.mem_insert_self _ _)).add (ih fun m hm => h m (Finset.mem_insert_of_mem hm))

/-- Exact specialization to `11C` sharp dyadic shell `shellPoly`: `a = 1, b = 2, V = 1`. -/
lemma shellPolyWeight_one_eq_shellPoly (ω T₀ t : ℝ) :
    shellPolyWeight 1 2 (fun _ => 1) ω T₀ t =
      shellPoly (Real.exp ω * T₀ / (2 * Real.pi)) (2 * (Real.exp ω * T₀ / (2 * Real.pi))) t := by
  unfold shellPolyWeight shellPoly
  simp only [one_mul]

/-- Exact logarithmic shell inner product `⟨ΔV_{ω₁}, ΔV_{ω₂}⟩`. -/
def shellInnerProd (a b : ℝ) (V : ℝ → ℝ) (ω₁ ω₂ : ℝ) : ℝ :=
  let lo : ℝ := Real.log a + max ω₁ ω₂
  let hi : ℝ := Real.log b + min ω₁ ω₂
  if lo ≤ hi then ∫ u in lo..hi, V (Real.exp (u - ω₁)) * V (Real.exp (u - ω₂)) else 0

lemma shellInnerProd_sharp_diag (ω : ℝ) :
    shellInnerProd 1 2 (fun _ => 1) ω ω = Real.log 2 := by
  unfold shellInnerProd
  simp only [Real.log_one, zero_add, max_self, min_self]
  have hle : ω ≤ Real.log 2 + ω := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  simp only [hle, ↓reduceIte, mul_one, intervalIntegral.integral_const, smul_eq_mul]; ring

lemma shellInnerProd_sharp_disjoint {ω₁ ω₂ : ℝ} (hsep : Real.log 2 ≤ |ω₁ - ω₂|) :
    shellInnerProd 1 2 (fun _ => 1) ω₁ ω₂ = 0 := by
  unfold shellInnerProd
  simp only [Real.log_one, zero_add]
  have hge : Real.log 2 + min ω₁ ω₂ ≤ max ω₁ ω₂ := by
    rcases le_total ω₁ ω₂ with h | h
    · rw [max_eq_right h, min_eq_left h]; rw [abs_of_nonpos (by linarith)] at hsep; linarith
    · rw [max_eq_left h, min_eq_right h]; rw [abs_of_nonneg (by linarith)] at hsep; linarith
  by_cases hle : max ω₁ ω₂ ≤ Real.log 2 + min ω₁ ω₂
  · simp only [hle, ↓reduceIte, mul_one, intervalIntegral.integral_const, smul_eq_mul]; linarith
  · simp only [hle, ↓reduceIte]

/-- Change of variables `x = e^u * T₀ / (2π)` connecting `∫_A^B V(x/X₁) V(x/X₂) / x` to `shellInnerProd`. -/
lemma integral_shell_diag_eq_innerProd {a b T₀ ω₁ ω₂ : ℝ} (ha : 0 < a) (hab : a < b) (hT : 0 < T₀)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Set.Icc a b)) :
    let X₁ := Real.exp ω₁ * T₀ / (2 * Real.pi)
    let X₂ := Real.exp ω₂ * T₀ / (2 * Real.pi)
    let A := max (a * X₁) (a * X₂)
    let B := min (b * X₁) (b * X₂)
    (if A ≤ B then ∫ x in A..B, V (x / X₁) * V (x / X₂) / x else 0) =
      shellInnerProd a b V ω₁ ω₂ := by
  intro X₁ X₂ A B
  have hX₁_pos : 0 < X₁ := by positivity
  have hX₂_pos : 0 < X₂ := by positivity
  have hc_pos : 0 < T₀ / (2 * Real.pi) := by positivity
  set lo : ℝ := Real.log a + max ω₁ ω₂
  set hi : ℝ := Real.log b + min ω₁ ω₂
  have hA_eq : A = Real.exp lo * (T₀ / (2 * Real.pi)) := by
    dsimp only [A, X₁, X₂, lo]
    rw [Real.exp_add, Real.exp_log ha]
    rcases le_total ω₁ ω₂ with h | h
    · rw [max_eq_right h, max_eq_right (by
        have he := Real.exp_le_exp.mpr h
        have : a * (Real.exp ω₁ * T₀ / (2 * Real.pi)) ≤ a * (Real.exp ω₂ * T₀ / (2 * Real.pi)) := by gcongr
        exact this)]; ring
    · rw [max_eq_left h, max_eq_left (by
        have he := Real.exp_le_exp.mpr h
        have : a * (Real.exp ω₂ * T₀ / (2 * Real.pi)) ≤ a * (Real.exp ω₁ * T₀ / (2 * Real.pi)) := by gcongr
        exact this)]; ring
  have hB_eq : B = Real.exp hi * (T₀ / (2 * Real.pi)) := by
    have hb_pos : 0 < b := lt_trans ha hab
    dsimp only [B, X₁, X₂, hi]
    rw [Real.exp_add, Real.exp_log hb_pos]
    rcases le_total ω₁ ω₂ with h | h
    · rw [min_eq_left h, min_eq_left (by
        have he := Real.exp_le_exp.mpr h
        have : b * (Real.exp ω₁ * T₀ / (2 * Real.pi)) ≤ b * (Real.exp ω₂ * T₀ / (2 * Real.pi)) := by gcongr
        exact this)]; ring
    · rw [min_eq_right h, min_eq_right (by
        have he := Real.exp_le_exp.mpr h
        have : b * (Real.exp ω₂ * T₀ / (2 * Real.pi)) ≤ b * (Real.exp ω₁ * T₀ / (2 * Real.pi)) := by gcongr
        exact this)]; ring
  have hiff : A ≤ B ↔ lo ≤ hi := by
    rw [hA_eq, hB_eq, mul_le_mul_iff_left₀ hc_pos, Real.exp_le_exp]
  unfold shellInnerProd
  change (if A ≤ B then ∫ x in A..B, V (x / X₁) * V (x / X₂) / x else 0) =
    (if lo ≤ hi then ∫ u in lo..hi, V (Real.exp (u - ω₁)) * V (Real.exp (u - ω₂)) else 0)
  by_cases hle : lo ≤ hi
  · simp only [hiff.mpr hle, hle, ↓reduceIte]
    rw [hA_eq, hB_eq]
    -- Substitution `x = Real.exp u * (T₀ / (2π))` (`dx = x du`)
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (a := lo) (b := hi) (f := fun u => Real.exp u * (T₀ / (2 * Real.pi)))
      (f' := fun u => Real.exp u * (T₀ / (2 * Real.pi)))
      (g := fun x => V (x / X₁) * V (x / X₂) / x)
      (fun u _ => (Real.hasDerivAt_exp u).mul_const _)
      (by fun_prop : Continuous (fun u => Real.exp u * (T₀ / (2 * Real.pi)))).continuousOn
      (by
        have hg_cont : ContinuousOn (fun x : ℝ => V (x / X₁) * V (x / X₂) / x) (Set.Icc A B) := by
          refine ((hV.comp (continuous_id.div_const X₁).continuousOn fun x hx => ?_).mul
            (hV.comp (continuous_id.div_const X₂).continuousOn fun x hx => ?_)).div continuousOn_id
            fun x hx => (lt_of_lt_of_le (by positivity : 0 < A) hx.1).ne'
          · refine ⟨(le_div_iff₀ hX₁_pos).mpr ((le_max_left _ _).trans hx.1),
              (div_le_iff₀ hX₁_pos).mpr (hx.2.trans (min_le_left _ _))⟩
          · refine ⟨(le_div_iff₀ hX₂_pos).mpr ((le_max_right _ _).trans hx.1),
              (div_le_iff₀ hX₂_pos).mpr (hx.2.trans (min_le_right _ _))⟩
        have himg : (fun u => Real.exp u * (T₀ / (2 * Real.pi))) '' Set.uIcc lo hi ⊆ Set.Icc A B := by
          rintro x ⟨u, hu, rfl⟩
          rw [Set.uIcc_of_le hle] at hu
          rw [hA_eq, hB_eq]
          exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu.1) hc_pos.le,
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu.2) hc_pos.le⟩
        exact hg_cont.mono himg)
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hdiv1 : Real.exp u * (T₀ / (2 * Real.pi)) / X₁ = Real.exp (u - ω₁) := by
      dsimp only [X₁]; rw [Real.exp_sub]; field_simp [hc_pos.ne', (Real.exp_pos ω₁).ne']
    have hdiv2 : Real.exp u * (T₀ / (2 * Real.pi)) / X₂ = Real.exp (u - ω₂) := by
      dsimp only [X₂]; rw [Real.exp_sub]; field_simp [hc_pos.ne', (Real.exp_pos ω₂).ne']
    dsimp only [Function.comp_apply]
    rw [hdiv1, hdiv2]
    field_simp [(mul_pos (Real.exp_pos u) hc_pos).ne']
  · simp only [mt hiff.mp hle, hle, ↓reduceIte]

/-- Lipschitz continuity of `shellInnerProd a b V` in `(ω₁, ω₂)` for `M_V`-bounded `L_V`-Lipschitz `V`. -/
lemma shellInnerProd_lipschitz {a b M_V L_V : ℝ} (ha : 0 < a) (hab : a < b) (hMV : 0 ≤ M_V) (hLV : 0 ≤ L_V)
    {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc a b))
    (hV_bd : ∀ x ∈ Set.Icc a b, |V x| ≤ M_V)
    (hV_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |V x - V y| ≤ L_V * |x - y|)
    {ω₁ ω₂ ω₁' ω₂' : ℝ} :
    |shellInnerProd a b V ω₁ ω₂ - shellInnerProd a b V ω₁' ω₂'| ≤
      (2 * M_V ^ 2 + 2 * M_V * L_V * b * Real.log (b / a)) * (|ω₁ - ω₁'| + |ω₂ - ω₂'|) := by
  -- Use `∫_ℝ ΔV_{ω₁} ΔV_{ω₂}` on `u ∈ [lo_min, hi_max]` where `ΔV_ω(u) = if u ∈ Icc (log a + ω) (log b + ω) then V (e^{u-ω}) else 0`
  let ΔV : ℝ → ℝ → ℝ := fun ω u =>
    if Real.log a + ω ≤ u ∧ u ≤ Real.log b + ω then V (Real.exp (u - ω)) else 0
  have hΔV_bd : ∀ ω u, |ΔV ω u| ≤ M_V := fun ω u => by
    dsimp only [ΔV]; split_ifs with h
    · refine hV_bd _ ⟨?_, ?_⟩
      · calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
          _ ≤ Real.exp (u - ω) := Real.exp_le_exp.mpr (by linarith)
      · calc Real.exp (u - ω) ≤ Real.exp (Real.log b) := Real.exp_le_exp.mpr (by linarith)
          _ = b := Real.exp_log (lt_trans ha hab)
    · simpa using hMV
  have hlogba_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  -- Helper: bound `|shellInnerProd a b V ω₁ ω₂ - shellInnerProd a b V ω₁' ω₂|` by `(2 M_V² + 2 M_V L_V b log(b/a)) |ω₁ - ω₁'|`
  have hone_var : ∀ w₁ w₁' w₂ : ℝ,
      |shellInnerProd a b V w₁ w₂ - shellInnerProd a b V w₁' w₂| ≤
        (2 * M_V ^ 2 + 2 * M_V * L_V * b * Real.log (b / a)) * |w₁ - w₁'| := fun w₁ w₁' w₂ => by
    -- Express both as integrals on the common interval `[L_min, R_max]` of `ΔV w₁ u * ΔV w₂ u`
    -- Directly compare `[lo₁, hi₁]` and `[lo₂, hi₂]` via overlap `[max lo₁ lo₂, min hi₁ hi₂]`!
    set lo₁ := Real.log a + max w₁ w₂
    set hi₁ := Real.log b + min w₁ w₂
    set lo₂ := Real.log a + max w₁' w₂
    set hi₂ := Real.log b + min w₁' w₂
    have hd_lo : |lo₁ - lo₂| ≤ |w₁ - w₁'| := by
      dsimp only [lo₁, lo₂]
      rw [show (Real.log a + max w₁ w₂) - (Real.log a + max w₁' w₂) = max w₁ w₂ - max w₁' w₂ by ring]
      exact abs_max_sub_max_le_abs w₁ w₁' w₂
    have hd_hi : |hi₁ - hi₂| ≤ |w₁ - w₁'| := by
      dsimp only [hi₁, hi₂]
      rw [show (Real.log b + min w₁ w₂) - (Real.log b + min w₁' w₂) = min w₁ w₂ - min w₁' w₂ by ring]
      rcases le_total w₁ w₂ with h1 | h1 <;> rcases le_total w₁' w₂ with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_left h1, min_eq_right h2, abs_le]
        exact ⟨by linarith [neg_abs_le (w₁ - w₁')], by linarith [abs_nonneg (w₁ - w₁')]⟩
      · rw [min_eq_right h1, min_eq_left h2, abs_le]
        exact ⟨by linarith [abs_nonneg (w₁ - w₁')], by linarith [le_abs_self (w₁ - w₁')]⟩
      · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
    have hhi_sub_lo : ∀ w : ℝ, (Real.log b + min w w₂) - (Real.log a + max w w₂) ≤ Real.log (b / a) := fun w => by
      rw [Real.log_div (lt_trans ha hab).ne' ha.ne']; linarith [min_le_max (a := w) (b := w₂)]
    have hcont_prod : ∀ w : ℝ, ContinuousOn (fun u => V (Real.exp (u - w)) * V (Real.exp (u - w₂)))
        (Set.Icc (Real.log a + max w w₂) (Real.log b + min w w₂)) := fun w => by
      refine (hV_cont.comp (by fun_prop : Continuous (fun u => Real.exp (u - w))).continuousOn fun u hu => ?_).mul
        (hV_cont.comp (by fun_prop : Continuous (fun u => Real.exp (u - w₂))).continuousOn fun u hu => ?_)
      · exact ⟨(Real.exp_log ha).symm.le.trans (Real.exp_le_exp.mpr (by linarith [le_max_left w w₂, hu.1])),
          (Real.exp_le_exp.mpr (by linarith [min_le_left w w₂, hu.2])).trans (Real.exp_log (lt_trans ha hab)).le⟩
      · exact ⟨(Real.exp_log ha).symm.le.trans (Real.exp_le_exp.mpr (by linarith [le_max_right w w₂, hu.1])),
          (Real.exp_le_exp.mpr (by linarith [min_le_right w w₂, hu.2])).trans (Real.exp_log (lt_trans ha hab)).le⟩
    have hprod_bd : ∀ w : ℝ, ∀ u ∈ Set.Icc (Real.log a + max w w₂) (Real.log b + min w w₂),
        |V (Real.exp (u - w)) * V (Real.exp (u - w₂))| ≤ M_V ^ 2 := fun w u hu => by
      rw [abs_mul, sq]
      have h1 := hV_bd (Real.exp (u - w)) ⟨(Real.exp_log ha).symm.le.trans (Real.exp_le_exp.mpr (by linarith [le_max_left w w₂, hu.1])),
        (Real.exp_le_exp.mpr (by linarith [min_le_left w w₂, hu.2])).trans (Real.exp_log (lt_trans ha hab)).le⟩
      have h2 := hV_bd (Real.exp (u - w₂)) ⟨(Real.exp_log ha).symm.le.trans (Real.exp_le_exp.mpr (by linarith [le_max_right w w₂, hu.1])),
        (Real.exp_le_exp.mpr (by linarith [min_le_right w w₂, hu.2])).trans (Real.exp_log (lt_trans ha hab)).le⟩
      exact mul_le_mul h1 h2 (abs_nonneg _) hMV
    have hint_len : ∀ w : ℝ, ∀ p q : ℝ, Real.log a + max w w₂ ≤ p → p ≤ q → q ≤ Real.log b + min w w₂ →
        |∫ u in p..q, V (Real.exp (u - w)) * V (Real.exp (u - w₂))| ≤ M_V ^ 2 * (q - p) := fun w p q hp hpq hq => by
      have hi := ((hcont_prod w).mono (t := Set.Icc p q) fun u hu => ⟨hp.trans hu.1, hu.2.trans hq⟩).intervalIntegrable_of_Icc (μ := volume) hpq
      calc |∫ u in p..q, V (Real.exp (u - w)) * V (Real.exp (u - w₂))|
            ≤ ∫ u in p..q, |V (Real.exp (u - w)) * V (Real.exp (u - w₂))| := by
              simpa only [Real.norm_eq_abs] using
                intervalIntegral.norm_integral_le_integral_norm
                  (f := fun u => V (Real.exp (u - w)) * V (Real.exp (u - w₂))) hpq
        _ ≤ ∫ _u in p..q, M_V ^ 2 := intervalIntegral.integral_mono_on hpq hi.abs intervalIntegrable_const
            fun u hu => hprod_bd w u ⟨hp.trans hu.1, hu.2.trans hq⟩
        _ = (q - p) * M_V ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = M_V ^ 2 * (q - p) := by ring
    unfold shellInnerProd
    change |(if lo₁ ≤ hi₁ then ∫ u in lo₁..hi₁, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂)) else 0) -
      (if lo₂ ≤ hi₂ then ∫ u in lo₂..hi₂, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)) else 0)| ≤ _
    by_cases h1 : lo₁ ≤ hi₁ <;> by_cases h2 : lo₂ ≤ hi₂
    · simp only [h1, h2, ↓reduceIte]
      by_cases hov : max lo₁ lo₂ ≤ min hi₁ hi₂
      · -- Both intervals overlap on `[lo_m, hi_m]`!
        set lo_m := max lo₁ lo₂
        set hi_m := min hi₁ hi₂
        have hlo1 : lo₁ ≤ lo_m := le_max_left _ _
        have hlo2 : lo₂ ≤ lo_m := le_max_right _ _
        have hhi1 : hi_m ≤ hi₁ := min_le_left _ _
        have hhi2 : hi_m ≤ hi₂ := min_le_right _ _
        have hi_1a := ((hcont_prod w₁).mono (t := Set.Icc lo₁ lo_m) fun u hu => ⟨hu.1, hu.2.trans (hov.trans hhi1)⟩).intervalIntegrable_of_Icc (μ := volume) hlo1
        have hi_1m := ((hcont_prod w₁).mono (t := Set.Icc lo_m hi_m) fun u hu => ⟨hlo1.trans hu.1, hu.2.trans hhi1⟩).intervalIntegrable_of_Icc (μ := volume) hov
        have hi_1b := ((hcont_prod w₁).mono (t := Set.Icc hi_m hi₁) fun u hu => ⟨(hlo1.trans hov).trans hu.1, hu.2⟩).intervalIntegrable_of_Icc (μ := volume) hhi1
        have hi_2a := ((hcont_prod w₁').mono (t := Set.Icc lo₂ lo_m) fun u hu => ⟨hu.1, hu.2.trans (hov.trans hhi2)⟩).intervalIntegrable_of_Icc (μ := volume) hlo2
        have hi_2m := ((hcont_prod w₁').mono (t := Set.Icc lo_m hi_m) fun u hu => ⟨hlo2.trans hu.1, hu.2.trans hhi2⟩).intervalIntegrable_of_Icc (μ := volume) hov
        have hi_2b := ((hcont_prod w₁').mono (t := Set.Icc hi_m hi₂) fun u hu => ⟨(hlo2.trans hov).trans hu.1, hu.2⟩).intervalIntegrable_of_Icc (μ := volume) hhi2
        have hs1 : ∫ u in lo₁..hi₁, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂)) =
            (∫ u in lo₁..lo_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) +
            (∫ u in lo_m..hi_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) +
            (∫ u in hi_m..hi₁, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) := by
          rw [intervalIntegral.integral_add_adjacent_intervals hi_1a hi_1m,
            intervalIntegral.integral_add_adjacent_intervals (hi_1a.trans hi_1m) hi_1b]
        have hs2 : ∫ u in lo₂..hi₂, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)) =
            (∫ u in lo₂..lo_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂))) +
            (∫ u in lo_m..hi_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂))) +
            (∫ u in hi_m..hi₂, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂))) := by
          rw [intervalIntegral.integral_add_adjacent_intervals hi_2a hi_2m,
            intervalIntegral.integral_add_adjacent_intervals (hi_2a.trans hi_2m) hi_2b]
        -- Overlap integrand difference `|V(e^{u-w₁}) - V(e^{u-w₁'})| * |V(e^{u-w₂})| ≤ L_V * b * |w₁ - w₁'| * M_V`
        have hmid_diff : |(∫ u in lo_m..hi_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) -
            (∫ u in lo_m..hi_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)))| ≤
            M_V * L_V * b * Real.log (b / a) * |w₁ - w₁'| := by
          rw [← intervalIntegral.integral_sub hi_1m hi_2m]
          calc |∫ u in lo_m..hi_m, (V (Real.exp (u - w₁)) * V (Real.exp (u - w₂)) -
                V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)))| ≤
              ∫ u in lo_m..hi_m, |V (Real.exp (u - w₁)) * V (Real.exp (u - w₂)) -
                V (Real.exp (u - w₁')) * V (Real.exp (u - w₂))| := by
                simpa only [Real.norm_eq_abs] using
                  intervalIntegral.norm_integral_le_integral_norm
                    (f := fun u => V (Real.exp (u - w₁)) * V (Real.exp (u - w₂)) -
                      V (Real.exp (u - w₁')) * V (Real.exp (u - w₂))) hov
            _ ≤ ∫ _u in lo_m..hi_m, (M_V * L_V * b * |w₁ - w₁'|) :=
                intervalIntegral.integral_mono_on hov (hi_1m.sub hi_2m).abs intervalIntegrable_const fun u hu => by
                  have hx1 : Real.exp (u - w₁) ∈ Set.Icc a b :=
                    ⟨(Real.exp_log ha).symm.le.trans (Real.exp_le_exp.mpr (by linarith [le_max_left w₁ w₂, hlo1, hu.1])),
                     (Real.exp_le_exp.mpr (by linarith [min_le_left w₁ w₂, hhi1, hu.2])).trans (Real.exp_log (lt_trans ha hab)).le⟩
                  have hx1' : Real.exp (u - w₁') ∈ Set.Icc a b :=
                    ⟨(Real.exp_log ha).symm.le.trans (Real.exp_le_exp.mpr (by linarith [le_max_left w₁' w₂, hlo2, hu.1])),
                     (Real.exp_le_exp.mpr (by linarith [min_le_left w₁' w₂, hhi2, hu.2])).trans (Real.exp_log (lt_trans ha hab)).le⟩
                  have hx2 : Real.exp (u - w₂) ∈ Set.Icc a b :=
                    ⟨(Real.exp_log ha).symm.le.trans (Real.exp_le_exp.mpr (by linarith [le_max_right w₁ w₂, hlo1, hu.1])),
                     (Real.exp_le_exp.mpr (by linarith [min_le_right w₁ w₂, hhi1, hu.2])).trans (Real.exp_log (lt_trans ha hab)).le⟩
                  -- Mean-value bound `|e^{u-w₁} - e^{u-w₁'}| ≤ max(e^{u-w₁}, e^{u-w₁'}) * |w₁ - w₁'| ≤ b * |w₁ - w₁'|`
                  have hexp_lip : |Real.exp (u - w₁) - Real.exp (u - w₁')| ≤ b * |w₁ - w₁'| := by
                    have h1m : ∀ x y : ℝ, x ≤ y → Real.exp y - Real.exp x ≤ Real.exp y * (y - x) := fun x y hxy => by
                      have h := Real.add_one_le_exp (x - y)
                      have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos y).le
                      rw [← Real.exp_add, show y + (x - y) = x by ring] at hm; linarith
                    rcases le_total w₁ w₁' with hw | hw
                    · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : u - w₁' ≤ u - w₁)]),
                        abs_of_nonpos (by linarith)]
                      have := h1m (u - w₁') (u - w₁) (by linarith)
                      nlinarith [hx1.2]
                    · rw [abs_of_nonpos (by linarith [Real.exp_le_exp.mpr (by linarith : u - w₁ ≤ u - w₁')]),
                        abs_of_nonneg (by linarith)]
                      have := h1m (u - w₁) (u - w₁') (by linarith)
                      nlinarith [hx1'.2]
                  rw [← sub_mul, abs_mul]
                  calc |V (Real.exp (u - w₁)) - V (Real.exp (u - w₁'))| * |V (Real.exp (u - w₂))|
                      ≤ (L_V * |Real.exp (u - w₁) - Real.exp (u - w₁')|) * M_V :=
                        mul_le_mul (hV_lip _ hx1 _ hx1') (hV_bd _ hx2) (abs_nonneg _) (by positivity)
                    _ ≤ (L_V * (b * |w₁ - w₁'|)) * M_V :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_lip hLV) hMV
                    _ = M_V * L_V * b * |w₁ - w₁'| := by ring
            _ = (hi_m - lo_m) * (M_V * L_V * b * |w₁ - w₁'|) := by rw [intervalIntegral.integral_const, smul_eq_mul]
            _ ≤ Real.log (b / a) * (M_V * L_V * b * |w₁ - w₁'|) := by
                have hlen : hi_m - lo_m ≤ Real.log (b / a) := by linarith [hhi_sub_lo w₁]
                have hb_pos : 0 < b := lt_trans ha hab
                exact mul_le_mul_of_nonneg_right hlen (by positivity)
            _ = M_V * L_V * b * Real.log (b / a) * |w₁ - w₁'| := by ring
        have hlo_sum : (lo_m - lo₁) + (lo_m - lo₂) = |lo₁ - lo₂| := by
          dsimp only [lo_m]; rcases le_total lo₁ lo₂ with h | h
          · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
          · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
        have hhi_sum : (hi₁ - hi_m) + (hi₂ - hi_m) = |hi₁ - hi₂| := by
          dsimp only [hi_m]; rcases le_total hi₁ hi₂ with h | h
          · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
          · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
        have hb1 := hint_len w₁ lo₁ lo_m le_rfl hlo1 (hov.trans hhi1)
        have hb2 := hint_len w₁ hi_m hi₁ (hlo1.trans hov) hhi1 le_rfl
        have hb3 := hint_len w₁' lo₂ lo_m le_rfl hlo2 (hov.trans hhi2)
        have hb4 := hint_len w₁' hi_m hi₂ (hlo2.trans hov) hhi2 le_rfl
        rw [hs1, hs2]
        have hrew : ((∫ u in lo₁..lo_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) +
              (∫ u in lo_m..hi_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) +
              (∫ u in hi_m..hi₁, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂)))) -
            ((∫ u in lo₂..lo_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂))) +
              (∫ u in lo_m..hi_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂))) +
              (∫ u in hi_m..hi₂, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)))) =
            ((∫ u in lo_m..hi_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) -
              (∫ u in lo_m..hi_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)))) +
            ((∫ u in lo₁..lo_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) -
              (∫ u in lo₂..lo_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)))) +
            ((∫ u in hi_m..hi₁, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) -
              (∫ u in hi_m..hi₂, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)))) := by ring
        rw [hrew]
        have ht1 := abs_add_le
          (((∫ u in lo_m..hi_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) -
              (∫ u in lo_m..hi_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)))) +
            ((∫ u in lo₁..lo_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) -
              (∫ u in lo₂..lo_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)))))
          ((∫ u in hi_m..hi₁, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) -
              (∫ u in hi_m..hi₂, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂))))
        have ht2 := abs_add_le
          ((∫ u in lo_m..hi_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) -
              (∫ u in lo_m..hi_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂))))
          ((∫ u in lo₁..lo_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂))) -
              (∫ u in lo₂..lo_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂))))
        have ht3 := abs_sub (∫ u in lo₁..lo_m, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂)))
            (∫ u in lo₂..lo_m, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)))
        have ht4 := abs_sub (∫ u in hi_m..hi₁, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂)))
            (∫ u in hi_m..hi₂, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)))
        nlinarith [sq_nonneg M_V, mul_nonneg (mul_nonneg hMV hLV) (mul_nonneg (lt_trans ha hab).le hlogba_pos.le),
          abs_nonneg (w₁ - w₁')]
      · -- Disjoint intervals: `(hi₁ - lo₁) + (hi₂ - lo₂) ≤ |lo₁ - lo₂| + |hi₁ - hi₂| ≤ 2 |w₁ - w₁'|`!
        push Not at hov
        have hlen : (hi₁ - lo₁) + (hi₂ - lo₂) ≤ 2 * |w₁ - w₁'| := by
          have hlo : lo₁ ≤ lo₂ ∨ lo₂ ≤ lo₁ := le_total _ _
          have hhi : hi₁ ≤ hi₂ ∨ hi₂ ≤ hi₁ := le_total _ _
          rcases hlo with hl | hl <;> rcases hhi with hh | hh
          · rw [max_eq_right hl, min_eq_left hh] at hov
            linarith [le_abs_self (lo₂ - lo₁), abs_sub_comm lo₁ lo₂, le_abs_self (hi₂ - hi₁), abs_sub_comm hi₁ hi₂]
          · rw [max_eq_right hl, min_eq_right hh] at hov; linarith
          · rw [max_eq_left hl, min_eq_left hh] at hov; linarith
          · rw [max_eq_left hl, min_eq_right hh] at hov
            linarith [le_abs_self (lo₁ - lo₂), le_abs_self (hi₁ - hi₂)]
        have hb1 := hint_len w₁ lo₁ hi₁ le_rfl h1 le_rfl
        have hb2 := hint_len w₁' lo₂ hi₂ le_rfl h2 le_rfl
        have ht := abs_sub (∫ u in lo₁..hi₁, V (Real.exp (u - w₁)) * V (Real.exp (u - w₂)))
            (∫ u in lo₂..hi₂, V (Real.exp (u - w₁')) * V (Real.exp (u - w₂)))
        nlinarith [sq_nonneg M_V, mul_nonneg (mul_nonneg hMV hLV) (mul_nonneg (lt_trans ha hab).le hlogba_pos.le),
          abs_nonneg (w₁ - w₁')]
    · simp only [h1, h2, ↓reduceIte, sub_zero]
      push Not at h2
      have hlen : hi₁ - lo₁ ≤ 2 * |w₁ - w₁'| := by
        linarith [le_abs_self (lo₂ - lo₁), abs_sub_comm lo₁ lo₂, le_abs_self (hi₁ - hi₂)]
      have hb1 := hint_len w₁ lo₁ hi₁ le_rfl h1 le_rfl
      nlinarith [sq_nonneg M_V, mul_nonneg (mul_nonneg hMV hLV) (mul_nonneg (lt_trans ha hab).le hlogba_pos.le),
        abs_nonneg (w₁ - w₁')]
    · simp only [h1, h2, ↓reduceIte, zero_sub, abs_neg]
      push Not at h1
      have hlen : hi₂ - lo₂ ≤ 2 * |w₁ - w₁'| := by
        linarith [le_abs_self (lo₁ - lo₂), le_abs_self (hi₂ - hi₁), abs_sub_comm hi₁ hi₂]
      have hb2 := hint_len w₁' lo₂ hi₂ le_rfl h2 le_rfl
      nlinarith [sq_nonneg M_V, mul_nonneg (mul_nonneg hMV hLV) (mul_nonneg (lt_trans ha hab).le hlogba_pos.le),
        abs_nonneg (w₁ - w₁')]
    · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
      have hb_pos : 0 < b := lt_trans ha hab
      exact mul_nonneg (by positivity) (abs_nonneg _)
  have hsymm : ∀ w₁ w₂ : ℝ, shellInnerProd a b V w₁ w₂ = shellInnerProd a b V w₂ w₁ := fun w₁ w₂ => by
    unfold shellInnerProd; dsimp only; rw [max_comm, min_comm]
    split_ifs
    · exact intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    · rfl
  have hstep1 := hone_var ω₁ ω₁' ω₂
  have hstep2 := hone_var ω₂ ω₂' ω₁'
  rw [hsymm ω₂ ω₁', hsymm ω₂' ω₁'] at hstep2
  have htri := abs_add_le (shellInnerProd a b V ω₁ ω₂ - shellInnerProd a b V ω₁' ω₂)
      (shellInnerProd a b V ω₁' ω₂ - shellInnerProd a b V ω₁' ω₂')
  rw [sub_add_sub_cancel] at htri
  linarith

/-! ## Part 2: Exact 2-Sided Plancherel Expansion & `L²` Perturbation -/

/-- Exact 2-sided Plancherel identity on `ℝ` against `W(t / T₀) = fejerWindowShifted (t / T₀)`. -/
theorem two_sided_plancherel_expand {a b T₀ ω₁ ω₂ : ℝ} (hT : 0 < T₀) (V : ℝ → ℝ) :
    let X₁ : ℝ := Real.exp ω₁ * T₀ / (2 * Real.pi)
    let X₂ : ℝ := Real.exp ω₂ * T₀ / (2 * Real.pi)
    let I₁ := Finset.Ioc ⌊a * X₁⌋₊ ⌊b * X₁⌋₊
    let I₂ := Finset.Ioc ⌊a * X₂⌋₊ ⌊b * X₂⌋₊
    ((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
        (fejerWindowShifted (t / T₀) : ℂ) *
          shellPolyWeight a b V ω₁ T₀ t * starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t) =
      ∑ n ∈ I₁, ∑ m ∈ I₂,
        (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
          V ((n : ℝ) / X₁) * V ((m : ℝ) / X₂) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) *
          pairKernel T₀ n m := by
  intro X₁ X₂ I₁ I₂
  have hcontF : Continuous (fun t : ℝ =>
      shellPolyWeight a b V ω₁ T₀ t * starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t)) :=
    (continuous_shellPolyWeight a b V ω₁ T₀).mul
      (Complex.continuous_conj.comp (continuous_shellPolyWeight a b V ω₂ T₀))
  have hsmul : (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) *
        shellPolyWeight a b V ω₁ T₀ t * starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t)) =
      fun t => fejerWindowShifted (t / T₀) •
        (shellPolyWeight a b V ω₁ T₀ t * starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t)) := by
    ext t; rw [Complex.real_smul, mul_assoc]
  rw [hsmul, integral_fejerWindowShifted_mul hT hcontF]
  have hpt : ∀ t : ℝ, fejerWindow ((t - T₀) / T₀) •
        (shellPolyWeight a b V ω₁ T₀ t * starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t)) =
      ∑ n ∈ I₁, ∑ m ∈ I₂,
        (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
          V ((n : ℝ) / X₁) * V ((m : ℝ) / X₂) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) *
        ((fejerWindow ((t - T₀) / T₀) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ))) := fun t => by
    rw [Complex.real_smul]
    unfold shellPolyWeight
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hcp_n : (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]; congr 1; ring
    have hcp_m : starRingEnd ℂ ((m : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show m ≠ 0 by omega)),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le, ← Complex.exp_conj]
      congr 1; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [map_mul, map_mul, map_intCast, Complex.conj_ofReal, hcp_n, hcp_m]
    have hexp : Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) := by
      rw [← Complex.exp_add, Real.log_div hm_pos.ne' hn_pos.ne']; congr 1; push_cast; ring
    calc _ = ((ArithmeticFunction.moebius n : ℂ) * (ArithmeticFunction.moebius m : ℂ) *
            ((V ((n : ℝ) / X₁) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((V ((m : ℝ) / X₂) * (m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            ((fejerWindow ((t - T₀) / T₀) : ℂ) *
              (Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) *
               Complex.exp (Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hexp]; push_cast; ring
  simp_rw [hpt]
  have hint_nm : ∀ n m : ℕ, IntervalIntegrable (fun t : ℝ =>
      (fejerWindow ((t - T₀) / T₀) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ))) volume T₀ (2 * T₀) := fun n m =>
    ((Complex.continuous_ofReal.comp (continuous_fejerWindow.comp (by fun_prop))).mul
      (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _
  rw [intervalIntegral_finset_sum_normed fun n _ =>
    intervalIntegrable_finset_sum_normed fun m _ => (hint_nm n m).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral_finset_sum_normed fun m _ => (hint_nm n m).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have hpair_int : ((1 / T₀ : ℝ) : ℂ) * ∫ t in T₀..(2 * T₀),
        (fejerWindow ((t - T₀) / T₀) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) =
      pairKernel T₀ n m := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun t : ℝ => (fejerWindow ((t - T₀) / T₀) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)))
      (a := (0 : ℝ)) (b := 1) hT.ne' T₀
    rw [show T₀ * 0 + T₀ = T₀ by ring, show T₀ * 1 + T₀ = 2 * T₀ by ring, Complex.real_smul,
      show ((T₀⁻¹ : ℝ) : ℂ) = ((1 / T₀ : ℝ) : ℂ) by simp [one_div]] at hcomp
    rw [← hcomp]; unfold pairKernel fejerHat; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [show (T₀ * y + T₀ - T₀) / T₀ = y by field_simp [hT.ne']; ring]
    have hexp' : Complex.exp (Complex.I * ((T₀ * y + T₀ : ℝ) : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) =
        Complex.exp (Complex.I * (T₀ : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) *
        Complex.exp (Complex.I * ((T₀ * Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp']; ring
  rw [← mul_assoc, mul_comm ((1 / T₀ : ℝ) : ℂ), mul_assoc, hpair_int]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `fejerWindowShifted` integrates to `1` on `ℝ` and `shellInnerProd` at `a=1, b=2, V=1` is `log 2`. -/
example : (∫ u : ℝ, fejerWindowShifted u) = 1 ∧ shellInnerProd 1 2 (fun _ => 1) 2 2 = Real.log 2 :=
  ⟨integral_fejerWindowShifted_real, shellInnerProd_sharp_diag 2⟩

end BallotBessel.ChowlaShell
