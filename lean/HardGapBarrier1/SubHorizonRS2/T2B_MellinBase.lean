/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import FormalMath.Zeta23.ExplicitFormula.Part1
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries

/-!
# Track 2B (`standalone-formalization`) — Montgomery Weights & Mellin/Laplace Inversions (`T2B_MellinBase`)

Pure-Mathlib core definitions and Fourier/Mellin inversion identities via `Zeta23.EF.paper_inversion`:
1. Literal `montgomeryWeight x n = min (n / x) (x / n)`, `D(x)`, `Q(x)` with proved `Summable`.
2. `mellin_montgomeryWeight`: `(1/2π) ∫ (4 / (4 - (c+it)²)) y^{c+it} dt = min(y, y⁻¹)²` (`|c| < 2`).
3. `inv_laplace_sq_pos`: `(1/2π) ∫ x^{a+it}/(a+it)² dt = log x` (`a > 0`, `x ≥ 1`).
4. `inv_laplace_two_poles_right`:
   `(1/2π) ∫ 2 x^{c+it}/((c+it-1)(c+it+1)) dt = x - x⁻¹` (`c > 1`, `x ≥ 1`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction FourierTransform Topology
open Complex MeasureTheory Set Filter

namespace HardGapBarrier1.SubHorizonRS2

noncomputable section

/-! ## 1. Core Definitions: `montgomeryWeight`, `D`, `Q` -/

/-- Montgomery tent weight `min (n / x) (x / n)` (equals `0` at `n = 0` for `x > 0`). -/
def montgomeryWeight (x : ℝ) (n : ℕ) : ℝ := min ((n : ℝ) / x) (x / (n : ℝ))
/-- Literal Montgomery diagonal sum `D(x) = ∑_{n ≥ 1} (Λ(n)² / n) min(n/x, x/n)²`. -/
def D (x : ℝ) : ℝ := ∑' n : ℕ, (Λ n ^ 2 / (n : ℝ)) * (montgomeryWeight x n) ^ 2
/-- Weighted `n`-moment `Q(x) = ∑_{n ≥ 1} Λ(n)² min(n/x, x/n)²`. -/
def Q (x : ℝ) : ℝ := ∑' n : ℕ, Λ n ^ 2 * (montgomeryWeight x n) ^ 2
lemma montgomeryWeight_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 ≤ montgomeryWeight x n :=
  le_min (div_nonneg (Nat.cast_nonneg n) hx.le) (div_nonneg hx.le (Nat.cast_nonneg n))
lemma montgomeryWeight_le_div {x : ℝ} (n : ℕ) : montgomeryWeight x n ≤ x / (n : ℝ) := min_le_right _ _
lemma montgomeryWeight_le_one {x : ℝ} (hx : 0 < x) (n : ℕ) : montgomeryWeight x n ≤ 1 := by
  by_cases hn : (n : ℝ) ≤ x
  · exact le_trans (min_le_left _ _) ((div_le_one hx).mpr hn)
  · have hlt : x < (n : ℝ) := lt_of_not_ge hn
    exact le_trans (min_le_right _ _) ((div_le_one (lt_trans hx hlt)).mpr hlt.le)

/-- Elementary log-vs-power bound: `(Real.log n)² ≤ 64 * n^(1/4)` for all `n : ℕ`. -/
lemma log_sq_le_rpow_quarter (n : ℕ) : Real.log n ^ 2 ≤ 64 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 8)) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 ((1 : ℝ) / 8))
    linarith
  rw [Real.log_rpow hn0] at h1
  have hlog : Real.log n ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 8) := by linarith
  have hsq : Real.log n ^ 2 ≤ (8 * (n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg hn') hlog 2
  calc Real.log n ^ 2 ≤ 64 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by nlinarith
    _ = 64 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hn0.le]
        norm_num

/-- `Q(x)` summand is summable for all `x > 0`. -/
lemma Q_summable {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => Λ n ^ 2 * (montgomeryWeight x n) ^ 2) := by
  have hbase : Summable (fun n : ℕ => (64 * x ^ 2) * ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hΛ : Λ n ^ 2 ≤ Real.log n ^ 2 :=
    pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_le_log 2
  have hw : (montgomeryWeight x n) ^ 2 ≤ (x / (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (montgomeryWeight_nonneg hx n) (montgomeryWeight_le_div n) 2
  calc Λ n ^ 2 * (montgomeryWeight x n) ^ 2
      ≤ Real.log n ^ 2 * (x / (n : ℝ)) ^ 2 :=
        mul_le_mul hΛ hw (sq_nonneg _) (sq_nonneg _)
    _ ≤ (64 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (x ^ 2 / (n : ℝ) ^ 2) := by
        rw [div_pow]
        exact mul_le_mul_of_nonneg_right (log_sq_le_rpow_quarter n) (by positivity)
    _ = (64 * x ^ 2) * ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
        have hpow : (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ 2 = ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn0, ← Real.rpow_neg hn0.le]
          norm_num
        calc (64 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (x ^ 2 / (n : ℝ) ^ 2)
            = (64 * x ^ 2) * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ 2) := by ring
          _ = (64 * x ^ 2) * ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by rw [hpow]

/-- `D(x)` summand is summable for all `x > 0`. -/
lemma D_summable {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => (Λ n ^ 2 / (n : ℝ)) * (montgomeryWeight x n) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (Q_summable hx)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg _) hn1) (sq_nonneg _)

lemma D_nonneg (x : ℝ) : 0 ≤ D x :=
  tsum_nonneg fun n => mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)) (sq_nonneg _)
lemma Q_nonneg (x : ℝ) : 0 ≤ Q x := tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-! ## 2. Elementary Fourier & Mellin Inversion Identities -/

private lemma integral_exp_Ioi_neg {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ∫ u in Ioi (0 : ℝ), Complex.exp ((-(a : ℂ) + Complex.I * (r : ℂ)) * (u : ℂ)) =
      1 / ((a : ℂ) - Complex.I * (r : ℂ)) := by
  have hre : (-(a : ℂ) + Complex.I * (r : ℂ)).re < 0 := by simp [ha]
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hne : (a : ℂ) - Complex.I * (r : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne' : -(a : ℂ) + Complex.I * (r : ℂ) ≠ 0 := fun h => hne (by linear_combination -h)
  field_simp [hne, hne']
  ring

private lemma integral_exp_Iic_pos {b : ℝ} (hb : 0 < b) (r : ℝ) :
    ∫ u in Iic (0 : ℝ), Complex.exp (((b : ℂ) + Complex.I * (r : ℂ)) * (u : ℂ)) =
      1 / ((b : ℂ) + Complex.I * (r : ℂ)) := by
  have hre : 0 < ((b : ℂ) + Complex.I * (r : ℂ)).re := by simp [hb]
  rw [integral_exp_mul_complex_Iic hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- Two-sided exponential `k_{a,b}(u) = e^{-a u}` (`u ≥ 0`), `e^{b u}` (`u < 0`). -/
private def twoSidedExp (a b : ℝ) (u : ℝ) : ℂ :=
  if 0 ≤ u then Complex.exp ((-(a : ℂ)) * (u : ℂ)) else Complex.exp ((b : ℂ) * (u : ℂ))

private lemma continuous_twoSidedExp (a b : ℝ) : Continuous (twoSidedExp a b) := by
  unfold twoSidedExp
  refine Continuous.if_le
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    continuous_const continuous_id ?_
  intro u hu; simp [← hu]

private lemma eqOn_twoSidedExp_Iic (a b : ℝ) :
    EqOn (twoSidedExp a b) (fun u => Complex.exp ((b : ℂ) * (u : ℂ))) (Iic 0) := by
  intro u hu
  rcases eq_or_lt_of_le (mem_Iic.mp hu) with rfl | hlt
  · simp [twoSidedExp]
  · simp [twoSidedExp, not_le.mpr hlt]

private lemma integrable_twoSidedExp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (twoSidedExp a b) := by
  have h1 : IntegrableOn (twoSidedExp a b) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := (b : ℂ)) (by simp [hb]) 0).congr_fun
      (eqOn_twoSidedExp_Iic a b).symm measurableSet_Iic
  have h2 : IntegrableOn (twoSidedExp a b) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -(a : ℂ)) (by simp [ha]) 0).congr_fun
      (fun u hu => by simp [twoSidedExp, (mem_Ioi.mp hu).le]) measurableSet_Ioi
  have hunion := h1.union h2
  rwa [Iic_union_Ioi, integrableOn_univ] at hunion

private lemma paperFT_twoSidedExp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    Zeta23.paperFT (twoSidedExp a b) (r : ℂ) =
      1 / ((a : ℂ) - Complex.I * (r : ℂ)) + 1 / ((b : ℂ) + Complex.I * (r : ℂ)) := by
  unfold Zeta23.paperFT
  have eIic : EqOn (fun u : ℝ => twoSidedExp a b u * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)))
      (fun u => Complex.exp (((b : ℂ) + Complex.I * (r : ℂ)) * (u : ℂ))) (Iic 0) := by
    intro u hu; dsimp only
    rw [eqOn_twoSidedExp_Iic a b hu, ← Complex.exp_add]; congr 1; ring
  have eIoi : EqOn (fun u : ℝ => twoSidedExp a b u * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)))
      (fun u => Complex.exp ((-(a : ℂ) + Complex.I * (r : ℂ)) * (u : ℂ))) (Ioi 0) := by
    intro u hu; dsimp only
    simp only [twoSidedExp, (mem_Ioi.mp hu).le, ↓reduceIte, ← Complex.exp_add]; congr 1; ring
  have h1 := (integrableOn_exp_mul_complex_Iic (a := (b : ℂ) + Complex.I * (r : ℂ))
    (by simp [hb]) 0).congr_fun eIic.symm measurableSet_Iic
  have h2 := (integrableOn_exp_mul_complex_Ioi (a := -(a : ℂ) + Complex.I * (r : ℂ))
    (by simp [ha]) 0).congr_fun eIoi.symm measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) h1 h2,
    setIntegral_congr_fun measurableSet_Iic eIic, setIntegral_congr_fun measurableSet_Ioi eIoi,
    integral_exp_Iic_pos hb r, integral_exp_Ioi_neg ha r, add_comm]

lemma integrable_inv_prod_linear {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun r : ℝ =>
      1 / ((a : ℂ) - Complex.I * (r : ℂ)) + 1 / ((b : ℂ) + Complex.I * (r : ℂ))) := by
  have heq : (fun r : ℝ => 1 / ((a : ℂ) - Complex.I * (r : ℂ)) + 1 / ((b : ℂ) + Complex.I * (r : ℂ))) =
      fun r : ℝ => ((a + b : ℝ) : ℂ) /
        (((a : ℂ) - Complex.I * (r : ℂ)) * ((b : ℂ) + Complex.I * (r : ℂ))) := by
    ext r
    have h1 : (a : ℂ) - Complex.I * (r : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : (b : ℂ) + Complex.I * (r : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    field_simp [h1, h2]; push_cast; ring
  rw [heq]
  set m : ℝ := min a b
  have hm : 0 < m := lt_min ha hb
  have hmaj : Integrable (fun r : ℝ => (a + b) / (m ^ 2 + r ^ 2)) := by
    have h1 : Integrable (fun r : ℝ => (1 + (r / m) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_div hm.ne'
    refine (h1.const_mul ((a + b) / m ^ 2)).congr (Eventually.of_forall fun r => ?_)
    have hm0 : m ^ 2 + r ^ 2 ≠ 0 := by positivity
    field_simp [hm.ne', hm0]
  have hc1 : Continuous (fun r : ℝ => (a : ℂ) - Complex.I * (r : ℂ)) :=
    continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have hc2 : Continuous (fun r : ℝ => (b : ℂ) + Complex.I * (r : ℂ)) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  refine hmaj.mono' ?_ (Eventually.of_forall fun r => ?_)
  · refine (Continuous.div continuous_const (hc1.mul hc2) fun r => mul_ne_zero ?_ ?_).aestronglyMeasurable
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hna : m ^ 2 + r ^ 2 ≤ ‖(a : ℂ) - Complex.I * (r : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : ((a : ℂ) - Complex.I * (r : ℂ)).re = a := by simp
      have him : ((a : ℂ) - Complex.I * (r : ℂ)).im = -r := by simp
      rw [hre, him]
      have : m ≤ a := min_le_left a b; nlinarith
    have hnb : m ^ 2 + r ^ 2 ≤ ‖(b : ℂ) + Complex.I * (r : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : ((b : ℂ) + Complex.I * (r : ℂ)).re = b := by simp
      have him : ((b : ℂ) + Complex.I * (r : ℂ)).im = r := by simp
      rw [hre, him]
      have : m ≤ b := min_le_right a b; nlinarith
    have hprod : m ^ 2 + r ^ 2 ≤
        ‖(a : ℂ) - Complex.I * (r : ℂ)‖ * ‖(b : ℂ) + Complex.I * (r : ℂ)‖ := by
      have hnn : 0 ≤ ‖(a : ℂ) - Complex.I * (r : ℂ)‖ * ‖(b : ℂ) + Complex.I * (r : ℂ)‖ := by
        positivity
      have hsq : (m ^ 2 + r ^ 2) * (m ^ 2 + r ^ 2) ≤
          (‖(a : ℂ) - Complex.I * (r : ℂ)‖ * ‖(b : ℂ) + Complex.I * (r : ℂ)‖) *
            (‖(a : ℂ) - Complex.I * (r : ℂ)‖ * ‖(b : ℂ) + Complex.I * (r : ℂ)‖) := by
        have := mul_le_mul hna hnb (by positivity) (by positivity)
        linarith [show ‖(a : ℂ) - Complex.I * (r : ℂ)‖ ^ 2 * ‖(b : ℂ) + Complex.I * (r : ℂ)‖ ^ 2 =
          (‖(a : ℂ) - Complex.I * (r : ℂ)‖ * ‖(b : ℂ) + Complex.I * (r : ℂ)‖) *
            (‖(a : ℂ) - Complex.I * (r : ℂ)‖ * ‖(b : ℂ) + Complex.I * (r : ℂ)‖) by ring]
      nlinarith
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) hprod

private lemma integrable_fourier_twoSidedExp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (𝓕 (twoSidedExp a b)) := by
  let g : ℝ → ℂ := fun r => Zeta23.paperFT (twoSidedExp a b) (r : ℂ)
  have h1 : Integrable g :=
    (integrable_inv_prod_linear ha hb).congr
      (Eventually.of_forall fun r => (paperFT_twoSidedExp ha hb r).symm)
  have h2 : 𝓕 (twoSidedExp a b) = fun ξ : ℝ => g ((-2 * Real.pi) * ξ) := by
    ext ξ; dsimp only [g]
    rw [Zeta23.EF.paperFT_ofReal_eq_fourier,
      show -(-2 * Real.pi * ξ) / (2 * Real.pi) = ξ by field_simp [Real.pi_ne_zero]]
  rw [h2]
  exact h1.comp_mul_left' (by have := Real.pi_pos; linarith : (-2 * Real.pi : ℝ) ≠ 0)

/-- General two-sided inverse Fourier formula for `a, b > 0`. -/
theorem inv_fourier_twoSidedExp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (1 / ((a : ℂ) + Complex.I * (t : ℂ)) + 1 / ((b : ℂ) - Complex.I * (t : ℂ))) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) = twoSidedExp a b u := by
  have hinv := Zeta23.EF.paper_inversion (continuous_twoSidedExp a b)
    (integrable_twoSidedExp ha hb) (integrable_fourier_twoSidedExp ha hb) u
  rw [hinv]
  apply congrArg ((1 / (2 * (Real.pi : ℂ))) * ·)
  rw [← MeasureTheory.integral_neg_eq_self
    (f := fun t : ℝ => Zeta23.paperFT (twoSidedExp a b) (t : ℂ) *
      Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)))]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [paperFT_twoSidedExp ha hb (-t), Complex.ofReal_neg,
    show (a : ℂ) - Complex.I * -(t : ℂ) = (a : ℂ) + Complex.I * (t : ℂ) by ring,
    show (b : ℂ) + Complex.I * -(t : ℂ) = (b : ℂ) - Complex.I * (t : ℂ) by ring,
    show -Complex.I * -(t : ℂ) * (u : ℂ) = Complex.I * (t : ℂ) * (u : ℂ) by ring]

/-- **Exact Mellin inversion of the Montgomery tent weight** `min(y, y⁻¹)²` for `|c| < 2`, `y > 0`. -/
theorem mellin_montgomeryWeight {c y : ℝ} (hc1 : -2 < c) (hc2 : c < 2) (hy : 0 < y) :
    (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (4 / (4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) = ((min y y⁻¹ ^ 2 : ℝ) : ℂ) := by
  have hinv := inv_fourier_twoSidedExp (by linarith : 0 < 2 + c) (by linarith : 0 < 2 - c) (Real.log y)
  have hmul := congrArg (fun z : ℂ => ((y ^ c : ℝ) : ℂ) * z) hinv
  have hlhs : ((y ^ c : ℝ) : ℂ) *
      ((1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (1 / (((2 + c : ℝ) : ℂ) + Complex.I * (t : ℂ)) +
          1 / (((2 - c : ℝ) : ℂ) - Complex.I * (t : ℂ))) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log y : ℂ))) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (4 / (4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
          (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) := by
    rw [mul_left_comm, ← integral_const_mul]
    congr 1; refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have hne1 : ((2 + c : ℝ) : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hne2 : ((2 - c : ℝ) : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hfac : 4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 =
        (((2 + c : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (((2 - c : ℝ) : ℂ) - Complex.I * (t : ℂ)) := by
      push_cast; ring
    have hcpow : (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) =
        ((y ^ c : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (Real.log y : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
        ← Complex.ofReal_log hy.le, Real.rpow_def_of_pos hy, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hfac, hcpow]; field_simp [hne1, hne2]; push_cast; ring
  have hrhs : ((y ^ c : ℝ) : ℂ) * twoSidedExp (2 + c) (2 - c) (Real.log y) =
      ((min y y⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hy, Complex.ofReal_exp]
    unfold twoSidedExp
    by_cases h1 : 1 ≤ y
    · have hlog : 0 ≤ Real.log y := Real.log_nonneg h1
      simp only [hlog, ↓reduceIte, ← Complex.exp_add]
      rw [min_eq_right (le_trans (inv_le_one_of_one_le₀ h1) h1),
        show ((Real.log y * c : ℝ) : ℂ) + -(((2 + c : ℝ) : ℂ)) * (Real.log y : ℂ) =
          ((-2 * Real.log y : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
      congr 1
      rw [show -2 * Real.log y = Real.log (y⁻¹ ^ 2) by rw [Real.log_pow, Real.log_inv]; ring,
        Real.exp_log (by positivity)]
    · have hlt : y < 1 := lt_of_not_ge h1
      have hlog : ¬(0 ≤ Real.log y) := not_le.mpr (Real.log_neg hy hlt)
      simp only [hlog, ↓reduceIte, ← Complex.exp_add]
      rw [min_eq_left (le_trans hlt.le ((one_le_inv₀ hy).mpr hlt.le)),
        show ((Real.log y * c : ℝ) : ℂ) + ((2 - c : ℝ) : ℂ) * (Real.log y : ℂ) =
          ((2 * Real.log y : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
      congr 1
      rw [show 2 * Real.log y = Real.log (y ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (by positivity)]
  rw [← hlhs, hmul, hrhs]

/-- One-sided `u e^{-a u}` function for inverse Laplace transform of `1 / s²`. -/
private def oneSidedRamp (a : ℝ) (u : ℝ) : ℂ :=
  if 0 ≤ u then (u : ℂ) * Complex.exp ((-(a : ℂ)) * (u : ℂ)) else 0

private lemma continuous_oneSidedRamp (a : ℝ) : Continuous (oneSidedRamp a) := by
  unfold oneSidedRamp
  refine Continuous.if_le
    (Complex.continuous_ofReal.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    continuous_const continuous_const continuous_id ?_
  intro u hu; simp [← hu]

private lemma eqOn_oneSidedRamp_Iic (a : ℝ) : EqOn (oneSidedRamp a) (fun _ => 0) (Iic 0) := by
  intro u hu
  rcases eq_or_lt_of_le (mem_Iic.mp hu) with rfl | hlt
  · simp [oneSidedRamp]
  · simp [oneSidedRamp, not_le.mpr hlt]

private lemma integrable_oneSidedRamp {a : ℝ} (ha : 0 < a) : Integrable (oneSidedRamp a) := by
  have hIoi : IntegrableOn (fun u : ℝ => (u : ℂ) * Complex.exp ((-(a : ℂ)) * (u : ℂ))) (Ioi 0) := by
    have hreal : IntegrableOn (fun u : ℝ => u * Real.exp (-a * u)) (Ioi 0) := by
      have hdom : IntegrableOn (fun u : ℝ => (2 / a) * Real.exp (-(a / 2) * u)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul (2 / a)
      refine hdom.mono'
        (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [Real.norm_of_nonneg (by positivity)]
      have he : a / 2 * u + 1 ≤ Real.exp (a / 2 * u) := Real.add_one_le_exp _
      have hmul : u * Real.exp (-(a / 2) * u) ≤ 2 / a := by
        rw [show -(a / 2) * u = -(a / 2 * u) by ring, Real.exp_neg,
          mul_inv_le_iff₀ (Real.exp_pos _)]
        calc u = (2 / a) * (a / 2 * u) := by field_simp [ha.ne']
          _ ≤ (2 / a) * Real.exp (a / 2 * u) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [show Real.exp (-a * u) = Real.exp (-(a / 2) * u) * Real.exp (-(a / 2) * u) by
        rw [← Real.exp_add]; congr 1; ring]
      calc u * (Real.exp (-(a / 2) * u) * Real.exp (-(a / 2) * u))
          = (u * Real.exp (-(a / 2) * u)) * Real.exp (-(a / 2) * u) := by ring
        _ ≤ (2 / a) * Real.exp (-(a / 2) * u) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    refine hreal.mono'
      (Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, Complex.norm_exp]
    simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact le_rfl
  have h1 : IntegrableOn (oneSidedRamp a) (Iic 0) :=
    integrableOn_zero.congr_fun (eqOn_oneSidedRamp_Iic a).symm measurableSet_Iic
  have h2 : IntegrableOn (oneSidedRamp a) (Ioi 0) :=
    hIoi.congr_fun (fun u hu => by simp [oneSidedRamp, (mem_Ioi.mp hu).le]) measurableSet_Ioi
  have hunion := h1.union h2
  rwa [Iic_union_Ioi, integrableOn_univ] at hunion

private lemma paperFT_oneSidedRamp {a : ℝ} (ha : 0 < a) (r : ℝ) :
    Zeta23.paperFT (oneSidedRamp a) (r : ℂ) = 1 / ((a : ℂ) - Complex.I * (r : ℂ)) ^ 2 := by
  unfold Zeta23.paperFT
  set z : ℂ := (a : ℂ) - Complex.I * (r : ℂ) with hzdef
  have hzre : 0 < z.re := by simp [hzdef, ha]
  have hzne : z ≠ 0 := fun h => by rw [h] at hzre; simp at hzre
  have eIic : EqOn (fun u : ℝ => oneSidedRamp a u * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)))
      (fun _ => 0) (Iic 0) := fun u hu => by dsimp only; rw [eqOn_oneSidedRamp_Iic a hu, zero_mul]
  have hIic : IntegrableOn (fun u : ℝ => oneSidedRamp a u * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) (Iic 0) :=
    integrableOn_zero.congr_fun eIic.symm measurableSet_Iic
  have hIoi_int : IntegrableOn (fun u : ℝ => (u : ℂ) * Complex.exp (-z * (u : ℂ))) (Ioi 0) := by
    have h1 := (integrable_oneSidedRamp ha).integrableOn (s := Ioi 0)
    refine h1.norm.mono'
      (Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    have hu0 : 0 < u := mem_Ioi.mp hu
    simp only [oneSidedRamp, hu0.le, ↓reduceIte, norm_mul, Complex.norm_exp, neg_mul, neg_re,
      hzdef, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      sub_zero]
    exact le_rfl
  have eIoi : EqOn (fun u : ℝ => oneSidedRamp a u * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)))
      (fun u => (u : ℂ) * Complex.exp (-z * (u : ℂ))) (Ioi 0) := by
    intro u hu; dsimp only
    simp only [oneSidedRamp, (mem_Ioi.mp hu).le, ↓reduceIte, mul_assoc, ← Complex.exp_add]
    congr 2; rw [hzdef]; ring
  have h2 := hIoi_int.congr_fun eIoi.symm measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hIic h2,
    setIntegral_congr_fun measurableSet_Iic eIic, integral_zero, zero_add,
    setIntegral_congr_fun measurableSet_Ioi eIoi]
  let F : ℝ → ℂ := fun u => ((-z * (u : ℂ) - 1) / z ^ 2) * Complex.exp (-z * (u : ℂ))
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F ((u : ℂ) * Complex.exp (-z * (u : ℂ))) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ => (-z * (t : ℂ) - 1) / z ^ 2) (-z / z ^ 2) u := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      simpa only [mul_one] using ((h1.const_mul (-z)).sub_const 1).div_const (z ^ 2)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-z * (t : ℂ)))
        ((-z) * Complex.exp (-z * (u : ℂ))) u := by
      have h1 : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z * 1) u :=
        Complex.ofRealCLM.hasDerivAt.const_mul (-z)
      simpa [mul_comm] using h1.cexp
    convert hlin.mul hexp using 1
    field_simp [hzne]; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : ∀ᶠ u : ℝ in atTop, ‖F u‖ ≤ ((‖z‖ * u + 1) / ‖z‖ ^ 2) * Real.exp (-a * u) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      dsimp only [F]
      rw [norm_mul, norm_div, norm_pow, Complex.norm_exp,
        show (-z * (u : ℂ)).re = -a * u by simp [hzdef]]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
        (Real.exp_pos _).le
      calc ‖-z * (u : ℂ) - 1‖ ≤ ‖-z * (u : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ * u + 1 := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu, norm_one]
    have hlim : Tendsto (fun u : ℝ => ((‖z‖ * u + 1) / ‖z‖ ^ 2) * Real.exp (-a * u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => u * Real.exp (-a * u)) atTop (𝓝 0) := by
        have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop ha)
        have heq : (fun u : ℝ => u * Real.exp (-a * u)) =
            fun u => a⁻¹ * ((a * u) ^ 1 * Real.exp (-(a * u))) := by
          ext u; rw [pow_one, show -(a * u) = -a * u by ring]; field_simp [ha.ne']
        rw [heq]; simpa using hcomp.const_mul a⁻¹
      have h2 : Tendsto (fun u : ℝ => Real.exp (-a * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      have heq : (fun u : ℝ => ((‖z‖ * u + 1) / ‖z‖ ^ 2) * Real.exp (-a * u)) =
          fun u => (‖z‖ / ‖z‖ ^ 2) * (u * Real.exp (-a * u)) + (1 / ‖z‖ ^ 2) * Real.exp (-a * u) := by
        ext u; ring
      rw [heq]; simpa using (h1.const_mul _).add (h2.const_mul _)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hdom hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hIoi_int htop]
  simp only [F, Complex.ofReal_zero, mul_zero, zero_sub, Complex.exp_zero, mul_one]
  ring

private lemma integrable_fourier_oneSidedRamp {a : ℝ} (ha : 0 < a) :
    Integrable (𝓕 (oneSidedRamp a)) := by
  let g : ℝ → ℂ := fun r => Zeta23.paperFT (oneSidedRamp a) (r : ℂ)
  have h1 : Integrable g := by
    have hmaj : Integrable (fun r : ℝ => (a ^ 2 + r ^ 2)⁻¹) := by
      have := integrable_inv_one_add_sq.comp_div ha.ne'
      refine (this.const_mul (a ^ 2)⁻¹).congr (Eventually.of_forall fun r => ?_)
      have h0 : a ^ 2 + r ^ 2 ≠ 0 := by positivity
      field_simp [ha.ne', h0]
    have hsq : Continuous (fun r : ℝ => ((a : ℂ) - Complex.I * (r : ℂ)) ^ 2) :=
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow 2
    have hbase : Integrable (fun r : ℝ => 1 / ((a : ℂ) - Complex.I * (r : ℂ)) ^ 2) := by
      refine hmaj.mono' ?_ (Eventually.of_forall fun r => ?_)
      · refine (Continuous.div continuous_const hsq fun r => pow_ne_zero 2 ?_).aestronglyMeasurable
        intro h; have := congrArg Complex.re h; simp at this; linarith
      · rw [norm_div, norm_one, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : ((a : ℂ) - Complex.I * (r : ℂ)).re = a := by simp
        have him : ((a : ℂ) - Complex.I * (r : ℂ)).im = -r := by simp
        rw [hre, him, one_div, show a * a + -r * -r = a ^ 2 + r ^ 2 by ring]
    exact hbase.congr (Eventually.of_forall fun r => (paperFT_oneSidedRamp ha r).symm)
  have h2 : 𝓕 (oneSidedRamp a) = fun ξ : ℝ => g ((-2 * Real.pi) * ξ) := by
    ext ξ; dsimp only [g]
    rw [Zeta23.EF.paperFT_ofReal_eq_fourier,
      show -(-2 * Real.pi * ξ) / (2 * Real.pi) = ξ by field_simp [Real.pi_ne_zero]]
  rw [h2]
  have hne : (-2 * Real.pi : ℝ) ≠ 0 := by have := Real.pi_pos; linarith
  exact h1.comp_mul_left' hne

/-- Inverse Laplace transform of `1 / s²` on `Re s = a > 0`: equals `log x` for `x ≥ 1`. -/
theorem inv_laplace_sq_pos {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x) :
    (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I) /
        (((a : ℂ) + (t : ℂ) * Complex.I) ^ 2) = (Real.log x : ℂ) := by
  have hx0 : 0 < x := by linarith
  have hinv := Zeta23.EF.paper_inversion (continuous_oneSidedRamp a) (integrable_oneSidedRamp ha)
    (integrable_fourier_oneSidedRamp ha) (Real.log x)
  have hmul := congrArg (fun z : ℂ => ((x ^ a : ℝ) : ℂ) * z) hinv
  have hrhs : ((x ^ a : ℝ) : ℂ) * oneSidedRamp a (Real.log x) = (Real.log x : ℂ) := by
    simp only [oneSidedRamp, Real.log_nonneg hx, ↓reduceIte]
    rw [Real.rpow_def_of_pos hx0, Complex.ofReal_exp]
    have hmul' : Complex.exp ((Real.log x * a : ℝ) : ℂ) *
        ((Real.log x : ℂ) * Complex.exp (-(a : ℂ) * (Real.log x : ℂ))) =
        (Real.log x : ℂ) * Complex.exp (((Real.log x * a : ℝ) : ℂ) + -(a : ℂ) * (Real.log x : ℂ)) := by
      rw [Complex.exp_add]; ring
    rw [hmul', show ((Real.log x * a : ℝ) : ℂ) + -(a : ℂ) * (Real.log x : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, mul_one]
  rw [hrhs] at hmul
  rw [hmul, mul_left_comm]
  congr 1
  rw [← Zeta23.EF.cintegral_const_mul,
    ← MeasureTheory.integral_neg_eq_self
      (f := fun t : ℝ => ((x ^ a : ℝ) : ℂ) * (Zeta23.paperFT (oneSidedRamp a) (t : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ))))]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [paperFT_oneSidedRamp ha (-t)]
  have hcpow : (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I) =
      ((x ^ a : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le, Real.rpow_def_of_pos hx0, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hcpow]
  push_cast
  rw [show (a : ℂ) - Complex.I * -(t : ℂ) = (a : ℂ) + (t : ℂ) * Complex.I by ring,
    show -Complex.I * -(t : ℂ) * (Real.log x : ℂ) = Complex.I * (t : ℂ) * (Real.log x : ℂ) by ring]
  ring

/-- Two-pole inverse Laplace transform on `Re s = c > 1`: equals `x - x⁻¹` for `x ≥ 1`. -/
theorem inv_laplace_two_poles_right {c x : ℝ} (hc : 1 < c) (hx : 1 ≤ x) :
    (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, 2 * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        ((((c : ℂ) + (t : ℂ) * Complex.I) - 1) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)) =
      ((x - x⁻¹ : ℝ) : ℂ) := by
  have hx0 : 0 < x := by linarith
  have ha1 : 0 < c - 1 := by linarith
  have ha2 : 0 < c + 1 := by linarith
  have h1 := inv_fourier_twoSidedExp ha1 one_pos (Real.log x)
  have h2 := inv_fourier_twoSidedExp ha2 one_pos (Real.log x)
  have mkInt : ∀ {a : ℝ}, 0 < a → Integrable (fun t : ℝ =>
      (1 / ((a : ℂ) + Complex.I * (t : ℂ)) + 1 / (((1 : ℝ) : ℂ) - Complex.I * (t : ℂ))) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ))) := by
    intro a ha
    have hb := (integrable_inv_prod_linear ha one_pos).comp_neg
    have hca : Continuous (fun t : ℝ => (a : ℂ) + Complex.I * (t : ℂ)) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    have hcb : Continuous (fun t : ℝ => ((1 : ℝ) : ℂ) - Complex.I * (t : ℂ)) :=
      continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
    have hce : Continuous (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    refine hb.norm.mono' ?_ (Eventually.of_forall fun t => ?_)
    · refine ((Continuous.add (Continuous.div continuous_const hca fun t => ?_)
          (Continuous.div continuous_const hcb fun t => ?_)).mul hce).aestronglyMeasurable
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this
    · rw [norm_mul, show Complex.I * (t : ℂ) * (Real.log x : ℂ) = ((t * Real.log x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add, Complex.ofReal_one]
      rw [show (1 : ℂ) + -(Complex.I * (t : ℂ)) = 1 - Complex.I * (t : ℂ) by ring]
  have hsub := congrArg (fun z : ℂ => ((x ^ c : ℝ) : ℂ) * z) (congrArg₂ (· - ·) h1 h2)
  have hrhs : ((x ^ c : ℝ) : ℂ) *
      (twoSidedExp (c - 1) 1 (Real.log x) - twoSidedExp (c + 1) 1 (Real.log x)) =
      ((x - x⁻¹ : ℝ) : ℂ) := by
    simp only [twoSidedExp, Real.log_nonneg hx, ↓reduceIte, mul_sub]
    rw [Real.rpow_def_of_pos hx0, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      show ((Real.log x * c : ℝ) : ℂ) + -(((c - 1 : ℝ) : ℂ)) * (Real.log x : ℂ) =
        (Real.log x : ℂ) by push_cast; ring,
      show ((Real.log x * c : ℝ) : ℂ) + -(((c + 1 : ℝ) : ℂ)) * (Real.log x : ℂ) =
        ((-Real.log x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, Real.exp_log hx0,
      Real.exp_neg, Real.exp_log hx0]
    push_cast; ring
  rw [hrhs] at hsub
  rw [← hsub, ← mul_sub, ← integral_sub (mkInt ha1) (mkInt ha2), mul_left_comm]
  congr 1
  rw [← Zeta23.EF.cintegral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  have hne1 : ((c : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hne2 : ((c : ℂ) + (t : ℂ) * Complex.I) + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hne3 : ((1 : ℝ) : ℂ) - Complex.I * (t : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have hcpow : (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) =
      ((x ^ c : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le, Real.rpow_def_of_pos hx0, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have halg : (2 : ℂ) / ((((c : ℂ) + (t : ℂ) * Complex.I) - 1) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)) =
      (1 / (((c : ℂ) + (t : ℂ) * Complex.I) - 1) + 1 / (((1 : ℝ) : ℂ) - Complex.I * (t : ℂ))) -
      (1 / (((c : ℂ) + (t : ℂ) * Complex.I) + 1) + 1 / (((1 : ℝ) : ℂ) - Complex.I * (t : ℂ))) := by
    field_simp [hne1, hne2, hne3]; ring
  rw [hcpow,
    show ((c - 1 : ℝ) : ℂ) + Complex.I * (t : ℂ) = ((c : ℂ) + (t : ℂ) * Complex.I) - 1 by push_cast; ring,
    show ((c + 1 : ℝ) : ℂ) + Complex.I * (t : ℂ) = ((c : ℂ) + (t : ℂ) * Complex.I) + 1 by push_cast; ring,
    show 2 * (((x ^ c : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ))) /
        ((((c : ℂ) + (t : ℂ) * Complex.I) - 1) * (((c : ℂ) + (t : ℂ) * Complex.I) + 1)) =
      ((x ^ c : ℝ) : ℂ) * (2 / ((((c : ℂ) + (t : ℂ) * Complex.I) - 1) *
        (((c : ℂ) + (t : ℂ) * Complex.I) + 1))) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) by ring, halg]
  ring

end

/-! ## 3. Concrete Non-Vacuity Witness -/
example : 0 ≤ D 1 ∧ 0 ≤ Q 1 ∧
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (4 / (4 - ((1 : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
        (1 : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) = 1 :=
  ⟨D_nonneg 1, Q_nonneg 1, by simpa using mellin_montgomeryWeight (c := 1) (y := 1) (by norm_num) (by norm_num) one_pos⟩
end HardGapBarrier1.SubHorizonRS2
