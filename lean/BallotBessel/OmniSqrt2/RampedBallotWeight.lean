/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.LipschitzSobolev
import BallotBessel.OmniSqrt2.LastExitGaussianBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Box-Ramped Last-Exit Weight & Kolmogorov Smoothing Transfer

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. `rampedLastExitBox k m y₀ B_box B_max c_sl (z : Fin k → ℝ)`: 1-Lipschitz box-ramped last-exit
   functional on `Fin k → ℝ` (`1 ≤ k ≤ K`) built atop `LipschitzSobolev.rampFun`.
2. `rampedLastExitBox_lipschitz_sobolev`: proves `(A t * g₀(Z t))²` is dominated by
   `(1 / δ) ∫_{t-δ/2}^{t+δ/2} (3 A² + 2 (δ A')² + 200 A² (δ S_Z)²) * g₁(Z x)² dx`.
3. `rampedLastExitBox_sq_le_gaussianSmoothed` & `lastExitHat_marginal_eq`: wires `g₁²` directly to
   `gaussianSmoothed σ (lastExitHatBox k k m y₀ B_box B_max)` via Kolmogorov smoothing, and
   identifies `∫ lastExitHat k k m y₀ d(stdWalkMeasure k) = ∫ lastExitHat K k m y₀ d(stdWalkMeasure K)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real Finset MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine
  (stdWalkMeasure walkSum driftedWalk walkMax walkSum_zero walkSum_eq_sum
   measurable_walkSum measurable_driftedWalk measurable_walkMax walkMax_ge walkMax_le_iff
   splitMeasEquiv stdWalkMeasure_split_mp walkSum_split_le)

namespace BallotBessel.OmniSqrt2

noncomputable section

private instance instIsProbProdGauss_rb {K : ℕ} (v : Fin K → ℝ≥0) :
    IsProbabilityMeasure (prodGaussMeasure v) := by
  unfold prodGaussMeasure; infer_instance

/-- Box-ramped 1-Lipschitz last-exit functional on `Fin k → ℝ` (`1 ≤ k`, slack `c_sl ∈ {0, 1}`). -/
def rampedLastExitBox (k m : ℕ) (y₀ B_box B_max c_sl : ℝ) (z : Fin k → ℝ) : ℝ :=
  let M_k := walkMax 1 z k
  let sup_z := if h : 0 < k then (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun r => |z r|) else 0
  rampFun (B_max - 150 + c_sl - M_k) *
  rampFun (B_box - 150 + c_sl - sup_z) *
  rampFun (M_k - (y₀ - 1 - c_sl)) *
  rampFun (driftedWalk 1 z k - M_k + ((m : ℝ) + 2 + c_sl)) *
  Real.exp M_k *
  ∑ j ∈ Finset.range (k + 1), rampFun (driftedWalk 1 z j - M_k + ((m : ℝ) + 2 + c_sl))

lemma rampedLastExitBox_nonneg (k m : ℕ) (y₀ B_box B_max c_sl : ℝ) (z : Fin k → ℝ) :
    0 ≤ rampedLastExitBox k m y₀ B_box B_max c_sl z := by
  unfold rampedLastExitBox; dsimp only
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (rampFun_nonneg _) (rampFun_nonneg _))
    (rampFun_nonneg _)) (rampFun_nonneg _)) (Real.exp_pos _).le)
    (Finset.sum_nonneg fun _ _ => rampFun_nonneg _)

lemma rampedLastExitBox_mono_slack {k m : ℕ} {y₀ B_box B_max c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (z : Fin k → ℝ) :
    rampedLastExitBox k m y₀ B_box B_max c₁ z ≤ rampedLastExitBox k m y₀ B_box B_max c₂ z := by
  unfold rampedLastExitBox; dsimp only
  have hnn : ∀ a : ℝ, 0 ≤ rampFun a := rampFun_nonneg
  refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
    (rampFun_mono (by linarith)) (rampFun_mono (by linarith)) (hnn _) (hnn _))
    (rampFun_mono (by linarith)) (hnn _) (mul_nonneg (hnn _) (hnn _)))
    (rampFun_mono (by linarith)) (hnn _) (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (hnn _)))
    le_rfl (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (hnn _)) (hnn _)))
    (Finset.sum_le_sum fun _ _ => rampFun_mono (by linarith))
    (Finset.sum_nonneg fun _ _ => hnn _)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (hnn _)) (hnn _)) (Real.exp_pos _).le)

/-- **Sobolev Domination for `A(t) * rampedLastExitBox k m y₀ B_box B_max 0 (Z(t))`:**
For any `C¹` `A, Z_r` (`r : Fin k`), with `S_Z(y) = ∑ r : Fin k, |Z_r'(y)|`, every `t ∈ [u, u + δ]`:
`(A t * g₀(Z t))² ≤ (1 / δ) ∫_u^{u+δ} (3 A(x)² + 2 (δ A'(x))² + 200 A(x)² (δ S_Z(x))²) * g₁(Z x)² dx`. -/
private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]; exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sup'_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun x => (insert a s).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (s.sup' hs' (fun i => f i x)) := by
        ext x; exact Finset.sup'_insert hs' _
      rw [heq]; exact (hf a (Finset.mem_insert_self a s)).max (ih hs' fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hs0
      have heq : (fun x => (insert a ∅ : Finset ι).sup' hs (fun i => f i x)) = f a := by ext x; simp
      rw [heq]; exact hf a (Finset.mem_singleton_self a)

private lemma integrable_sum_finset_rb {ι : Type*} {μ : Measure ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset_rb {ι : Type*} {μ : Measure ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_sum_finset_rb s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma lip_prod2_rb {u v U V D : ℝ → ℝ} {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hu : Continuous u) (hv : Continuous v) (hU : Continuous U) (hV : Continuous V) (hD : Continuous D)
    (hu_nn : ∀ y, 0 ≤ u y) (hv_nn : ∀ y, 0 ≤ v y) (hU_nn : ∀ y, 0 ≤ U y) (hV_nn : ∀ y, 0 ≤ V y)
    (hD_nn : ∀ y, 0 ≤ D y) (huU : ∀ y, u y ≤ U y) (hvV : ∀ y, v y ≤ V y)
    (hlu : ∀ {a b}, a ≤ b → |u b - u a| ≤ ∫ y in a..b, (c1 * U y * D y))
    (hlv : ∀ {a b}, a ≤ b → |v b - v a| ≤ ∫ y in a..b, (c2 * V y * D y))
    {a b : ℝ} (hab : a ≤ b) :
    |u b * v b - u a * v a| ≤ ∫ y in a..b, ((c1 + c2) * (U y * V y) * D y) := by
  have hcU : Continuous (fun y => c1 * U y * D y) := (continuous_const.mul hU).mul hD
  have hcV : Continuous (fun y => c2 * V y * D y) := (continuous_const.mul hV).mul hD
  refine (lipschitz_prod_integral_bound hab hu hv hcU hcV
    (fun y => mul_nonneg (mul_nonneg hc1 (hU_nn y)) (hD_nn y))
    (fun y => mul_nonneg (mul_nonneg hc2 (hV_nn y)) (hD_nn y))
    (fun _ _ _ h _ => hlu h) (fun _ _ _ h _ => hlv h)).trans ?_
  refine intervalIntegral.integral_mono_on hab
    (((hu.abs.mul hcV).add (hv.abs.mul hcU)).intervalIntegrable _ _)
    (((continuous_const.mul (hU.mul hV)).mul hD).intervalIntegrable _ _) fun y _ => by
      rw [abs_of_nonneg (hu_nn y), abs_of_nonneg (hv_nn y)]
      have h1 := mul_le_mul_of_nonneg_right (huU y) (mul_nonneg (mul_nonneg hc2 (hV_nn y)) (hD_nn y))
      have h2 := mul_le_mul_of_nonneg_right (hvV y) (mul_nonneg (mul_nonneg hc1 (hU_nn y)) (hD_nn y))
      linarith only [h1, h2]

private lemma lip_prod6_rb {c1 c2 c3 c4 c5 c6 : ℝ}
    {f1 f2 f3 f4 f5 f6 F1 F2 F3 F4 F5 F6 D : ℝ → ℝ}
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5) (hc6 : 0 ≤ c6)
    (hf1 : Continuous f1) (hf2 : Continuous f2) (hf3 : Continuous f3)
    (hf4 : Continuous f4) (hf5 : Continuous f5) (hf6 : Continuous f6)
    (hF1 : Continuous F1) (hF2 : Continuous F2) (hF3 : Continuous F3)
    (hF4 : Continuous F4) (hF5 : Continuous F5) (hF6 : Continuous F6) (hD : Continuous D)
    (hnn1 : ∀ x, 0 ≤ f1 x) (hnn2 : ∀ x, 0 ≤ f2 x) (hnn3 : ∀ x, 0 ≤ f3 x)
    (hnn4 : ∀ x, 0 ≤ f4 x) (hnn5 : ∀ x, 0 ≤ f5 x) (hnn6 : ∀ x, 0 ≤ f6 x)
    (hNN1 : ∀ x, 0 ≤ F1 x) (hNN2 : ∀ x, 0 ≤ F2 x) (hNN3 : ∀ x, 0 ≤ F3 x)
    (hNN4 : ∀ x, 0 ≤ F4 x) (hNN5 : ∀ x, 0 ≤ F5 x) (hNN6 : ∀ x, 0 ≤ F6 x) (hD_nn : ∀ x, 0 ≤ D x)
    (hle1 : ∀ x, f1 x ≤ F1 x) (hle2 : ∀ x, f2 x ≤ F2 x) (hle3 : ∀ x, f3 x ≤ F3 x)
    (hle4 : ∀ x, f4 x ≤ F4 x) (hle5 : ∀ x, f5 x ≤ F5 x) (hle6 : ∀ x, f6 x ≤ F6 x)
    (hl1 : ∀ {a b}, a ≤ b → |f1 b - f1 a| ≤ ∫ y in a..b, (c1 * F1 y * D y))
    (hl2 : ∀ {a b}, a ≤ b → |f2 b - f2 a| ≤ ∫ y in a..b, (c2 * F2 y * D y))
    (hl3 : ∀ {a b}, a ≤ b → |f3 b - f3 a| ≤ ∫ y in a..b, (c3 * F3 y * D y))
    (hl4 : ∀ {a b}, a ≤ b → |f4 b - f4 a| ≤ ∫ y in a..b, (c4 * F4 y * D y))
    (hl5 : ∀ {a b}, a ≤ b → |f5 b - f5 a| ≤ ∫ y in a..b, (c5 * F5 y * D y))
    (hl6 : ∀ {a b}, a ≤ b → |f6 b - f6 a| ≤ ∫ y in a..b, (c6 * F6 y * D y))
    {a b : ℝ} (hab : a ≤ b) :
    |f1 b * f2 b * f3 b * f4 b * f5 b * f6 b - f1 a * f2 a * f3 a * f4 a * f5 a * f6 a| ≤
      ∫ y in a..b, ((c1 + c2 + c3 + c4 + c5 + c6) * (F1 y * F2 y * F3 y * F4 y * F5 y * F6 y) * D y) := by
  have h12 : ∀ {x y}, x ≤ y → |f1 y * f2 y - f1 x * f2 x| ≤ ∫ s in x..y, ((c1 + c2) * (F1 s * F2 s) * D s) :=
    fun h => lip_prod2_rb hc1 hc2 hf1 hf2 hF1 hF2 hD hnn1 hnn2 hNN1 hNN2 hD_nn hle1 hle2 hl1 hl2 h
  have h123 : ∀ {x y}, x ≤ y → |(f1 y * f2 y) * f3 y - (f1 x * f2 x) * f3 x| ≤ ∫ s in x..y, ((c1 + c2 + c3) * ((F1 s * F2 s) * F3 s) * D s) :=
    fun h => lip_prod2_rb (add_nonneg hc1 hc2) hc3 (hf1.mul hf2) hf3 (hF1.mul hF2) hF3 hD
      (fun s => mul_nonneg (hnn1 s) (hnn2 s)) hnn3 (fun s => mul_nonneg (hNN1 s) (hNN2 s)) hNN3 hD_nn
      (fun s => mul_le_mul (hle1 s) (hle2 s) (hnn2 s) (hNN1 s)) hle3 h12 hl3 h
  have h45 : ∀ {x y}, x ≤ y → |f4 y * f5 y - f4 x * f5 x| ≤ ∫ s in x..y, ((c4 + c5) * (F4 s * F5 s) * D s) :=
    fun h => lip_prod2_rb hc4 hc5 hf4 hf5 hF4 hF5 hD hnn4 hnn5 hNN4 hNN5 hD_nn hle4 hle5 hl4 hl5 h
  have h456 : ∀ {x y}, x ≤ y → |(f4 y * f5 y) * f6 y - (f4 x * f5 x) * f6 x| ≤ ∫ s in x..y, ((c4 + c5 + c6) * ((F4 s * F5 s) * F6 s) * D s) :=
    fun h => lip_prod2_rb (add_nonneg hc4 hc5) hc6 (hf4.mul hf5) hf6 (hF4.mul hF5) hF6 hD
      (fun s => mul_nonneg (hnn4 s) (hnn5 s)) hnn6 (fun s => mul_nonneg (hNN4 s) (hNN5 s)) hNN6 hD_nn
      (fun s => mul_le_mul (hle4 s) (hle5 s) (hnn5 s) (hNN4 s)) hle6 h45 hl6 h
  have hall := lip_prod2_rb (add_nonneg (add_nonneg hc1 hc2) hc3) (add_nonneg (add_nonneg hc4 hc5) hc6)
    ((hf1.mul hf2).mul hf3) ((hf4.mul hf5).mul hf6) ((hF1.mul hF2).mul hF3) ((hF4.mul hF5).mul hF6) hD
    (fun s => mul_nonneg (mul_nonneg (hnn1 s) (hnn2 s)) (hnn3 s)) (fun s => mul_nonneg (mul_nonneg (hnn4 s) (hnn5 s)) (hnn6 s))
    (fun s => mul_nonneg (mul_nonneg (hNN1 s) (hNN2 s)) (hNN3 s)) (fun s => mul_nonneg (mul_nonneg (hNN4 s) (hNN5 s)) (hNN6 s)) hD_nn
    (fun s => mul_le_mul (mul_le_mul (hle1 s) (hle2 s) (hnn2 s) (hNN1 s)) (hle3 s) (hnn3 s) (mul_nonneg (hNN1 s) (hNN2 s)))
    (fun s => mul_le_mul (mul_le_mul (hle4 s) (hle5 s) (hnn5 s) (hNN4 s)) (hle6 s) (hnn6 s) (mul_nonneg (hNN4 s) (hNN5 s)))
    h123 h456 hab
  rw [show f1 b * f2 b * f3 b * f4 b * f5 b * f6 b - f1 a * f2 a * f3 a * f4 a * f5 a * f6 a =
    (f1 b * f2 b * f3 b) * (f4 b * f5 b * f6 b) - (f1 a * f2 a * f3 a) * (f4 a * f5 a * f6 a) by ring]
  exact hall.trans_eq (intervalIntegral.integral_congr fun y _ => by dsimp only [Pi.mul_apply]; ring)

set_option maxHeartbeats 800000 in
private lemma rampedLastExitBox_lip_and_cont {k m : ℕ} (hk : 1 ≤ k) (y₀ B_box B_max : ℝ)
    {Z Z' : ℝ → Fin k → ℝ} (hZ : ∀ (r : Fin k) (x : ℝ), HasDerivAt (fun s => Z s r) (Z' x r) x)
    (hZ'_cont : ∀ r : Fin k, Continuous (fun x => Z' x r)) :
    let g0 : (Fin k → ℝ) → ℝ := rampedLastExitBox k m y₀ B_box B_max 0
    let g1 : (Fin k → ℝ) → ℝ := rampedLastExitBox k m y₀ B_box B_max 1
    let SZ : ℝ → ℝ := fun x => ∑ r : Fin k, |Z' x r|
    Continuous (fun x => g0 (Z x)) ∧ Continuous (fun x => g1 (Z x)) ∧
    ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → |g0 (Z x₂) - g0 (Z x₁)| ≤ ∫ y in x₁..x₂, (8 * g1 (Z y) * SZ y) := by
  intro g0 g1 SZ
  have hZ_cont : ∀ r : Fin k, Continuous (fun x => Z x r) := fun r =>
    continuous_iff_continuousAt.mpr fun x => (hZ r x).continuousAt
  have hSZ_cont : Continuous SZ := continuous_sum_finset _ _ fun r _ => (hZ'_cont r).abs
  have hSZ_nn : ∀ x, 0 ≤ SZ x := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Basic integral-Lipschitz bounds for `driftedWalk`, `walkMax`, `sup_z`
  have hW_cont : ∀ j : ℕ, Continuous (fun x => driftedWalk 1 (Z x) j) := fun j => by
    unfold driftedWalk walkSum; exact (continuous_sum_finset _ _ fun r _ => by split_ifs; exact hZ_cont r; exact continuous_const).sub continuous_const
  have hM_cont : Continuous (fun x => walkMax 1 (Z x) k) := by
    unfold walkMax
    exact continuous_sup'_finset (Finset.range (k + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
      (fun j x => driftedWalk 1 (Z x) j) fun j _ => hW_cont j
  have hsup_cont : Continuous (fun x => (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r => |Z x r|)) :=
    continuous_sup'_finset Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r x => |Z x r|) fun r _ => (hZ_cont r).abs
  have hZ_lip : ∀ (r : Fin k) {x₁ x₂ : ℝ}, x₁ ≤ x₂ → |Z x₂ r - Z x₁ r| ≤ ∫ y in x₁..x₂, |Z' y r| := fun r {x₁ x₂} h12 => by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hZ r y) ((hZ'_cont r).intervalIntegrable _ _)]
    exact intervalIntegral.abs_integral_le_integral_abs h12
  have hW_lip : ∀ (j : ℕ) {x₁ x₂ : ℝ}, x₁ ≤ x₂ → |driftedWalk 1 (Z x₂) j - driftedWalk 1 (Z x₁) j| ≤ ∫ y in x₁..x₂, SZ y := fun j {x₁ x₂} h12 => by
    have hsub : driftedWalk 1 (Z x₂) j - driftedWalk 1 (Z x₁) j = ∑ r : Fin k, if r.1 < j then Z x₂ r - Z x₁ r else 0 := by
      unfold driftedWalk walkSum; rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    rw [hsub]
    calc |∑ r : Fin k, if r.1 < j then Z x₂ r - Z x₁ r else 0|
        ≤ ∑ r : Fin k, |if r.1 < j then Z x₂ r - Z x₁ r else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin k, |Z x₂ r - Z x₁ r| := Finset.sum_le_sum fun r _ => by split_ifs <;> simp
      _ ≤ ∑ r : Fin k, ∫ y in x₁..x₂, |Z' y r| := Finset.sum_le_sum fun r _ => hZ_lip r h12
      _ = ∫ y in x₁..x₂, SZ y := by
          unfold SZ; rw [intervalIntegral.integral_of_le h12,
            integral_sum_finset_rb Finset.univ (fun r y => |Z' y r|) fun r _ => (hZ'_cont r).abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self]
          simp_rw [← intervalIntegral.integral_of_le h12]
  have hM_lip : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → |walkMax 1 (Z x₂) k - walkMax 1 (Z x₁) k| ≤ ∫ y in x₁..x₂, SZ y := fun {x₁ x₂} h12 => by
    have h1 : ∀ u v : ℝ, (∀ j ∈ Finset.range (k + 1), driftedWalk 1 (Z u) j ≤ driftedWalk 1 (Z v) j + ∫ y in x₁..x₂, SZ y) →
        walkMax 1 (Z u) k ≤ walkMax 1 (Z v) k + ∫ y in x₁..x₂, SZ y := fun u v h => by
      unfold walkMax; exact Finset.sup'_le _ _ fun j hj => (h j hj).trans (add_le_add (Finset.le_sup' (f := fun j => driftedWalk 1 (Z v) j) hj) le_rfl)
    rw [abs_le]; constructor
    · linarith [h1 x₁ x₂ fun j _ => by linarith [(abs_le.mp (hW_lip j h12)).1]]
    · linarith [h1 x₂ x₁ fun j _ => by linarith [(abs_le.mp (hW_lip j h12)).2]]
  have hsup_lip : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ →
      |(Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r => |Z x₂ r|) -
       (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r => |Z x₁ r|)| ≤ ∫ y in x₁..x₂, SZ y := fun {x₁ x₂} h12 => by
    have hle_r : ∀ r : Fin k, abs (|Z x₂ r| - |Z x₁ r|) ≤ ∫ y in x₁..x₂, SZ y := fun r => by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ((hZ_lip r h12).trans ?_)
      exact intervalIntegral.integral_mono_on h12 ((hZ'_cont r).abs.intervalIntegrable _ _) (hSZ_cont.intervalIntegrable _ _)
        fun y _ => Finset.single_le_sum (f := fun r' : Fin k => |Z' y r'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
    rw [abs_le]; constructor
    · have h1 : (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r => |Z x₁ r|) ≤
          (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r => |Z x₂ r|) + ∫ y in x₁..x₂, SZ y :=
        Finset.sup'_le (H := ⟨⟨0, hk⟩, Finset.mem_univ _⟩) (f := fun r => |Z x₁ r|) fun r hr => by
          have := (abs_le.mp (hle_r r)).1
          have h2 : |Z x₂ r| ≤ Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r => |Z x₂ r|) := Finset.le_sup' (f := fun r => |Z x₂ r|) hr
          linarith
      linarith
    · have h1 : (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r => |Z x₂ r|) ≤
          (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r => |Z x₁ r|) + ∫ y in x₁..x₂, SZ y :=
        Finset.sup'_le (H := ⟨⟨0, hk⟩, Finset.mem_univ _⟩) (f := fun r => |Z x₂ r|) fun r hr => by
          have := (abs_le.mp (hle_r r)).2
          have h2 : |Z x₁ r| ≤ Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r => |Z x₁ r|) := Finset.le_sup' (f := fun r => |Z x₁ r|) hr
          linarith
      linarith
  have hk0 : 0 < k := by omega
  -- Assemble the 6 factors of `g0(Z x)` via `lipschitz_prod_integral_bound`: `|g0(Z x₂) - g0(Z x₁)| ≤ ∫ 8 * g1(Z y) * SZ y`
  let f1 : ℝ → ℝ := fun x => rampFun (B_max - 150 - walkMax 1 (Z x) k)
  let f2 : ℝ → ℝ := fun x => rampFun (B_box - 150 - (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ (fun r => |Z x r|))
  let f3 : ℝ → ℝ := fun x => rampFun (walkMax 1 (Z x) k - (y₀ - 1))
  let f4 : ℝ → ℝ := fun x => rampFun (driftedWalk 1 (Z x) k - walkMax 1 (Z x) k + ((m : ℝ) + 2))
  let f5 : ℝ → ℝ := fun x => Real.exp (walkMax 1 (Z x) k)
  let f6 : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (k + 1), rampFun (driftedWalk 1 (Z x) j - walkMax 1 (Z x) k + ((m : ℝ) + 2))
  let F1 : ℝ → ℝ := fun x => rampFun (B_max - 150 + 1 - walkMax 1 (Z x) k)
  let F2 : ℝ → ℝ := fun x => rampFun (B_box - 150 + 1 - (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ (fun r => |Z x r|))
  let F3 : ℝ → ℝ := fun x => rampFun (walkMax 1 (Z x) k - (y₀ - 1 - 1))
  let F4 : ℝ → ℝ := fun x => rampFun (driftedWalk 1 (Z x) k - walkMax 1 (Z x) k + ((m : ℝ) + 2 + 1))
  let F6 : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (k + 1), rampFun (driftedWalk 1 (Z x) j - walkMax 1 (Z x) k + ((m : ℝ) + 2 + 1))
  have hg0_eq : ∀ x, g0 (Z x) = f1 x * f2 x * f3 x * f4 x * f5 x * f6 x := fun x => by
    unfold g0 rampedLastExitBox; simp only [hk0, ↓reduceDIte, add_zero, sub_zero]; rfl
  have hg1_eq : ∀ x, g1 (Z x) = F1 x * F2 x * F3 x * F4 x * f5 x * F6 x := fun x => by
    unfold g1 rampedLastExitBox; simp only [hk0, ↓reduceDIte]; rfl
  have hf_cont : Continuous f1 ∧ Continuous f2 ∧ Continuous f3 ∧ Continuous f4 ∧ Continuous f5 ∧ Continuous f6 :=
    ⟨continuous_rampFun.comp (continuous_const.sub hM_cont),
      continuous_rampFun.comp (continuous_const.sub hsup_cont),
      continuous_rampFun.comp (hM_cont.sub continuous_const),
      continuous_rampFun.comp (((hW_cont k).sub hM_cont).add continuous_const),
      Real.continuous_exp.comp hM_cont,
      continuous_sum_finset (Finset.range (k + 1))
        (fun j x => rampFun (driftedWalk 1 (Z x) j - walkMax 1 (Z x) k + ((m : ℝ) + 2)))
        fun j _ => continuous_rampFun.comp (((hW_cont j).sub hM_cont).add continuous_const)⟩
  have hF_cont : Continuous F1 ∧ Continuous F2 ∧ Continuous F3 ∧ Continuous F4 ∧ Continuous F6 :=
    ⟨continuous_rampFun.comp (continuous_const.sub hM_cont),
      continuous_rampFun.comp (continuous_const.sub hsup_cont),
      continuous_rampFun.comp (hM_cont.sub continuous_const),
      continuous_rampFun.comp (((hW_cont k).sub hM_cont).add continuous_const),
      continuous_sum_finset (Finset.range (k + 1))
        (fun j x => rampFun (driftedWalk 1 (Z x) j - walkMax 1 (Z x) k + ((m : ℝ) + 2 + 1)))
        fun j _ => continuous_rampFun.comp (((hW_cont j).sub hM_cont).add continuous_const)⟩
  have hle_F : ∀ x, f1 x ≤ F1 x ∧ f2 x ≤ F2 x ∧ f3 x ≤ F3 x ∧ f4 x ≤ F4 x ∧ f6 x ≤ F6 x := fun x =>
    ⟨rampFun_mono (by linarith), rampFun_mono (by linarith), rampFun_mono (by linarith),
     rampFun_mono (by linarith), Finset.sum_le_sum fun _ _ => rampFun_mono (by linarith)⟩
  have hnn_f : ∀ x, 0 ≤ f1 x ∧ 0 ≤ f2 x ∧ 0 ≤ f3 x ∧ 0 ≤ f4 x ∧ 0 ≤ f5 x ∧ 0 ≤ f6 x := fun x =>
    ⟨rampFun_nonneg _, rampFun_nonneg _, rampFun_nonneg _, rampFun_nonneg _, (Real.exp_pos _).le, Finset.sum_nonneg fun _ _ => rampFun_nonneg _⟩
  have hnn_F : ∀ x, 0 ≤ F1 x ∧ 0 ≤ F2 x ∧ 0 ≤ F3 x ∧ 0 ≤ F4 x ∧ 0 ≤ F6 x := fun x =>
    ⟨rampFun_nonneg _, rampFun_nonneg _, rampFun_nonneg _, rampFun_nonneg _, Finset.sum_nonneg fun _ _ => rampFun_nonneg _⟩
  have hlip1 : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → |f1 x₂ - f1 x₁| ≤ ∫ y in x₁..x₂, F1 y * SZ y := fun {x₁ x₂} h12 => by
    have h := lipschitz_rampFun_comp (h := fun x => B_max - 150 - walkMax 1 (Z x) k) h12
      (continuous_const.sub hM_cont) hSZ_cont hSZ_nn
      (fun a b _ hab _ => by rw [show B_max - 150 - walkMax 1 (Z b) k - (B_max - 150 - walkMax 1 (Z a) k) = -(walkMax 1 (Z b) k - walkMax 1 (Z a) k) by ring, abs_neg]; exact hM_lip hab)
    exact h.trans_eq (intervalIntegral.integral_congr fun y _ => congrArg (· * SZ y) (congrArg rampFun (by ring)))
  have hlip2 : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → |f2 x₂ - f2 x₁| ≤ ∫ y in x₁..x₂, F2 y * SZ y := fun {x₁ x₂} h12 => by
    let supZ : ℝ → ℝ := fun x => (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ (fun r => |Z x r|)
    have h := lipschitz_rampFun_comp (h := fun x => B_box - 150 - supZ x) h12
      (continuous_const.sub hsup_cont) hSZ_cont hSZ_nn
      (fun a b _ hab _ => by rw [show B_box - 150 - supZ b - (B_box - 150 - supZ a) = -(supZ b - supZ a) by ring, abs_neg]; exact hsup_lip hab)
    exact h.trans_eq (intervalIntegral.integral_congr fun y _ => congrArg (· * SZ y) (congrArg rampFun (by ring)))
  have hlip3 : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → |f3 x₂ - f3 x₁| ≤ ∫ y in x₁..x₂, F3 y * SZ y := fun {x₁ x₂} h12 => by
    have h := lipschitz_rampFun_comp (h := fun x => walkMax 1 (Z x) k - (y₀ - 1)) h12
      (hM_cont.sub continuous_const) hSZ_cont hSZ_nn
      (fun a b _ hab _ => by rw [show walkMax 1 (Z b) k - (y₀ - 1) - (walkMax 1 (Z a) k - (y₀ - 1)) = walkMax 1 (Z b) k - walkMax 1 (Z a) k by ring]; exact hM_lip hab)
    exact h.trans_eq (intervalIntegral.integral_congr fun y _ => congrArg (· * SZ y) (congrArg rampFun (by ring)))
  have hlip4 : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → |f4 x₂ - f4 x₁| ≤ ∫ y in x₁..x₂, (2 * F4 y * SZ y) := fun {x₁ x₂} h12 => by
    have h := lipschitz_rampFun_comp (h := fun x => driftedWalk 1 (Z x) k - walkMax 1 (Z x) k + ((m : ℝ) + 2))
      (D := fun y => 2 * SZ y) h12
      (((hW_cont k).sub hM_cont).add continuous_const) (continuous_const.mul hSZ_cont)
      (fun y => mul_nonneg (by norm_num) (hSZ_nn y))
      (fun a b _ hab _ => by
        rw [show (driftedWalk 1 (Z b) k - walkMax 1 (Z b) k + ((m : ℝ) + 2)) - (driftedWalk 1 (Z a) k - walkMax 1 (Z a) k + ((m : ℝ) + 2)) =
          (driftedWalk 1 (Z b) k - driftedWalk 1 (Z a) k) - (walkMax 1 (Z b) k - walkMax 1 (Z a) k) by ring, intervalIntegral.integral_const_mul]
        exact (abs_sub _ _).trans (by linarith [hW_lip k hab, hM_lip hab]))
    exact h.trans_eq (intervalIntegral.integral_congr fun y _ => by
      dsimp only [F4]
      rw [show driftedWalk 1 (Z y) k - walkMax 1 (Z y) k + ((m : ℝ) + 2) + 1 =
        driftedWalk 1 (Z y) k - walkMax 1 (Z y) k + ((m : ℝ) + 2 + 1) by ring, mul_left_comm, ← mul_assoc])
  have hlip5 : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → |f5 x₂ - f5 x₁| ≤ ∫ y in x₁..x₂, f5 y * SZ y := fun {x₁ x₂} h12 =>
    lipschitz_exp_comp (h := fun x => walkMax 1 (Z x) k) (D := SZ) h12 hM_cont hSZ_cont hSZ_nn (fun a b _ hab _ => hM_lip hab)
  have hlip6 : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → |f6 x₂ - f6 x₁| ≤ ∫ y in x₁..x₂, (2 * F6 y * SZ y) := fun {x₁ x₂} h12 => by
    dsimp only [f6]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range (k + 1), |rampFun (driftedWalk 1 (Z x₂) j - walkMax 1 (Z x₂) k + ((m : ℝ) + 2)) -
            rampFun (driftedWalk 1 (Z x₁) j - walkMax 1 (Z x₁) k + ((m : ℝ) + 2))|
        ≤ ∑ j ∈ Finset.range (k + 1), ∫ y in x₁..x₂,
            rampFun (driftedWalk 1 (Z y) j - walkMax 1 (Z y) k + ((m : ℝ) + 2) + 1) * (2 * SZ y) :=
          Finset.sum_le_sum fun j _ => lipschitz_rampFun_comp
            (h := fun x => driftedWalk 1 (Z x) j - walkMax 1 (Z x) k + ((m : ℝ) + 2))
            (D := fun y => 2 * SZ y) h12 (((hW_cont j).sub hM_cont).add continuous_const)
            (continuous_const.mul hSZ_cont) (fun y => mul_nonneg (by norm_num) (hSZ_nn y))
            (fun a b _ hab _ => by
              rw [show (driftedWalk 1 (Z b) j - walkMax 1 (Z b) k + ((m : ℝ) + 2)) - (driftedWalk 1 (Z a) j - walkMax 1 (Z a) k + ((m : ℝ) + 2)) =
                (driftedWalk 1 (Z b) j - driftedWalk 1 (Z a) j) - (walkMax 1 (Z b) k - walkMax 1 (Z a) k) by ring, intervalIntegral.integral_const_mul]
              exact (abs_sub _ _).trans (by linarith [hW_lip j hab, hM_lip hab]))
      _ = ∫ y in x₁..x₂, (2 * F6 y * SZ y) := by
          simp_rw [intervalIntegral.integral_of_le h12]
          rw [← integral_sum_finset_rb (Finset.range (k + 1))
            (fun j y => rampFun (driftedWalk 1 (Z y) j - walkMax 1 (Z y) k + ((m : ℝ) + 2) + 1) * (2 * SZ y))
            fun j _ => ((continuous_rampFun.comp ((((hW_cont j).sub hM_cont).add continuous_const).add continuous_const)).mul
              (continuous_const.mul hSZ_cont)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
          rw [show 2 * F6 y * SZ y = F6 y * (2 * SZ y) by ring]
          dsimp only [F6]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by
            rw [show driftedWalk 1 (Z y) j - walkMax 1 (Z y) k + ((m : ℝ) + 2) + 1 =
              driftedWalk 1 (Z y) j - walkMax 1 (Z y) k + ((m : ℝ) + 2 + 1) by ring]
  -- Chain `lip_prod6_rb` across the 6 factors of `g0(Z x)` (zero `whnf`!)
  have hg0_lip : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → |g0 (Z x₂) - g0 (Z x₁)| ≤ ∫ y in x₁..x₂, (8 * g1 (Z y) * SZ y) := fun {x₁ x₂} h12 => by
    have hall := lip_prod6_rb (c1 := 1) (c2 := 1) (c3 := 1) (c4 := 2) (c5 := 1) (c6 := 2)
      (f1 := f1) (f2 := f2) (f3 := f3) (f4 := f4) (f5 := f5) (f6 := f6)
      (F1 := F1) (F2 := F2) (F3 := F3) (F4 := F4) (F5 := f5) (F6 := F6) (D := SZ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hf_cont.1 hf_cont.2.1 hf_cont.2.2.1 hf_cont.2.2.2.1 hf_cont.2.2.2.2.1 hf_cont.2.2.2.2.2
      hF_cont.1 hF_cont.2.1 hF_cont.2.2.1 hF_cont.2.2.2.1 hf_cont.2.2.2.2.1 hF_cont.2.2.2.2 hSZ_cont
      (fun y => (hnn_f y).1) (fun y => (hnn_f y).2.1) (fun y => (hnn_f y).2.2.1)
      (fun y => (hnn_f y).2.2.2.1) (fun y => (hnn_f y).2.2.2.2.1) (fun y => (hnn_f y).2.2.2.2.2)
      (fun y => (hnn_F y).1) (fun y => (hnn_F y).2.1) (fun y => (hnn_F y).2.2.1)
      (fun y => (hnn_F y).2.2.2.1) (fun y => (hnn_f y).2.2.2.2.1) (fun y => (hnn_F y).2.2.2.2) hSZ_nn
      (fun y => (hle_F y).1) (fun y => (hle_F y).2.1) (fun y => (hle_F y).2.2.1)
      (fun y => (hle_F y).2.2.2.1) (fun _ => le_rfl) (fun y => (hle_F y).2.2.2.2)
      (fun h => (hlip1 h).trans_eq (intervalIntegral.integral_congr fun y _ => by rw [one_mul]))
      (fun h => (hlip2 h).trans_eq (intervalIntegral.integral_congr fun y _ => by rw [one_mul]))
      (fun h => (hlip3 h).trans_eq (intervalIntegral.integral_congr fun y _ => by rw [one_mul]))
      (fun h => hlip4 h)
      (fun h => (hlip5 h).trans_eq (intervalIntegral.integral_congr fun y _ => by rw [one_mul]))
      (fun h => hlip6 h) h12
    rw [hg0_eq x₂, hg0_eq x₁]
    exact hall.trans_eq (intervalIntegral.integral_congr fun y _ => by
      rw [hg1_eq y, show (1 + 1 + 1 + 2 + 1 + 2 : ℝ) = 8 by norm_num])
  have hg0_cont : Continuous (fun x => g0 (Z x)) := by
    simp_rw [hg0_eq]; exact ((((hf_cont.1.mul hf_cont.2.1).mul hf_cont.2.2.1).mul hf_cont.2.2.2.1).mul hf_cont.2.2.2.2.1).mul hf_cont.2.2.2.2.2
  have hg1_cont : Continuous (fun x => g1 (Z x)) := by
    simp_rw [hg1_eq]; exact ((((hF_cont.1.mul hF_cont.2.1).mul hF_cont.2.2.1).mul hF_cont.2.2.2.1).mul hf_cont.2.2.2.2.1).mul hF_cont.2.2.2.2
  exact ⟨hg0_cont, hg1_cont, fun h12 => hg0_lip h12⟩

theorem rampedLastExitBox_lipschitz_sobolev {k m : ℕ} (hk : 1 ≤ k) {y₀ B_box B_max u δ t : ℝ}
    (hδ : 0 < δ) (ht : t ∈ Set.Icc u (u + δ))
    {A A' : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (A' x) x) (hA'_cont : Continuous A')
    {Z Z' : ℝ → Fin k → ℝ} (hZ : ∀ (r : Fin k) (x : ℝ), HasDerivAt (fun s => Z s r) (Z' x r) x)
    (hZ'_cont : ∀ r : Fin k, Continuous (fun x => Z' x r)) :
    let g0 : (Fin k → ℝ) → ℝ := rampedLastExitBox k m y₀ B_box B_max 0
    let g1 : (Fin k → ℝ) → ℝ := rampedLastExitBox k m y₀ B_box B_max 1
    let SZ : ℝ → ℝ := fun x => ∑ r : Fin k, |Z' x r|
    (A t * g0 (Z t)) ^ 2 ≤
      (1 / δ) * ∫ x in u..(u + δ),
        (3 * (A x) ^ 2 + 2 * (δ * A' x) ^ 2 + 200 * (A x) ^ 2 * (δ * SZ x) ^ 2) * (g1 (Z x)) ^ 2 := by
  intro g0 g1 SZ
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  have hSZ_cont : Continuous SZ := continuous_sum_finset _ _ fun r _ => (hZ'_cont r).abs
  have hSZ_nn : ∀ x, 0 ≤ SZ x := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨hg0_cont, hg1_cont, hg0_lip⟩ := rampedLastExitBox_lip_and_cont hk y₀ B_box B_max hZ hZ'_cont
  have hAg_lip : ∀ x₁ x₂ : ℝ, u ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ u + δ →
      |A x₂ * g0 (Z x₂) - A x₁ * g0 (Z x₁)| ≤ ∫ y in x₁..x₂, ((|A y| * (8 * g1 (Z y) * SZ y)) + (g1 (Z y) * |A' y|)) := fun x₁ x₂ _ h12 _ => by
    refine (lipschitz_prod_integral_bound h12 hA_cont hg0_cont hA'_cont.abs ((continuous_const.mul hg1_cont).mul hSZ_cont)
      (fun _ => abs_nonneg _) (fun y => mul_nonneg (mul_nonneg (by norm_num) (rampedLastExitBox_nonneg _ _ _ _ _ _ _)) (hSZ_nn y))
      (fun a b _ hab _ => by rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hA y) (hA'_cont.intervalIntegrable _ _)]; exact intervalIntegral.abs_integral_le_integral_abs hab)
      (fun _ _ _ hab _ => hg0_lip hab)).trans ?_
    refine intervalIntegral.integral_mono_on h12
      (((hA_cont.abs.mul ((continuous_const.mul hg1_cont).mul hSZ_cont)).add (hg0_cont.abs.mul hA'_cont.abs)).intervalIntegrable _ _)
      (((hA_cont.abs.mul ((continuous_const.mul hg1_cont).mul hSZ_cont)).add (hg1_cont.mul hA'_cont.abs)).intervalIntegrable _ _)
      fun y _ => by
        rw [abs_of_nonneg (rampedLastExitBox_nonneg _ _ _ _ _ _ _)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (rampedLastExitBox_mono_slack zero_le_one (Z y)) (abs_nonneg _))
  have hsob := lipschitz_1d_sobolev hδ ht (hA_cont.mul hg0_cont)
    ((hA_cont.abs.mul ((continuous_const.mul hg1_cont).mul hSZ_cont)).add (hg1_cont.mul hA'_cont.abs))
    (fun y => add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (rampedLastExitBox_nonneg _ _ _ _ _ _ _)) (hSZ_nn y)))
      (mul_nonneg (rampedLastExitBox_nonneg _ _ _ _ _ _ _) (abs_nonneg _))) hAg_lip
  dsimp only [Pi.mul_apply, Pi.add_apply] at hsob
  have hpt_am : ∀ x : ℝ, (1 / δ) * (A x * g0 (Z x)) ^ 2 +
        2 * (|A x * g0 (Z x)| * (|A x| * (8 * g1 (Z x) * SZ x) + g1 (Z x) * |A' x|)) ≤
      (1 / δ) * ((3 * (A x) ^ 2 + 2 * (δ * A' x) ^ 2 + 200 * (A x) ^ 2 * (δ * SZ x) ^ 2) * (g1 (Z x)) ^ 2) := fun x => by
    have hg01 : g0 (Z x) ≤ g1 (Z x) := rampedLastExitBox_mono_slack zero_le_one (Z x)
    have hg0_nn : 0 ≤ g0 (Z x) := rampedLastExitBox_nonneg _ _ _ _ _ _ _
    have hg1_nn : 0 ≤ g1 (Z x) := rampedLastExitBox_nonneg _ _ _ _ _ _ _
    have hsq01 : (g0 (Z x)) ^ 2 ≤ (g1 (Z x)) ^ 2 := pow_le_pow_left₀ hg0_nn hg01 2
    rw [abs_mul, abs_of_nonneg hg0_nn]
    have hterm1 : 2 * (|A x| * g0 (Z x) * (|A x| * (8 * g1 (Z x) * SZ x))) ≤
        (1 / δ) * ((A x) ^ 2 + 64 * (A x) ^ 2 * (δ * SZ x) ^ 2) * (g1 (Z x)) ^ 2 := by
      have h1 : 2 * (|A x| * g0 (Z x) * (|A x| * (8 * g1 (Z x) * SZ x))) ≤
          (1 / δ) * (2 * ((A x) ^ 2 * (g1 (Z x)) ^ 2) * (8 * (δ * SZ x))) := by
        have hrew : (1 / δ) * (2 * ((A x) ^ 2 * (g1 (Z x)) ^ 2) * (8 * (δ * SZ x))) =
            16 * (A x) ^ 2 * (g1 (Z x)) ^ 2 * SZ x := by field_simp [hδ.ne']; ring
        rw [hrew]
        have hsqA : |A x| * |A x| = (A x) ^ 2 := by rw [← sq, sq_abs]
        have hrew2 : 2 * (|A x| * g0 (Z x) * (|A x| * (8 * g1 (Z x) * SZ x))) =
            16 * (A x) ^ 2 * (g0 (Z x) * g1 (Z x)) * SZ x := by
          calc 2 * (|A x| * g0 (Z x) * (|A x| * (8 * g1 (Z x) * SZ x)))
              = 16 * (|A x| * |A x|) * (g0 (Z x) * g1 (Z x)) * SZ x := by ring
            _ = _ := by rw [hsqA]
        rw [hrew2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) (hSZ_nn x)
      have ham : 2 * (8 * (δ * SZ x)) ≤ 1 + 64 * (δ * SZ x) ^ 2 := by nlinarith [sq_nonneg (1 - 8 * (δ * SZ x))]
      calc _ ≤ (1 / δ) * (2 * ((A x) ^ 2 * (g1 (Z x)) ^ 2) * (8 * (δ * SZ x))) := h1
        _ = (1 / δ) * ((A x) ^ 2 * (g1 (Z x)) ^ 2 * (2 * (8 * (δ * SZ x)))) := by ring
        _ ≤ (1 / δ) * ((A x) ^ 2 * (g1 (Z x)) ^ 2 * (1 + 64 * (δ * SZ x) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ham (by positivity)) (by positivity)
        _ = _ := by ring
    have hterm2 : 2 * (|A x| * g0 (Z x) * (g1 (Z x) * |A' x|)) ≤
        (1 / δ) * ((A x) ^ 2 + (δ * A' x) ^ 2) * (g1 (Z x)) ^ 2 := by
      have h1 : 2 * (|A x| * g0 (Z x) * (g1 (Z x) * |A' x|)) ≤
          (1 / δ) * (2 * |A x| * |δ * A' x|) * (g1 (Z x)) ^ 2 := by
        have hrew : (1 / δ) * (2 * |A x| * |δ * A' x|) * (g1 (Z x)) ^ 2 = 2 * |A x| * |A' x| * (g1 (Z x)) ^ 2 := by
          rw [abs_mul, abs_of_pos hδ]; field_simp [hδ.ne']
        rw [hrew]
        have hrew2 : 2 * (|A x| * g0 (Z x) * (g1 (Z x) * |A' x|)) = 2 * |A x| * |A' x| * (g0 (Z x) * g1 (Z x)) := by ring
        rw [hrew2]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have ham : 2 * |A x| * |δ * A' x| ≤ (A x) ^ 2 + (δ * A' x) ^ 2 := by
        have h2 := two_mul_le_add_sq |A x| |δ * A' x|; rw [sq_abs, sq_abs] at h2; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ham (by positivity)) (sq_nonneg _))
    have hterm0 : (1 / δ) * (A x * g0 (Z x)) ^ 2 ≤ (1 / δ) * (A x) ^ 2 * (g1 (Z x)) ^ 2 := by
      rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hsq01 (by positivity)
    have hmul_dist : 2 * (|A x| * g0 (Z x) * (|A x| * (8 * g1 (Z x) * SZ x) + g1 (Z x) * |A' x|)) =
        2 * (|A x| * g0 (Z x) * (|A x| * (8 * g1 (Z x) * SZ x))) + 2 * (|A x| * g0 (Z x) * (g1 (Z x) * |A' x|)) := by ring
    rw [hmul_dist]
    have hnn_extra : 0 ≤ (1 / δ) * ((δ * A' x) ^ 2 + 136 * (A x) ^ 2 * (δ * SZ x) ^ 2) * (g1 (Z x)) ^ 2 := by positivity
    linarith
  have hcomb : (1 / δ) * (∫ x in u..(u + δ), (A x * g0 (Z x)) ^ 2) +
        2 * ∫ y in u..(u + δ), |A y * g0 (Z y)| * (|A y| * (8 * g1 (Z y) * SZ y) + g1 (Z y) * |A' y|) =
      ∫ x in u..(u + δ), ((1 / δ) * (A x * g0 (Z x)) ^ 2 +
        2 * (|A x * g0 (Z x)| * (|A x| * (8 * g1 (Z x) * SZ x) + g1 (Z x) * |A' x|))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        (f := fun x => (1 / δ) * (A x * g0 (Z x)) ^ 2)
        (g := fun x => 2 * (|A x * g0 (Z x)| * (|A x| * (8 * g1 (Z x) * SZ x) + g1 (Z x) * |A' x|)))
        (((continuous_const.mul ((hA_cont.mul hg0_cont).pow 2))).intervalIntegrable _ _)
        ((continuous_const.mul ((hA_cont.mul hg0_cont).abs.mul
          ((hA_cont.abs.mul ((continuous_const.mul hg1_cont).mul hSZ_cont)).add (hg1_cont.mul hA'_cont.abs)))).intervalIntegrable _ _)]
  refine hsob.trans ?_
  rw [hcomb, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by linarith)
    (((continuous_const.mul ((hA_cont.mul hg0_cont).pow 2)).add (continuous_const.mul ((hA_cont.mul hg0_cont).abs.mul
      ((hA_cont.abs.mul ((continuous_const.mul hg1_cont).mul hSZ_cont)).add (hg1_cont.mul hA'_cont.abs))))).intervalIntegrable _ _)
    ((continuous_const.mul ((((continuous_const.mul (hA_cont.pow 2)).add (continuous_const.mul ((continuous_const.mul hA'_cont).pow 2))).add
      ((continuous_const.mul (hA_cont.pow 2)).mul ((continuous_const.mul hSZ_cont).pow 2))).mul (hg1_cont.pow 2))).intervalIntegrable _ _)
    fun x _ => hpt_am x

/-! ## 3. Kolmogorov Smoothing Domination & Marginalization -/

/-- **Kolmogorov Smoothing Domination (`rampedLastExitBox_sq_le_gaussianSmoothed`):**
For EVERY `z : Fin k → ℝ` (`1 ≤ k`) and `σ : ℝ` with `(k : ℝ) * σ ^ 2 ≤ 100`,
`(rampedLastExitBox k m y₀ B_box B_max 1 z)² ≤ 2 * exp 80 * gaussianSmoothed σ (lastExitHatBox k k m y₀ B_box B_max) z`. -/
theorem rampedLastExitBox_sq_le_gaussianSmoothed {k m : ℕ} {σ : ℝ} (hk : 1 ≤ k)
    (hkσ : (k : ℝ) * σ ^ 2 ≤ 100) {y₀ B_box B_max : ℝ}
    (hB_box : 0 < B_box) (z : Fin k → ℝ) :
    (rampedLastExitBox k m y₀ B_box B_max 1 z) ^ 2 ≤
      2 * Real.exp 80 *
        gaussianSmoothed σ (lastExitHatBox k k m y₀ B_box B_max) z := by
  set μ : Measure (Fin k → ℝ) := prodGaussMeasure (fun _ : Fin k => ⟨σ ^ 2, sq_nonneg σ⟩)
  have : IsProbabilityMeasure μ := instIsProbProdGauss_rb _
  have hbox_int : Integrable (fun η : Fin k → ℝ => lastExitHatBox k k m y₀ B_box B_max (z + η)) μ := by
    refine Integrable.of_bound
      ((by
        have h1 := (lastExitHatBox_integrable_and_L1 (K := k) (k := k) (m := m) (y₀ := y₀) (B_max := B_max) hB_box).1
        -- `lastExitHatBox` is measurable!
        unfold lastExitHatBox
        have hc' : {u : Fin k → ℝ | (∀ r : Fin k, |u r| ≤ B_box) ∧ walkMax 1 u k ≤ B_max} =
            (⋂ r ∈ (Finset.univ : Finset (Fin k)), {u : Fin k → ℝ | |u r| ≤ B_box}) ∩
            {u : Fin k → ℝ | walkMax 1 u k ≤ B_max} := by ext u; simp
        have hc : MeasurableSet ((⋂ r ∈ (Finset.univ : Finset (Fin k)), {u : Fin k → ℝ | |u r| ≤ B_box}) ∩
            {u : Fin k → ℝ | walkMax 1 u k ≤ B_max}) :=
          (Finset.measurableSet_biInter Finset.univ fun r _ => measurableSet_le (measurable_pi_apply r).abs measurable_const).inter
            (measurableSet_le (measurable_walkMax 1 k) measurable_const)
        exact (Measurable.ite (hc'.symm ▸ hc) (measurable_lastExitHat k k m y₀) measurable_const).comp (measurable_const.add measurable_id)
        : Measurable _).aestronglyMeasurable)
      (Real.exp (2 * B_max) * ((k + 1 : ℕ) : ℝ) ^ 2)
      (Filter.Eventually.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_of_nonneg (lastExitHatBox_nonneg _ _ _ _ _ _ _)]
        unfold lastExitHatBox; split_ifs with h
        · unfold lastExitHat; dsimp only; split_ifs with h2
          · have hcard : (((Finset.range (k + 1)).filter
                (fun j => walkMax 1 (z + η) k - ((m : ℝ) + 83) ≤ driftedWalk 1 (z + η) j)).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
              exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (k + 1))
            exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [h.2])) (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (sq_nonneg _) (Real.exp_pos _).le
          · positivity
        · positivity)
  refine gaussianSmoothed_lower_of_sup_walk_shift hk hkσ (Real.exp_pos 80) (sq_nonneg _) z
    (fun _ => lastExitHatBox_nonneg _ _ _ _ _ _ _) hbox_int fun η hη => ?_
  by_cases hpos : 0 < rampedLastExitBox k m y₀ B_box B_max 1 z
  · -- All 4 ramps are strictly positive, giving strict slack on box, `M_k`, `W_k`, and every `j ≤ k`!
    have hk0 : 0 < k := by omega
    unfold rampedLastExitBox at hpos ⊢; simp only [hk0, ↓reduceDIte] at hpos ⊢
    have hM_lt : walkMax 1 z k < B_max - 149 := by
      by_contra hge; push Not at hge
      rw [rampFun_eq_zero (x := B_max - 150 + 1 - walkMax 1 z k) (by linarith)] at hpos; simp at hpos
    have hsup_lt : (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ (fun r => |z r|) < B_box - 149 := by
      by_contra hge; push Not at hge
      rw [rampFun_eq_zero (x := B_box - 150 + 1 - (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ (fun r => |z r|)) (by linarith)] at hpos; simp at hpos
    have hM_gt : y₀ - 2 < walkMax 1 z k := by
      by_contra hle; push Not at hle
      rw [rampFun_eq_zero (x := walkMax 1 z k - (y₀ - 1 - 1)) (by linarith)] at hpos; simp at hpos
    have hWk_gt : walkMax 1 z k - ((m : ℝ) + 3) < driftedWalk 1 z k := by
      by_contra hle; push Not at hle
      rw [rampFun_eq_zero (x := driftedWalk 1 z k - walkMax 1 z k + ((m : ℝ) + 2 + 1)) (by linarith)] at hpos; simp at hpos
    have hW_shift : ∀ j ∈ Finset.range (k + 1), |driftedWalk 1 (z + η) j - driftedWalk 1 z j| ≤ 40 := fun j hj => by
      have heq : driftedWalk 1 (z + η) j - driftedWalk 1 z j = walkSum η j := by
        unfold driftedWalk walkSum; rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
      rw [heq]; exact hη j hj
    have hM_shift : |walkMax 1 (z + η) k - walkMax 1 z k| ≤ 40 := by
      unfold walkMax; rw [abs_le]; constructor
      · have h1 : (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ (fun j => driftedWalk 1 z j) ≤
            (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ (fun j => driftedWalk 1 (z + η) j) + 40 :=
          Finset.sup'_le (H := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩)
            (f := fun j => driftedWalk 1 z j) fun j hj => by
              have := (abs_le.mp (hW_shift j hj)).1
              have h2 : driftedWalk 1 (z + η) j ≤ (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ (fun j => driftedWalk 1 (z + η) j) :=
                Finset.le_sup' (f := fun j => driftedWalk 1 (z + η) j) hj
              linarith
        linarith
      · have h1 : (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ (fun j => driftedWalk 1 (z + η) j) ≤
            (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ (fun j => driftedWalk 1 z j) + 40 :=
          Finset.sup'_le (H := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩)
            (f := fun j => driftedWalk 1 (z + η) j) fun j hj => by
              have := (abs_le.mp (hW_shift j hj)).2
              have h2 : driftedWalk 1 z j ≤ (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ (fun j => driftedWalk 1 z j) :=
                Finset.le_sup' (f := fun j => driftedWalk 1 z j) hj
              linarith
        linarith
    have hη_r : ∀ r : Fin k, |η r| ≤ 80 := fun r => by
      have heq : η r = walkSum η (r.1 + 1) - walkSum η r.1 := by
        unfold walkSum; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'
          have hne : r'.1 ≠ r.1 := fun h => hr' (Fin.ext h)
          by_cases h1 : r'.1 < r.1 <;> (have : r'.1 < r.1 + 1 ↔ r'.1 < r.1 := by omega) <;> simp [h1, this]
        · simp
      rw [heq]; exact (abs_sub _ _).trans (by linarith [hη (r.1 + 1) (Finset.mem_range.mpr (by omega)), hη r.1 (Finset.mem_range.mpr (by omega))])
    have hbox_ok : (∀ r : Fin k, |(z + η) r| ≤ B_box) ∧ walkMax 1 (z + η) k ≤ B_max := by
      refine ⟨fun r => ?_, by linarith [(abs_le.mp hM_shift).2]⟩
      have hzr : |z r| ≤ (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r => |z r|) :=
        Finset.le_sup' (f := fun r => |z r|) (Finset.mem_univ r)
      calc |(z + η) r| ≤ |z r| + |η r| := abs_add_le _ _
        _ ≤ B_box := by linarith [hη_r r]
    have hcond_ok : y₀ - 42 ≤ walkMax 1 (z + η) k ∧ walkMax 1 (z + η) k - ((m : ℝ) + 83) ≤ driftedWalk 1 (z + η) k :=
      ⟨by linarith [(abs_le.mp hM_shift).1],
       by linarith [(abs_le.mp hM_shift).2, (abs_le.mp (hW_shift k (Finset.mem_range.mpr (Nat.lt_succ_self k)))).1]⟩
    have hocc_le : (∑ j ∈ Finset.range (k + 1), rampFun (driftedWalk 1 z j - walkMax 1 z k + ((m : ℝ) + 2 + 1))) ≤
        (((Finset.range (k + 1)).filter (fun j => walkMax 1 (z + η) k - ((m : ℝ) + 83) ≤ driftedWalk 1 (z + η) j)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases hgood : walkMax 1 (z + η) k - ((m : ℝ) + 83) ≤ driftedWalk 1 (z + η) j
      · simp only [hgood, ↓reduceIte]; exact rampFun_le_one _
      · simp only [hgood, ↓reduceIte]
        have hlt : driftedWalk 1 z j - walkMax 1 z k + ((m : ℝ) + 2 + 1) ≤ 0 := by
          linarith [(abs_le.mp hM_shift).2, (abs_le.mp (hW_shift j hj)).1]
        rw [rampFun_eq_zero hlt]
    have h4ramps : rampFun (B_max - 150 + 1 - walkMax 1 z k) *
        rampFun (B_box - 150 + 1 - Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun r => |z r|) *
        rampFun (walkMax 1 z k - (y₀ - 1 - 1)) *
        rampFun (driftedWalk 1 z k - walkMax 1 z k + ((m : ℝ) + 2 + 1)) ≤ 1 := by
      have h1 := rampFun_le_one (B_max - 150 + 1 - walkMax 1 z k)
      have h2 := rampFun_le_one (B_box - 150 + 1 - Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun r => |z r|)
      have h3 := rampFun_le_one (walkMax 1 z k - (y₀ - 1 - 1))
      have h4 := rampFun_le_one (driftedWalk 1 z k - walkMax 1 z k + ((m : ℝ) + 2 + 1))
      nlinarith [mul_nonneg (rampFun_nonneg (B_max - 150 + 1 - walkMax 1 z k)) (rampFun_nonneg (B_box - 150 + 1 - Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun r => |z r|)),
        mul_le_of_le_one_left (rampFun_nonneg (B_box - 150 + 1 - Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun r => |z r|)) h1,
        mul_le_of_le_one_left (rampFun_nonneg (driftedWalk 1 z k - walkMax 1 z k + ((m : ℝ) + 2 + 1))) h3]
    unfold lastExitHatBox; rw [ite_eq_left_of_eq_true _ _ (eq_true hbox_ok)]
    unfold lastExitHat; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_ok)]
    have hexp_le : (Real.exp (walkMax 1 z k)) ^ 2 ≤ Real.exp 80 * Real.exp (2 * walkMax 1 (z + η) k) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by push_cast; linarith [(abs_le.mp hM_shift).1])
    have hprod_le : (rampFun (B_max - 150 + 1 - walkMax 1 z k) *
        rampFun (B_box - 150 + 1 - Finset.univ.sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ fun r => |z r|) *
        rampFun (walkMax 1 z k - (y₀ - 1 - 1)) *
        rampFun (driftedWalk 1 z k - walkMax 1 z k + ((m : ℝ) + 2 + 1))) *
        Real.exp (walkMax 1 z k) * ∑ j ∈ Finset.range (k + 1), rampFun (driftedWalk 1 z j - walkMax 1 z k + ((m : ℝ) + 2 + 1)) ≤
        Real.exp (walkMax 1 z k) * (((Finset.range (k + 1)).filter (fun j => walkMax 1 (z + η) k - ((m : ℝ) + 83) ≤ driftedWalk 1 (z + η) j)).card : ℝ) :=
      mul_le_mul (mul_le_of_le_one_left (Real.exp_pos _).le h4ramps) hocc_le (Finset.sum_nonneg fun _ _ => rampFun_nonneg _) (Real.exp_pos _).le
    have hnn_lhs : 0 ≤ (rampFun (B_max - 150 + 1 - walkMax 1 z k) *
        rampFun (B_box - 150 + 1 - Finset.univ.sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ fun r => |z r|) *
        rampFun (walkMax 1 z k - (y₀ - 1 - 1)) *
        rampFun (driftedWalk 1 z k - walkMax 1 z k + ((m : ℝ) + 2 + 1))) *
        Real.exp (walkMax 1 z k) * ∑ j ∈ Finset.range (k + 1), rampFun (driftedWalk 1 z j - walkMax 1 z k + ((m : ℝ) + 2 + 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (rampFun_nonneg _) (rampFun_nonneg _))
        (rampFun_nonneg _)) (rampFun_nonneg _)) (Real.exp_pos _).le) (Finset.sum_nonneg fun _ _ => rampFun_nonneg _)
    calc _ ≤ (Real.exp (walkMax 1 z k) * (((Finset.range (k + 1)).filter _).card : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hnn_lhs hprod_le 2
      _ = (Real.exp (walkMax 1 z k)) ^ 2 * (((Finset.range (k + 1)).filter _).card : ℝ) ^ 2 := mul_pow _ _ 2
      _ ≤ (Real.exp 80 * Real.exp (2 * walkMax 1 (z + η) k)) * (((Finset.range (k + 1)).filter _).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
      _ = _ := by ring
  · have hz0 : rampedLastExitBox k m y₀ B_box B_max 1 z = 0 := le_antisymm (not_lt.mp hpos) (rampedLastExitBox_nonneg _ _ _ _ _ _ _)
    rw [hz0, zero_pow two_ne_zero]; exact mul_nonneg (Real.exp_pos _).le (lastExitHatBox_nonneg _ _ _ _ _ _ _)

/-- **Exact Marginalization Identity (`lastExitHat_marginal_eq`):**
`∫ z : Fin k → ℝ, lastExitHat k k m y₀ z ∂(stdWalkMeasure k) = ∫ z : Fin K → ℝ, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)`. -/
theorem lastExitHat_marginal_eq {K k m : ℕ} (hkK : k ≤ K) (y₀ : ℝ) :
    ∫ z : Fin k → ℝ, lastExitHat k k m y₀ z ∂(stdWalkMeasure k) =
      ∫ z : Fin K → ℝ, lastExitHat K k m y₀ z ∂(stdWalkMeasure K) := by
  have hmp := stdWalkMeasure_split_mp hkK
  rw [← hmp.integral_comp (splitMeasEquiv hkK).measurableEmbedding]
  have heq : (fun p : (Fin k → ℝ) × (Fin (K - k) → ℝ) => lastExitHat K k m y₀ (splitMeasEquiv hkK p)) =
      fun p => lastExitHat k k m y₀ p.1 * (1 : ℝ) := by
    ext ⟨z₁, z₂⟩; rw [mul_one]; unfold lastExitHat
    have hW : ∀ j ∈ Finset.range (k + 1), driftedWalk 1 (splitMeasEquiv hkK (z₁, z₂)) j = driftedWalk 1 z₁ j := fun j hj => by
      unfold driftedWalk; rw [walkSum_split_le hkK z₁ z₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hM : walkMax 1 (splitMeasEquiv hkK (z₁, z₂)) k = walkMax 1 z₁ k := by
      unfold walkMax; exact Finset.sup'_congr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ rfl hW
    simp only [hM, hW k (Finset.mem_range.mpr (Nat.lt_succ_self k))]
    have hfilt : (Finset.range (k + 1)).filter (fun j => walkMax 1 z₁ k - ((m : ℝ) + 83) ≤ driftedWalk 1 (splitMeasEquiv hkK (z₁, z₂)) j) =
        (Finset.range (k + 1)).filter (fun j => walkMax 1 z₁ k - ((m : ℝ) + 83) ≤ driftedWalk 1 z₁ j) :=
      Finset.filter_congr fun j hj => by rw [hW j hj]
    rw [hfilt]
  rw [heq, MeasureTheory.integral_prod_mul (f := fun z₁ => lastExitHat k k m y₀ z₁) (g := fun _ => (1 : ℝ))]; simp

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `RampedBallotWeight`: exercises `rampedLastExitBox_sq_le_gaussianSmoothed`
at `k = 1, m = 0, y₀ = 1, B_box = 10, B_max = 10, z = 0`. -/
example :
    (rampedLastExitBox 1 0 1 10 10 1 (fun _ => 0)) ^ 2 ≤
      2 * Real.exp 80 *
        gaussianSmoothed 10 (lastExitHatBox 1 1 0 1 10 10) (fun _ => 0) :=
  rampedLastExitBox_sq_le_gaussianSmoothed (σ := 10) le_rfl (by norm_num) (by norm_num) (fun _ => 0)

end BallotBessel.OmniSqrt2
