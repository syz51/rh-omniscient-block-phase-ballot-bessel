/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.Defs
import MultiscaleBulk.Bulk.CCMKernels
import HardGapBarrier1.HadamardBFH.T2A_BFHLemma21Part1
import FormalMath.Zeta23.GammaFacts.StirlingVert

/-!
# Paper B2-5 Multi-Scale Bulk — Weil Explicit Formula Analytic Helpers (`CCMWeilHelpers`)

Compact reusable analytic bounds supporting `CCMShortInterval`:
1. `prime_sum_compact_le`: `‖∑'_n (Λ(n)/√n) (k(log n) + k(-log n))‖ ≤ 2 M L e^L` for `supp k ⊆ [-L, L]`.
2. `mu_near_bound`: Stirling approximation `|Zeta23.mu τ - (2π)⁻¹ L_T T| ≤ C_mu` on `[T/4, 6T]`.
3. `integral_tail_inv_sq_le`: `∫_{|r - t₀| > t₀ / 2} (r - t₀)⁻² (A + B √|r|) dr ≤ 4 A / t₀ + 12 B / √t₀`.
4. `integrable_inv_add_sq_mul_sqrt_abs`: integrability of `(1 + (t - r)²)⁻¹ (1 + √|r|)`.
5. `continuous_ccG_of_pos`: continuity of `v ↦ ccG a b L v` for `0 < L` via `paperFT_ccK0_mod`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open HardGapBarrier1.HadamardBFH

attribute [-instance] LieAlgebra.ofAssociativeAlgebra

namespace MultiscaleBulk.Bulk

noncomputable section

/-- Prime sum bound for any `k` supported in `[-L, L]` with `‖k u‖ ≤ M`:
`‖∑'_n (Λ(n)/√n) (k(log n) + k(-log n))‖ ≤ 2 M L e^L`. -/
lemma prime_sum_compact_le {L M : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) {k : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, L < |u| → k u = 0) (hbd : ∀ u : ℝ, ‖k u‖ ≤ M) :
    ‖∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (k (Real.log n) + k (-Real.log n))‖ ≤ 2 * M * L * Real.exp L := by
  let S : Finset ℕ := Finset.Icc 2 ⌊Real.exp L⌋₊
  have hzero : ∀ n : ℕ, n ∉ S →
      ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (k (Real.log n) + k (-Real.log n)) = 0 := by
    intro n hn
    by_cases hn2 : n < 2
    · interval_cases n
      · simp
      · simp [ArithmeticFunction.vonMangoldt_apply_one]
    · push Not at hn2
      have hgt : ⌊Real.exp L⌋₊ < n := by
        by_contra hle; push Not at hle
        exact hn (Finset.mem_Icc.mpr ⟨hn2, hle⟩)
      have hreal : Real.exp L < (n : ℝ) := Nat.lt_of_floor_lt hgt
      have hlog : L < Real.log (n : ℝ) := by
        rw [← Real.log_exp L]; exact Real.log_lt_log (Real.exp_pos L) hreal
      have habs : L < |Real.log (n : ℝ)| := lt_of_lt_of_le hlog (le_abs_self _)
      have habs_neg : L < |-Real.log (n : ℝ)| := by rwa [abs_neg]
      rw [hsupp _ habs, hsupp _ habs_neg, add_zero, mul_zero]
  rw [tsum_eq_sum hzero]
  calc ‖∑ n ∈ S, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
          (k (Real.log n) + k (-Real.log n))‖
      ≤ ∑ n ∈ S, ‖((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
          (k (Real.log n) + k (-Real.log n))‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, (2 * M * L) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hn2, hn_le⟩ := Finset.mem_Icc.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn_r : (n : ℝ) ≤ Real.exp L := le_trans (by exact_mod_cast hn_le) (Nat.floor_le (Real.exp_pos L).le)
        have hlog_le : Real.log (n : ℝ) ≤ L := by
          rw [← Real.log_exp L]; exact Real.log_le_log hn_pos hn_r
        have hΛ_nn : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
        have hΛ_le : (Λ n : ℝ) ≤ L := (ArithmeticFunction.vonMangoldt_le_log).trans hlog_le
        have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt zero_le_one hn_pos.le]; exact_mod_cast (by omega : 1 ≤ n)
        have hdiv : (Λ n : ℝ) / Real.sqrt (n : ℝ) ≤ L :=
          (div_le_self hΛ_nn hsqrt_ge1).trans hΛ_le
        have hk2 : ‖k (Real.log n) + k (-Real.log n)‖ ≤ 2 * M :=
          (norm_add_le _ _).trans (by linarith [hbd (Real.log n), hbd (-Real.log n)])
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hΛ_nn (Real.sqrt_nonneg _))]
        calc (Λ n : ℝ) / Real.sqrt (n : ℝ) * ‖k (Real.log n) + k (-Real.log n)‖
            ≤ L * (2 * M) := mul_le_mul hdiv hk2 (norm_nonneg _) (by linarith)
          _ = 2 * M * L := by ring
    _ = (S.card : ℝ) * (2 * M * L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp L * (2 * M * L) := by
        have hcard : (S.card : ℝ) ≤ Real.exp L := by
          have hc : S.card ≤ ⌊Real.exp L⌋₊ := by
            dsimp only [S]; rw [Nat.card_Icc]; omega
          exact le_trans (by exact_mod_cast hc) (Nat.floor_le (Real.exp_pos L).le)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * M * L * Real.exp L := by ring

/-- Near-height Stirling approximation of `Zeta23.mu τ` on `[T/4, 6T]`. -/
lemma mu_near_bound :
    ∃ C_mu : ℝ, 0 < C_mu ∧ ∀ {T τ : ℝ}, 100 ≤ T → T / 4 ≤ τ → τ ≤ 6 * T →
      |Zeta23.mu τ - (1 / (2 * Real.pi)) * L_T T| ≤ C_mu := by
  obtain ⟨C_S, hS⟩ := Zeta23.StirlingVert.mu_stirling
  refine ⟨|C_S| + 1, by positivity, fun {T τ} hT hτ1 hτ2 => ?_⟩
  have hτ_pos : 0 < τ := by linarith
  have hτ_ge1 : 1 ≤ |τ| := by rw [abs_of_pos hτ_pos]; linarith
  have hst := hS τ hτ_ge1
  rw [abs_of_pos hτ_pos] at hst
  have hS_le : C_S / τ ^ 2 ≤ |C_S| := by
    have h1 : C_S / τ ^ 2 ≤ |C_S| / τ ^ 2 := div_le_div_of_nonneg_right (le_abs_self C_S) (sq_nonneg τ)
    have h2 : |C_S| / τ ^ 2 ≤ |C_S| := div_le_self (abs_nonneg C_S) (by nlinarith)
    linarith
  have hlog_diff : |Real.log (τ / (2 * Real.pi)) - L_T T| ≤ Real.log 6 := by
    unfold L_T
    rw [← Real.log_div (by positivity) (by positivity)]
    have hrat : (τ / (2 * Real.pi)) / (T / (2 * Real.pi)) = τ / T := by
      field_simp [Real.pi_pos.ne', (show T ≠ 0 by linarith)]
    rw [hrat, abs_le]
    have hlo : (1 / 6 : ℝ) ≤ τ / T := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hhi : τ / T ≤ 6 := (div_le_iff₀ (by linarith)).mpr hτ2
    constructor
    · have h1 := Real.log_le_log (by norm_num) hlo
      rwa [one_div, Real.log_inv] at h1
    · exact Real.log_le_log (by positivity) hhi
  have hlog6 : Real.log 6 ≤ 2 * Real.pi := by
    have h1 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [Real.pi_gt_three]
  have h2 : |(1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)) - (1 / (2 * Real.pi)) * L_T T| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    calc (1 / (2 * Real.pi)) * |Real.log (τ / (2 * Real.pi)) - L_T T|
        ≤ (1 / (2 * Real.pi)) * Real.log 6 := mul_le_mul_of_nonneg_left hlog_diff (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hlog6 (by positivity)
      _ = 1 := by field_simp [Real.pi_pos.ne']
  have htri := abs_add_le (Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)))
    ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)) - (1 / (2 * Real.pi)) * L_T T)
  have hsub : (Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) +
      ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)) - (1 / (2 * Real.pi)) * L_T T) =
      Zeta23.mu τ - (1 / (2 * Real.pi)) * L_T T := by ring
  rw [hsub] at htri
  linarith

/-- Elementary tail integral for `v⁻²` on `Ioi a` (`a > 0`). -/
lemma integral_Ioi_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫ v in Set.Ioi a, (v ^ 2)⁻¹ = a⁻¹ := by
  have hint : IntegrableOn (fun v : ℝ => (v ^ 2)⁻¹) (Set.Ioi a) := by
    have h := integrableOn_Ioi_rpow_of_lt (a := -2) (c := a) (by norm_num) ha
    refine h.congr_fun (fun v hv => ?_) measurableSet_Ioi
    dsimp only
    have hv0 : 0 < v := lt_trans ha hv
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv0.le, Real.rpow_natCast]
  have htend : Tendsto (fun v : ℝ => -v⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝 (-(0 : ℝ))) := tendsto_inv_atTop_zero.neg
    rwa [neg_zero] at h
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (m := (0 : ℝ))
    (f := fun v : ℝ => -v⁻¹) (f' := fun v : ℝ => (v ^ 2)⁻¹)
    (fun v hv => by
      have hv0 : v ≠ 0 := (lt_of_lt_of_le ha hv).ne'
      convert (hasDerivAt_inv hv0).neg using 1
      ring)
    hint htend
  simpa using h

/-- Elementary tail integral for `√v / v²` on `Ioi a` (`a > 0`). -/
lemma integral_Ioi_rpow_neg_three_halves {a : ℝ} (ha : 0 < a) :
    ∫ v in Set.Ioi a, Real.sqrt v / v ^ 2 = 2 / Real.sqrt a := by
  have hfun : Set.EqOn (fun v : ℝ => Real.sqrt v / v ^ 2) (fun v : ℝ => v ^ (-(3 / 2 : ℝ))) (Set.Ioi a) := by
    intro v hv
    dsimp only
    have hv0 : 0 < v := lt_trans ha hv
    rw [Real.sqrt_eq_rpow, show v ^ 2 = v ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
        ← Real.rpow_sub hv0]
    congr 1; norm_num
  have hint : IntegrableOn (fun v : ℝ => v ^ (-(3 / 2 : ℝ))) (Set.Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have htend : Tendsto (fun v : ℝ => -2 * v ^ (-(1 / 2 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (-2 : ℝ)
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (m := (0 : ℝ))
    (f := fun v : ℝ => -2 * v ^ (-(1 / 2 : ℝ))) (f' := fun v : ℝ => v ^ (-(3 / 2 : ℝ)))
    (fun v hv => by
      have hv0 : 0 < v := lt_of_lt_of_le ha hv
      have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hv0.ne')).const_mul (-2 : ℝ)
      convert hd using 1; norm_num; ring)
    hint htend
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, h, zero_sub, neg_mul, neg_neg,
      Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Subadditivity of `Real.sqrt`: `√(x + y) ≤ √x + √y` for `x, y ≥ 0`. -/
private lemma sqrt_add_le_aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
  have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have h2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

/-- Integrability of `(1 + (t - r)²)⁻¹ * (1 + √|r|)` on `ℝ`. -/
lemma integrable_inv_add_sq_mul_sqrt_abs (t : ℝ) :
    Integrable (fun r : ℝ => (1 / (1 + (t - r) ^ 2)) * (1 + Real.sqrt |r|)) := by
  have h1 : Integrable (fun r : ℝ => (1 + (t - r) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_sub_left t
  have h2 : Integrable (fun r : ℝ => (1 + (t - r) ^ 2)⁻¹ * Real.sqrt |t - r|) := by
    have hsub : Integrable (fun v : ℝ => (1 + v ^ 2)⁻¹ * Real.sqrt |v|) := by
      have hpos : IntegrableOn (fun v : ℝ => v ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
      have hpos_i := (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hpos
      have hneg_i := hpos_i.comp_neg
      have hdom := integrable_inv_one_add_sq.add (hpos_i.add hneg_i)
      have hcont : Continuous (fun v : ℝ => (1 + v ^ 2)⁻¹ * Real.sqrt |v|) :=
        (continuous_const.add (continuous_id.pow 2)).inv₀ (fun v => (by positivity : (0 : ℝ) < 1 + v ^ 2).ne') |>.mul
          (Real.continuous_sqrt.comp continuous_abs)
      refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun v => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hv : |v| ≤ 1
      · have hsr : Real.sqrt |v| ≤ 1 := by rw [Real.sqrt_le_one]; exact hv
        have h1' : (1 + v ^ 2)⁻¹ * Real.sqrt |v| ≤ (1 + v ^ 2)⁻¹ :=
          mul_le_of_le_one_right (by positivity) hsr
        have hnn1 : 0 ≤ Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) v :=
          Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (Set.mem_Ioi.mp hx).le) _) v
        have hnn2 : 0 ≤ Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-v) :=
          Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (Set.mem_Ioi.mp hx).le) _) (-v)
        change (1 + v ^ 2)⁻¹ * Real.sqrt |v| ≤ (1 + v ^ 2)⁻¹ +
          (Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) v +
           Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-v))
        linarith
      · push Not at hv
        have hv0 : 0 < |v| := lt_trans zero_lt_one hv
        have hinv : (1 + v ^ 2)⁻¹ ≤ (|v| ^ 2)⁻¹ := by
          rw [sq_abs]; exact inv_anti₀ (by rw [← sq_abs]; exact sq_pos_of_pos hv0) (by linarith)
        have heq : (|v| ^ 2)⁻¹ * Real.sqrt |v| = |v| ^ (-(3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, show |v| ^ 2 = |v| ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
              ← Real.rpow_neg hv0.le, ← Real.rpow_add hv0]; congr 1; norm_num
        have hbd : (1 + v ^ 2)⁻¹ * Real.sqrt |v| ≤ |v| ^ (-(3 / 2 : ℝ)) := by
          calc (1 + v ^ 2)⁻¹ * Real.sqrt |v| ≤ (|v| ^ 2)⁻¹ * Real.sqrt |v| :=
                mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)
            _ = |v| ^ (-(3 / 2 : ℝ)) := heq
        have hind : |v| ^ (-(3 / 2 : ℝ)) ≤
            Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) v +
            Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-v) := by
          rcases lt_abs.mp hv with h | h
          · have h1' : v ∈ Set.Ioi (1 : ℝ) := h
            have hnn2 : 0 ≤ Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-v) :=
              Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (Set.mem_Ioi.mp hx).le) _) (-v)
            rw [Set.indicator_of_mem h1', abs_of_pos (lt_trans zero_lt_one h)]; linarith
          · have h2' : -v ∈ Set.Ioi (1 : ℝ) := h
            have hnn1 : 0 ≤ Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) v :=
              Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (Set.mem_Ioi.mp hx).le) _) v
            rw [Set.indicator_of_mem h2', abs_of_neg (by linarith : v < 0)]; linarith
        change (1 + v ^ 2)⁻¹ * Real.sqrt |v| ≤ (1 + v ^ 2)⁻¹ +
          (Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) v +
           Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-v))
        linarith [show (0 : ℝ) ≤ (1 + v ^ 2)⁻¹ by positivity]
    exact hsub.comp_sub_left t
  have hcont : Continuous (fun r : ℝ => (1 / (1 + (t - r) ^ 2)) * (1 + Real.sqrt |r|)) :=
    (continuous_const.div (continuous_const.add ((continuous_const.sub continuous_id).pow 2))
      (fun r => (by positivity : (0 : ℝ) < 1 + (t - r) ^ 2).ne')).mul
      (continuous_const.add (Real.continuous_sqrt.comp continuous_abs))
  refine ((h1.const_mul (1 + Real.sqrt |t|)).add h2).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have habs : |r| ≤ |t| + |t - r| := by
    have h := abs_add_le t (r - t)
    rw [show t + (r - t) = r by ring, abs_sub_comm] at h; exact h
  have hsr : Real.sqrt |r| ≤ Real.sqrt |t| + Real.sqrt |t - r| :=
    (Real.sqrt_le_sqrt habs).trans (sqrt_add_le_aux (abs_nonneg t) (abs_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + Real.sqrt |r| ≤ (1 + Real.sqrt |t|) + Real.sqrt |t - r|)
    (show 0 ≤ 1 / (1 + (t - r) ^ 2) by positivity)
  change (1 / (1 + (t - r) ^ 2)) * (1 + Real.sqrt |r|) ≤
    (1 + Real.sqrt |t|) * (1 + (t - r) ^ 2)⁻¹ + (1 + (t - r) ^ 2)⁻¹ * Real.sqrt |t - r|
  linarith [show (1 / (1 + (t - r) ^ 2)) * ((1 + Real.sqrt |t|) + Real.sqrt |t - r|) =
    (1 + Real.sqrt |t|) * (1 + (t - r) ^ 2)⁻¹ + (1 + (t - r) ^ 2)⁻¹ * Real.sqrt |t - r| by ring]

/-- Far-frequency tail integral: for `t₀ ≥ 4`, `A, B ≥ 0`:
`∫_{|r - t₀| > t₀ / 2} (1 / (r - t₀)²) * (A + B √|r|) dr ≤ 4 A / t₀ + 12 B / √t₀`. -/
lemma integral_tail_inv_sq_le {t₀ A B : ℝ} (ht₀ : 4 ≤ t₀) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫ r in {r : ℝ | t₀ / 2 < |r - t₀|}, (1 / (r - t₀) ^ 2) * (A + B * Real.sqrt |r|) ≤
      4 * A / t₀ + 12 * B / Real.sqrt t₀ := by
  have ha : 0 < t₀ / 2 := by linarith
  have hmeas_s : MeasurableSet {r : ℝ | t₀ / 2 < |r - t₀|} :=
    measurableSet_lt measurable_const (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  have hdom_v : ∀ v : ℝ, t₀ / 2 < |v| →
      (1 / v ^ 2) * (A + B * Real.sqrt |t₀ + v|) ≤
        A * (v ^ 2)⁻¹ + 2 * B * (Real.sqrt |v| / v ^ 2) := by
    intro v hv
    have habs_le : |t₀ + v| ≤ 3 * |v| := by
      have h1 := abs_add_le t₀ v
      rw [abs_of_pos (by linarith : 0 < t₀)] at h1; linarith
    have hsq_le : Real.sqrt |t₀ + v| ≤ 2 * Real.sqrt |v| := by
      calc Real.sqrt |t₀ + v| ≤ Real.sqrt (3 * |v|) := Real.sqrt_le_sqrt habs_le
        _ = Real.sqrt 3 * Real.sqrt |v| := Real.sqrt_mul (by norm_num) _
        _ ≤ 2 * Real.sqrt |v| :=
            mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.sqrt_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (add_le_add (le_refl A) (mul_le_mul_of_nonneg_left hsq_le hB))
      (show 0 ≤ 1 / v ^ 2 by positivity)
    calc (1 / v ^ 2) * (A + B * Real.sqrt |t₀ + v|)
        ≤ (1 / v ^ 2) * (A + B * (2 * Real.sqrt |v|)) := hmul
      _ = A * (v ^ 2)⁻¹ + 2 * B * (Real.sqrt |v| / v ^ 2) := by ring
  have hint1 : IntegrableOn (fun v : ℝ => (v ^ 2)⁻¹) (Set.Ioi (t₀ / 2)) := by
    have h := integrableOn_Ioi_rpow_of_lt (a := -2) (c := t₀ / 2) (by norm_num) ha
    refine h.congr_fun (fun v hv => ?_) measurableSet_Ioi
    dsimp only
    have hv0 : 0 < v := lt_trans ha hv
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv0.le, Real.rpow_natCast]
  have hint2 : IntegrableOn (fun v : ℝ => Real.sqrt v / v ^ 2) (Set.Ioi (t₀ / 2)) := by
    have h := integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (c := t₀ / 2) (by norm_num) ha
    refine h.congr_fun (fun v hv => ?_) measurableSet_Ioi
    dsimp only
    have hv0 : 0 < v := lt_trans ha hv
    symm
    rw [Real.sqrt_eq_rpow, show v ^ 2 = v ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
        ← Real.rpow_sub hv0]; congr 1; norm_num
  have hint_Ioi := (hint1.const_mul A).add (hint2.const_mul (2 * B))
  have hval_Ioi : ∫ v in Set.Ioi (t₀ / 2), (A * (v ^ 2)⁻¹ + 2 * B * (Real.sqrt v / v ^ 2)) ≤
      2 * A / t₀ + 6 * B / Real.sqrt t₀ := by
    rw [integral_add (hint1.const_mul A) (hint2.const_mul (2 * B)),
        integral_const_mul, integral_const_mul, integral_Ioi_inv_sq ha,
        integral_Ioi_rpow_neg_three_halves ha]
    have hinv : A * (t₀ / 2)⁻¹ = 2 * A / t₀ := by field_simp [(show t₀ ≠ 0 by linarith)]
    have hsq : Real.sqrt (t₀ / 2) = Real.sqrt t₀ / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
    have hsr2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hB_le : 2 * B * (2 / Real.sqrt (t₀ / 2)) ≤ 6 * B / Real.sqrt t₀ := by
      rw [hsq]
      have hsr_pos : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr (by linarith)
      have hsr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hrew : 2 * B * (2 / (Real.sqrt t₀ / Real.sqrt 2)) = (4 * Real.sqrt 2) * (B / Real.sqrt t₀) := by
        field_simp [hsr_pos.ne', hsr2_pos.ne']; ring
      rw [hrew, show 6 * B / Real.sqrt t₀ = 6 * (B / Real.sqrt t₀) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hB hsr_pos.le)
    linarith
  have hshift_eq : ∫ r in {r : ℝ | t₀ / 2 < |r - t₀|}, (1 / (r - t₀) ^ 2) * (A + B * Real.sqrt |r|) =
      ∫ v in Set.Iio (-(t₀ / 2)) ∪ Set.Ioi (t₀ / 2), (1 / v ^ 2) * (A + B * Real.sqrt |t₀ + v|) := by
    rw [← MeasureTheory.integral_indicator hmeas_s,
        ← MeasureTheory.integral_indicator (measurableSet_Iio.union measurableSet_Ioi),
        ← MeasureTheory.integral_add_right_eq_self _ t₀]
    congr 1; ext v
    by_cases hv : t₀ / 2 < |v|
    · have h1 : v + t₀ ∈ {r : ℝ | t₀ / 2 < |r - t₀|} := by simp [hv]
      have h2 : v ∈ Set.Iio (-(t₀ / 2)) ∪ Set.Ioi (t₀ / 2) := by
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
        rcases lt_abs.mp hv with h | h
        · exact Or.inr h
        · exact Or.inl (by linarith)
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; ring_nf
    · have h1 : v + t₀ ∉ {r : ℝ | t₀ / 2 < |r - t₀|} := by simp [hv]
      have h2 : v ∉ Set.Iio (-(t₀ / 2)) ∪ Set.Ioi (t₀ / 2) := by
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt]
        exact ⟨by linarith [(abs_le.mp (not_lt.mp hv)).1], (abs_le.mp (not_lt.mp hv)).2⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hshift_eq]
  have hcont_pos : ContinuousOn (fun v : ℝ => (1 / v ^ 2) * (A + B * Real.sqrt |t₀ + v|)) (Set.Ioi (t₀ / 2)) := by
    intro v hv
    have hv0 : v ^ 2 ≠ 0 := pow_ne_zero 2 (lt_trans ha hv).ne'
    exact ((continuousAt_const.div (continuousAt_id.pow 2) hv0).mul
      (continuousAt_const.add (continuousAt_const.mul
        (Real.continuous_sqrt.continuousAt.comp
          (continuous_abs.continuousAt.comp (continuousAt_const.add continuousAt_id)))))).continuousWithinAt
  have hint_pos : IntegrableOn (fun v : ℝ => (1 / v ^ 2) * (A + B * Real.sqrt |t₀ + v|)) (Set.Ioi (t₀ / 2)) := by
    refine hint_Ioi.mono' (hcont_pos.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_)
    have hv_pos : 0 < v := lt_trans ha hv
    rw [Real.norm_of_nonneg (by positivity)]
    have h := hdom_v v (by rwa [abs_of_pos hv_pos])
    rwa [abs_of_pos hv_pos] at h
  have hpos_bd : ∫ v in Set.Ioi (t₀ / 2), (1 / v ^ 2) * (A + B * Real.sqrt |t₀ + v|) ≤
      2 * A / t₀ + 6 * B / Real.sqrt t₀ := by
    refine (setIntegral_mono_on hint_pos hint_Ioi measurableSet_Ioi fun v hv => ?_).trans hval_Ioi
    have hv_pos : 0 < v := lt_trans ha hv
    have h := hdom_v v (by rwa [abs_of_pos hv_pos])
    rwa [abs_of_pos hv_pos] at h
  have hcont_neg : ContinuousOn (fun v : ℝ => (1 / v ^ 2) * (A + B * Real.sqrt |t₀ - v|)) (Set.Ioi (t₀ / 2)) := by
    intro v hv
    have hv0 : v ^ 2 ≠ 0 := pow_ne_zero 2 (lt_trans ha hv).ne'
    exact ((continuousAt_const.div (continuousAt_id.pow 2) hv0).mul
      (continuousAt_const.add (continuousAt_const.mul
        (Real.continuous_sqrt.continuousAt.comp
          (continuous_abs.continuousAt.comp (continuousAt_const.sub continuousAt_id)))))).continuousWithinAt
  have hint_neg_pos : IntegrableOn (fun v : ℝ => (1 / v ^ 2) * (A + B * Real.sqrt |t₀ - v|)) (Set.Ioi (t₀ / 2)) := by
    refine hint_Ioi.mono' (hcont_neg.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_)
    have hv_pos : 0 < v := lt_trans ha hv
    rw [Real.norm_of_nonneg (by positivity)]
    have h := hdom_v (-v) (by rw [abs_neg, abs_of_pos hv_pos]; exact hv)
    simpa [abs_neg, abs_of_pos hv_pos, sub_eq_add_neg] using h
  have hint_neg : IntegrableOn (fun v : ℝ => (1 / v ^ 2) * (A + B * Real.sqrt |t₀ + v|)) (Set.Iio (-(t₀ / 2))) := by
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Iio]
    have h1 := (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hint_neg_pos
    refine h1.comp_neg.congr (ae_of_all _ fun v => ?_)
    dsimp only
    by_cases hv : v < -(t₀ / 2)
    · have h1' : -v ∈ Set.Ioi (t₀ / 2) := by simp [Set.mem_Ioi]; linarith
      have h2' : v ∈ Set.Iio (-(t₀ / 2)) := hv
      rw [Set.indicator_of_mem h1', Set.indicator_of_mem h2']; simp [sub_eq_add_neg]
    · have h1' : -v ∉ Set.Ioi (t₀ / 2) := by simp [Set.mem_Ioi]; linarith
      have h2' : v ∉ Set.Iio (-(t₀ / 2)) := hv
      rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2']
  have hneg_eq : ∫ v in Set.Iio (-(t₀ / 2)), (1 / v ^ 2) * (A + B * Real.sqrt |t₀ + v|) =
      ∫ v in Set.Ioi (t₀ / 2), (1 / v ^ 2) * (A + B * Real.sqrt |t₀ - v|) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self]
    congr 1; ext v
    by_cases hv : t₀ / 2 < v
    · have h1' : -v ∈ Set.Iio (-(t₀ / 2)) := by simp [Set.mem_Iio]; linarith
      have h2' : v ∈ Set.Ioi (t₀ / 2) := hv
      rw [Set.indicator_of_mem h1', Set.indicator_of_mem h2']; simp [sub_eq_add_neg]
    · have h1' : -v ∉ Set.Iio (-(t₀ / 2)) := by simp [Set.mem_Iio]; linarith
      have h2' : v ∉ Set.Ioi (t₀ / 2) := hv
      rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2']
  have hneg_bd : ∫ v in Set.Iio (-(t₀ / 2)), (1 / v ^ 2) * (A + B * Real.sqrt |t₀ + v|) ≤
      2 * A / t₀ + 6 * B / Real.sqrt t₀ := by
    rw [hneg_eq]
    refine (setIntegral_mono_on hint_neg_pos hint_Ioi measurableSet_Ioi fun v hv => ?_).trans hval_Ioi
    have hv_pos : 0 < v := lt_trans ha hv
    have h := hdom_v (-v) (by rw [abs_neg, abs_of_pos hv_pos]; exact hv)
    simpa [abs_neg, abs_of_pos hv_pos, sub_eq_add_neg] using h
  have hdisj : Disjoint (Set.Iio (-(t₀ / 2))) (Set.Ioi (t₀ / 2)) :=
    Set.disjoint_left.mpr fun v h1 h2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  rw [setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos]
  calc (∫ v in Set.Iio (-(t₀ / 2)), (1 / v ^ 2) * (A + B * Real.sqrt |t₀ + v|)) +
        ∫ v in Set.Ioi (t₀ / 2), (1 / v ^ 2) * (A + B * Real.sqrt |t₀ + v|)
      ≤ (2 * A / t₀ + 6 * B / Real.sqrt t₀) + (2 * A / t₀ + 6 * B / Real.sqrt t₀) :=
        add_le_add hneg_bd hpos_bd
    _ = 4 * A / t₀ + 12 * B / Real.sqrt t₀ := by ring

/-- Continuity of `v ↦ ccG α c₀ L v` for `0 < α ≤ c₀, 0 < L` (via `paperFT_ccK0_mod`). -/
lemma continuous_ccG_of_pos {α c₀ L : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) :
    Continuous (fun v : ℝ => ccG α c₀ L v) := by
  have hc_c : Continuous (fun v : ℝ => (ccG α c₀ L v : ℂ)) := by
    have heq : (fun v : ℝ => (ccG α c₀ L v : ℂ)) =
        fun v => Zeta23.paperFT (ccModK α c₀ L 0) ((-v : ℝ) : ℂ) := by
      ext v
      unfold ccModK
      rw [paperFT_ccK0_mod hα hαc hL 0 (-v)]
      simp
    rw [heq]
    have hft : (fun v : ℝ => Zeta23.paperFT (ccModK α c₀ L 0) ((-v : ℝ) : ℂ)) =
        fun v => FourierTransform.fourier (ccModK α c₀ L 0) (v / (2 * Real.pi)) := by
      ext v
      rw [Zeta23.EF.paperFT_ofReal_eq_fourier]
      simp
    rw [hft]
    have hint_k : Integrable (ccModK α c₀ L 0) := by
      have hcont_k : Continuous (ccK0 α c₀ L) := ccK0_continuous hα hαc hL
      have hcs_k : HasCompactSupport (ccK0 α c₀ L) := ccK0_hasCompactSupport hL
      have heq_m : ccModK α c₀ L 0 = fun u => ((ccK0 α c₀ L u : ℝ) : ℂ) := by
        ext u; simp [ccModK]
      rw [heq_m]
      exact (Complex.continuous_ofReal.comp hcont_k).integrable_of_hasCompactSupport
        (hcs_k.comp_left Complex.ofReal_zero)
    have hcf : Continuous (FourierTransform.fourier (ccModK α c₀ L 0)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hint_k
    exact hcf.comp (continuous_id.div_const _)
  exact Complex.continuous_re.comp hc_c

/-- Global sub-polynomial bound on `Zeta23.mu r`: `|Zeta23.mu r| ≤ C_Γ * (1 + √|r|)` for all `r ∈ ℝ`. -/
lemma mu_global_sqrt_bound :
    ∃ C_Γ : ℝ, 0 < C_Γ ∧ ∀ r : ℝ, |Zeta23.mu r| ≤ C_Γ * (1 + Real.sqrt |r|) := by
  obtain ⟨C_S, hS⟩ := Zeta23.StirlingVert.mu_stirling
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    Zeta23.mu_smooth.continuous.continuousOn
  set C_Γ : ℝ := |C_S| + |M₀| + 4
  refine ⟨C_Γ, by positivity, fun r => ?_⟩
  by_cases hr : 1 ≤ |r|
  · have hst := hS r hr
    have hS_le : C_S / r ^ 2 ≤ |C_S| := by
      have h1 : C_S / |r| ^ 2 ≤ |C_S| :=
        (div_le_div_of_nonneg_right (le_abs_self C_S) (sq_nonneg _)).trans
          (div_le_self (abs_nonneg C_S) (by nlinarith))
      rwa [sq_abs] at h1
    have hlog_abs : |Real.log (|r| / (2 * Real.pi))| ≤ 2 * Real.sqrt |r| + 2 := by
      rw [Real.log_div (by linarith) (by positivity)]
      have h1 : |Real.log (|r|)| ≤ 2 * Real.sqrt |r| := by
        rw [abs_of_nonneg (Real.log_nonneg hr)]
        have hs : Real.log (Real.sqrt |r|) ≤ Real.sqrt |r| - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
        have hsq : Real.log |r| = 2 * Real.log (Real.sqrt |r|) := by
          rw [Real.log_sqrt (abs_nonneg r)]; ring
        linarith
      have h2 : |Real.log (2 * Real.pi)| ≤ 2 := by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
        have he2 : (2 * Real.pi : ℝ) ≤ Real.exp 2 := by
          have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hpow]; nlinarith [Real.pi_lt_d4]
        calc Real.log (2 * Real.pi) ≤ Real.log (Real.exp 2) := Real.log_le_log (by positivity) he2
          _ = 2 := Real.log_exp 2
      exact (abs_sub _ _).trans (by linarith)
    have hdiv_le : |(1 / (2 * Real.pi)) * Real.log (|r| / (2 * Real.pi))| ≤ Real.sqrt |r| + 1 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
      have hpi : 1 / (2 * Real.pi) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
      calc (1 / (2 * Real.pi)) * |Real.log (|r| / (2 * Real.pi))|
          ≤ (1 / 2) * (2 * Real.sqrt |r| + 2) :=
            mul_le_mul hpi hlog_abs (abs_nonneg _) (by positivity)
        _ = Real.sqrt |r| + 1 := by ring
    have htri := abs_add_le (Zeta23.mu r - (1 / (2 * Real.pi)) * Real.log (|r| / (2 * Real.pi)))
      ((1 / (2 * Real.pi)) * Real.log (|r| / (2 * Real.pi)))
    rw [sub_add_cancel] at htri
    have hmu_le : |Zeta23.mu r| ≤ |C_S| + Real.sqrt |r| + 1 := by linarith
    dsimp only [C_Γ]; nlinarith [Real.sqrt_nonneg |r|, abs_nonneg C_S, abs_nonneg M₀]
  · push Not at hr
    have hmem : r ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hr.le
    have habs : |Zeta23.mu r| ≤ |M₀| := by
      have h := hM₀ r hmem
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_abs_self M₀)
    dsimp only [C_Γ]; nlinarith [Real.sqrt_nonneg |r|, abs_nonneg C_S, abs_nonneg M₀]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `integral_Ioi_inv_sq`, `integral_Ioi_rpow_neg_three_halves`, and
`integral_tail_inv_sq_le` at `t₀ = 4, A = 1, B = 1`. -/
example :
    ∫ v in Set.Ioi (1 : ℝ), (v ^ 2)⁻¹ = 1 ∧
    ∫ v in Set.Ioi (1 : ℝ), Real.sqrt v / v ^ 2 = 2 ∧
    ∫ r in {r : ℝ | (4 : ℝ) / 2 < |r - 4|}, (1 / (r - 4) ^ 2) * (1 + 1 * Real.sqrt |r|) ≤
      4 * 1 / 4 + 12 * 1 / Real.sqrt 4 :=
  ⟨by simpa using integral_Ioi_inv_sq one_pos,
   by simpa using integral_Ioi_rpow_neg_three_halves one_pos,
   integral_tail_inv_sq_le le_rfl zero_le_one zero_le_one⟩

end MultiscaleBulk.Bulk
