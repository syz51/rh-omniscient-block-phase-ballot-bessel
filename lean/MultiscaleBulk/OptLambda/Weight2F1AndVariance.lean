/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.Weight2F1Core
import MicroWindow.SeamC.BFHVarianceAndMoments
import MultiscaleBulk.OptHarper.OptimalLambdaAndVariance

/-!
# Paper B2-5 Wave 2A — Finite $L^1$-Variance `I(λ)` & Prime-Sum Variance Bounds (`Weight2F1AndVariance`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, standard axioms only) closure of `companion-result` Theorem 1(2):
1. `I_var` & `I_var_asymptotic`: genuine Mathlib `intervalIntegral`
   `I(λ) := ∫ u in (0 : ℝ)..1, (w_λ(u)^2 - 1) / u` satisfies
   `|I(λ) - (1/3) (log(1/λ))^2| ≤ 19 log(1/λ) + 255` for all `λ ∈ (0, 1/2]`.
2. `abel_mertens_lipschitz`: elementary finite summation-by-parts Abel–Mertens lemma for
   bounded Lipschitz functions on `[0, 1]` against `Zeta23.Cheb.mertensFirst`.
3. `prime_sum_w_lambda_sq_le_I_var` & `prime_sum_w_lambda_sq_le_I_var_large_x`:
   `∑_{p ≤ x} w_λ(log p / log x)² / p ≤ log log x + I(λ) + C_v (1 + (log(1/λ))² / log x)`
   (giving `≤ log log x + I(λ) + O(1)` whenever `(log(1/λ))² ≤ log x`).
4. Uniform `lam_eff ≥ lam` weight & variance helpers (`abs_w_lambda_le_uniform`,
   `abs_w_lambda_small_u_le_two`, `prime_sum_w_lambda_sq_le_uniform`) feeding `GenHarper*`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC
open MultiscaleBulk.OptHarper

namespace MultiscaleBulk.OptLambda

noncomputable section

/-! ## 1. Finite $L^1$-Variance Integral `I(λ)` -/

/-- Genuine Mathlib `L^1`-variance excess integral `I(λ) := ∫₀¹ (w_λ(u)² - 1) / u du`. -/
def I_var (lam : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (w_lambda lam u ^ 2 - 1) / u

lemma I_var_eq_ext {lam : ℝ} (hlam0 : 0 < lam) :
    I_var lam = ∫ u in (0 : ℝ)..1, h_var_ext lam u := by
  unfold I_var
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  exact (h_var_ext_eq_div hlam0 hu.1 hu.2).symm

/-- **Finite `L^1`-Variance Integral Asymptotic (`companion-result` Thm. 1(2)):**
For every `lam ∈ (0, 1/2]`,
`|I(λ) - (1/3) (log(1/λ))²| ≤ 19 log(1/λ) + 255`. -/
theorem I_var_asymptotic {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    |I_var lam - (1 / 3 : ℝ) * (Real.log (1 / lam)) ^ 2| ≤ 19 * Real.log (1 / lam) + 255 := by
  set L : ℝ := Real.log (1 / lam)
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hlam0).mpr (by linarith))
  have hcont : ContinuousOn (h_var_ext lam) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_of_lipschitzOn_Icc (by positivity) (h_var_ext_bounds_and_lip hlam0 hlam1).2
  have hint_ext : IntervalIntegrable (h_var_ext lam) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hint_lead : IntervalIntegrable (fun u : ℝ => 4 * u * (1 - u) ^ 2 * L ^ 2) volume 0 1 :=
    ((by fun_prop : Continuous (fun u : ℝ => 4 * u * (1 - u) ^ 2 * L ^ 2)).intervalIntegrable 0 1)
  have hlead_eq : ∫ u in (0 : ℝ)..1, 4 * u * (1 - u) ^ 2 * L ^ 2 = (1 / 3 : ℝ) * L ^ 2 := by
    rw [intervalIntegral.integral_mul_const, w_lambda_l1_variance_leading_integral]
  rw [I_var_eq_ext hlam0, ← hlead_eq, ← intervalIntegral.integral_sub hint_ext hint_lead]
  have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) 1, |h_var_ext lam u - 4 * u * (1 - u) ^ 2 * L ^ 2| ≤ 19 * L + 255 := by
    intro u hu
    rw [h_var_ext_eq_div hlam0 hu.1 hu.2]
    set E : ℝ := w_lambda lam u - (1 + 2 * u * (1 - u) * L)
    have hE : |E| ≤ 15 * u := w_lambda_bfh_lemma22 hlam0 (by linarith) hu.1 hu.2
    have hw_eq : w_lambda lam u = 1 + 2 * u * (1 - u) * L + E := by dsimp only [E]; ring
    have halg : (w_lambda lam u ^ 2 - 1) / u - 4 * u * (1 - u) ^ 2 * L ^ 2 =
        4 * (1 - u) * L + 2 * (1 + 2 * u * (1 - u) * L) * (E / u) + E ^ 2 / u := by
      rw [hw_eq]; field_simp [hu.1.ne']; ring
    rw [halg]
    have hE_div : |E / u| ≤ 15 := by
      rw [abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1]; exact hE
    have hE_sq : |E ^ 2 / u| ≤ 225 := by
      rw [abs_div, abs_pow, abs_of_pos hu.1, div_le_iff₀ hu.1]
      have h1 : |E| ^ 2 ≤ (15 * u) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hE 2
      nlinarith [hu.1, hu.2]
    have h2u : 0 ≤ 2 * u * (1 - u) ∧ 2 * u * (1 - u) ≤ 1 / 2 := ⟨by nlinarith [hu.1, hu.2], by nlinarith [sq_nonneg (u - 1 / 2)]⟩
    have ht1 : |4 * (1 - u) * L| ≤ 4 * L := by
      rw [abs_of_nonneg (by nlinarith [hu.2])]; nlinarith [hu.1, hu.2]
    have ht2 : |2 * (1 + 2 * u * (1 - u) * L) * (E / u)| ≤ 30 + 15 * L := by
      rw [abs_mul, abs_of_nonneg (by nlinarith)]
      calc 2 * (1 + 2 * u * (1 - u) * L) * |E / u|
          ≤ 2 * (1 + (1 / 2) * L) * 15 := mul_le_mul (by nlinarith) hE_div (abs_nonneg _) (by nlinarith)
        _ = 30 + 15 * L := by ring
    have htri1 := abs_add_le (4 * (1 - u) * L + 2 * (1 + 2 * u * (1 - u) * L) * (E / u)) (E ^ 2 / u)
    have htri2 := abs_add_le (4 * (1 - u) * L) (2 * (1 + 2 * u * (1 - u) * L) * (E / u))
    linarith
  calc |∫ u in (0 : ℝ)..1, (h_var_ext lam u - 4 * u * (1 - u) ^ 2 * L ^ 2)|
      ≤ ∫ u in (0 : ℝ)..1, |h_var_ext lam u - 4 * u * (1 - u) ^ 2 * L ^ 2| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _u in (0 : ℝ)..1, (19 * L + 255) := by
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_mono_on (hint_ext.sub hint_lead).abs.1 intervalIntegrable_const.1 measurableSet_Ioc hpt
    _ = 19 * L + 255 := by simp

/-! ## 2. Elementary Lipschitz Abel–Mertens Summation & Prime-Sum Variance via `I(λ)` -/

/-- Proper prime-power sum `∑_{n ∈ Ioc 0 N, ¬Prime n} Λ(n) / n ≤ 200` via `sum_vonMangoldt_rpow_le`. -/
private lemma sum_vonMangoldt_nonprime_div_le (N : ℕ) :
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n), Λ n / (n : ℝ) ≤ 200 := by
  set P2 := ((Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n)).filter IsPrimePow
  have hfilt : ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n), Λ n / (n : ℝ) =
      ∑ n ∈ P2, Λ n / (n : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n)) IsPrimePow]
    have h0 : ∑ n ∈ ((Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n)).filter (fun n => ¬IsPrimePow n),
        Λ n / (n : ℝ) = 0 := Finset.sum_eq_zero fun n hn => by
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2]; simp
    rw [h0, add_zero]
  rw [hfilt]
  set φ : ℕ → ℕ × ℕ := fun q => (q.minFac, q.factorization q.minFac - 2)
  set box : Finset (ℕ × ℕ) := Finset.Icc 2 (N + 2) ×ˢ Finset.range (N + 2)
  have hmaps : ∀ q ∈ P2, φ q ∈ box := fun q hq => by
    obtain ⟨p, r, hp, hr0, hpr⟩ := (isPrimePow_nat_iff q).mp (Finset.mem_filter.mp hq).2
    have hqN : q ≤ N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
    have hmf : q.minFac = p := by rw [← hpr, minFac_prime_pow hp (by omega)]
    have hfac : q.factorization p = r := by rw [← hpr, hp.factorization_pow]; simp
    have hp_le : p ≤ N + 2 := le_trans (hpr ▸ Nat.le_self_pow (by omega) p) (by omega)
    have hr_lt : r - 2 < N + 2 := by
      have : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
      have : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
      omega
    simp only [box, φ, hmf, hfac, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨hp.two_le, hp_le⟩, hr_lt⟩
  have hinj : Set.InjOn φ (P2 : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq => by
    obtain ⟨p₁, r₁, hp₁, hr₁, hpr₁⟩ := (isPrimePow_nat_iff q₁).mp (Finset.mem_filter.mp hq₁).2
    obtain ⟨p₂, r₂, hp₂, hr₂, hpr₂⟩ := (isPrimePow_nat_iff q₂).mp (Finset.mem_filter.mp hq₂).2
    have hnot₁ : ¬Nat.Prime q₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
    have hnot₂ : ¬Nat.Prime q₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
    have hr1_ge : 2 ≤ r₁ := by
      by_contra hlt; have : r₁ = 1 := by omega
      subst this; rw [pow_one] at hpr₁; exact hnot₁ (hpr₁ ▸ hp₁)
    have hr2_ge : 2 ≤ r₂ := by
      by_contra hlt; have : r₂ = 1 := by omega
      subst this; rw [pow_one] at hpr₂; exact hnot₂ (hpr₂ ▸ hp₂)
    have hmf₁ : q₁.minFac = p₁ := by rw [← hpr₁, minFac_prime_pow hp₁ (by omega)]
    have hmf₂ : q₂.minFac = p₂ := by rw [← hpr₂, minFac_prime_pow hp₂ (by omega)]
    have hfac₁ : q₁.factorization p₁ = r₁ := by rw [← hpr₁, hp₁.factorization_pow]; simp
    have hfac₂ : q₂.factorization p₂ = r₂ := by rw [← hpr₂, hp₂.factorization_pow]; simp
    simp only [φ, hmf₁, hmf₂, hfac₁, hfac₂, Prod.mk.injEq] at heq
    rw [← hpr₁, ← hpr₂, heq.1, show r₁ = r₂ by omega]
  have hterm : ∀ q ∈ P2, Λ q / (q : ℝ) ≤
      (Λ (φ q).1 / ((φ q).1 : ℝ) ^ (3 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (φ q).2) := fun q hq => by
    obtain ⟨p, r, hp, hr0, hpr⟩ := (isPrimePow_nat_iff q).mp (Finset.mem_filter.mp hq).2
    have hnot : ¬Nat.Prime q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have hr2 : 2 ≤ r := by
      by_contra hlt; have : r = 1 := by omega
      subst this; rw [pow_one] at hpr; exact hnot (hpr ▸ hp)
    have hmf : q.minFac = p := by rw [← hpr, minFac_prime_pow hp (by omega)]
    have hfac : q.factorization p = r := by rw [← hpr, hp.factorization_pow]; simp
    have hΛeq : Λ q = Λ p := by
      rw [← hpr, ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hpr_ge : (p : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (r - 2) ≤ (q : ℝ) := by
      have hq_eq : (q : ℝ) = (p : ℝ) ^ (2 : ℕ) * (p : ℝ) ^ (r - 2) := by
        rw [← hpr, Nat.cast_pow, ← pow_add, show 2 + (r - 2) = r by omega]
      rw [hq_eq]
      have hp2_ge : (p : ℝ) ^ (3 / 2 : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact mul_le_mul hp2_ge (pow_le_pow_left₀ (by norm_num) hp2 (r - 2)) (by positivity) (by positivity)
    simp only [φ, hmf, hfac, hΛeq]
    have h1 : Λ p / (q : ℝ) ≤ Λ p / ((p : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (r - 2)) :=
      div_le_div_of_nonneg_left (a := Λ p) ArithmeticFunction.vonMangoldt_nonneg (by positivity) hpr_ge
    calc Λ p / (q : ℝ) ≤ Λ p / ((p : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (r - 2)) := h1
      _ = (Λ p / (p : ℝ) ^ (3 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (r - 2) := by rw [one_div_pow]; ring
  have hsum_p : ∑ p ∈ Finset.Icc 2 (N + 2), Λ p / (p : ℝ) ^ (3 / 2 : ℝ) ≤ 100 := by
    have hle := (summable_vonMangoldt_div_rpow (by norm_num : (1 : ℝ) < 3 / 2)).sum_le_tsum
      (Finset.Icc 2 (N + 2)) fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hts := sum_vonMangoldt_rpow_le (c := 3 / 2) (by norm_num) le_rfl
    linarith
  have hsum_j : ∑ j ∈ Finset.range (N + 2), (1 / 2 : ℝ) ^ j ≤ 2 := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hle := hg.summable.sum_le_tsum (Finset.range (N + 2)) fun _ _ => by positivity
    rw [hg.tsum_eq] at hle; norm_num at hle; exact hle
  have hprod : ∑ t ∈ box, (Λ t.1 / (t.1 : ℝ) ^ (3 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ t.2) =
      (∑ p ∈ Finset.Icc 2 (N + 2), Λ p / (p : ℝ) ^ (3 / 2 : ℝ)) * (∑ j ∈ Finset.range (N + 2), (1 / 2 : ℝ) ^ j) := by
    rw [Finset.sum_product, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
  have hbox_le : ∑ t ∈ P2.image φ, (Λ t.1 / (t.1 : ℝ) ^ (3 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ t.2) ≤ 200 := by
    calc ∑ t ∈ P2.image φ, (Λ t.1 / (t.1 : ℝ) ^ (3 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ t.2)
        ≤ ∑ t ∈ box, (Λ t.1 / (t.1 : ℝ) ^ (3 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ t.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ =>
            mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity)
      _ = (∑ p ∈ Finset.Icc 2 (N + 2), Λ p / (p : ℝ) ^ (3 / 2 : ℝ)) * (∑ j ∈ Finset.range (N + 2), (1 / 2 : ℝ) ^ j) := hprod
      _ ≤ 100 * 2 := mul_le_mul hsum_p hsum_j (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
      _ = 200 := by norm_num
  calc ∑ q ∈ P2, Λ q / (q : ℝ)
      ≤ ∑ q ∈ P2, (Λ (φ q).1 / ((φ q).1 : ℝ) ^ (3 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (φ q).2) := Finset.sum_le_sum hterm
    _ = ∑ t ∈ P2.image φ, (Λ t.1 / (t.1 : ℝ) ^ (3 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ t.2) :=
          (Finset.sum_image (f := fun t : ℕ × ℕ => (Λ t.1 / (t.1 : ℝ) ^ (3 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ t.2)) hinj).symm
    _ ≤ 200 := hbox_le

/-- Elementary Lipschitz Abel–Mertens summation: for any `h` bounded by `M` and `K`-Lipschitz on `[0, 1]`
and any `x ≥ 2`,
`|(∑_{p ≤ x} h(log p / log x) * (log p / (p log x))) - ∫₀¹ h(u) du| ≤ (220 * M + 20 * K) / log x`. -/
theorem abel_mertens_lipschitz {h : ℝ → ℝ} {M K x : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hx : 2 ≤ x)
    (hbd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |h u| ≤ M)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |h u - h v| ≤ K * |u - v|) :
    |(∑ p ∈ primeSet x, h (Real.log (p : ℝ) / Real.log x) * (Real.log (p : ℝ) / ((p : ℝ) * Real.log x))) -
      ∫ u in (0 : ℝ)..1, h u| ≤ (220 * M + 20 * K) / Real.log x := by
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hcont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := continuousOn_of_lipschitzOn_Icc hK hlip
  let u : ℕ → ℝ := fun n => Real.log (n : ℝ) / Real.log x
  have hu_mem : ∀ n ∈ Finset.Icc 1 N, u n ∈ Set.Icc (0 : ℝ) 1 := fun n hn => by
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnx : (n : ℝ) ≤ x := (by exact_mod_cast hnN : (n : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le (by linarith))
    exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) hlogx.le,
      (div_le_one hlogx).mpr (Real.log_le_log hn_pos hnx)⟩
  have hu_mono : ∀ n : ℕ, 1 ≤ n → u n ≤ u (n + 1) := fun n hn =>
    div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast Nat.le_succ n)) hlogx.le
  have hprime_vs_full :
      |(∑ p ∈ primeSet x, h (u p) * (Real.log (p : ℝ) / ((p : ℝ) * Real.log x))) -
       (1 / Real.log x) * ∑ n ∈ Finset.Ioc 0 N, (Λ n / (n : ℝ)) * h (u n)| ≤ 200 * M / Real.log x := by
    have hsplit_full : ∑ n ∈ Finset.Ioc 0 N, (Λ n / (n : ℝ)) * h (u n) =
        (∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, (Λ p / (p : ℝ)) * h (u p)) +
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n), (Λ n / (n : ℝ)) * h (u n)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hprime_eq : (Finset.Ioc 0 N).filter Nat.Prime = primeSet x := by
      unfold primeSet; ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      exact ⟨fun ⟨⟨_, hpN⟩, hp⟩ => ⟨⟨hp.two_le, hpN⟩, hp⟩, fun ⟨⟨hp2, hpN⟩, hp⟩ => ⟨⟨by omega, hpN⟩, hp⟩⟩
    have hpm_eq : (1 / Real.log x) * ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, (Λ p / (p : ℝ)) * h (u p) =
        ∑ p ∈ primeSet x, h (u p) * (Real.log (p : ℝ) / ((p : ℝ) * Real.log x)) := by
      rw [hprime_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (primeSet_prime x p hp)]; ring
    rw [hsplit_full, mul_add, hpm_eq, show (∑ p ∈ primeSet x, h (u p) * (Real.log (p : ℝ) / ((p : ℝ) * Real.log x))) -
        ((∑ p ∈ primeSet x, h (u p) * (Real.log (p : ℝ) / ((p : ℝ) * Real.log x))) +
          (1 / Real.log x) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n), (Λ n / (n : ℝ)) * h (u n)) =
        -((1 / Real.log x) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n), (Λ n / (n : ℝ)) * h (u n)) by ring,
      abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hlogx)]
    calc (1 / Real.log x) * |∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n), (Λ n / (n : ℝ)) * h (u n)|
        ≤ (1 / Real.log x) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n), |(Λ n / (n : ℝ)) * h (u n)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / Real.log x) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n), (Λ n / (n : ℝ)) * M := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (by positivity)
          rw [abs_mul, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))]
          have hnIcc : n ∈ Finset.Icc 1 N := by
            have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
          exact mul_le_mul_of_nonneg_left (hbd (u n) (hu_mem n hnIcc))
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
      _ = (1 / Real.log x) * (M * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬Nat.Prime n), Λ n / (n : ℝ)) := by
          rw [← Finset.sum_mul, mul_comm M]
      _ ≤ (1 / Real.log x) * (M * 200) := by gcongr; exact sum_vonMangoldt_nonprime_div_le N
      _ = 200 * M / Real.log x := by ring
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Ioc 0 n, Λ k / (k : ℝ)
  have hsbp : ∀ (a : ℕ → ℝ) (A : ℕ → ℝ), A 0 = 0 → (∀ n, 1 ≤ n → A n - A (n - 1) = a n) →
      ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ Finset.Ioc 0 m, a n * h (u n) =
          A m * h (u m) - ∑ n ∈ Finset.Ico 1 m, A n * (h (u (n + 1)) - h (u n)) := by
    intro a A hA0 hstep m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [← hstep 1 le_rfl, hA0]
      · have hIoc : Finset.Ioc 0 (m + 1) = insert (m + 1) (Finset.Ioc 0 m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp), ih (by omega), hIco, Finset.sum_insert (by simp), ← hstep (m + 1) (by omega)]
        simp only [Nat.add_sub_cancel]; ring
  have hS_sbp := hsbp (fun n => Λ n / (n : ℝ)) S (by simp [S]) (fun n hn => by
    dsimp only [S]
    have hIoc : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp)]; ring) N (by omega)
  let Llog : ℕ → ℝ := fun n => if n = 0 then 0 else Real.log (n : ℝ)
  have hL_sbp := hsbp (fun n => if n = 1 then 0 else Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) Llog
    (by simp [Llog]) (fun n hn => by
      dsimp only [Llog]
      rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · simp only [show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, hn1, ↓reduceIte]) N (by omega)
  have hR_bd : ∀ n : ℕ, 1 ≤ n → |S n - Llog n| ≤ 6 := fun n hn => by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm := Zeta23.Cheb.mertensFirst h1
    rw [Nat.floor_natCast] at hm
    have hlog4 : Real.log 4 + 4 ≤ 6 := by
      have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    dsimp only [S, Llog]; simp only [show n ≠ 0 by omega, ↓reduceIte]; linarith
  have htel_u : ∀ m : ℕ, 1 ≤ m → ∑ n ∈ Finset.Ico 1 m, (u (n + 1) - u n) = u m - u 1 := fun m hm => by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih (by omega)]; ring
  have hdiff_sbp : |(∑ n ∈ Finset.Ioc 0 N, (Λ n / (n : ℝ)) * h (u n)) -
      (∑ n ∈ Finset.Ico 1 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) * h (u (n + 1)))| ≤
      6 * M + 6 * K := by
    have hL_rew : ∑ n ∈ Finset.Ioc 0 N, (if n = 1 then (0 : ℝ) else Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * h (u n) =
        ∑ n ∈ Finset.Ico 1 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) * h (u (n + 1)) := by
      have h1 : Finset.Ioc 0 N = insert 1 (Finset.Icc 2 N) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h1, Finset.sum_insert (by simp)]; simp only [↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_bij (fun n _ => n - 1) (fun n hn => by
        have := Finset.mem_Icc.mp hn; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun n₁ hn₁ n₂ hn₂ heq => by
          have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega)
        (fun m hm => ⟨m + 1, by have := Finset.mem_Ico.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun n hn => by
          have hn2 := (Finset.mem_Icc.mp hn).1
          simp only [show n ≠ 1 by omega, ↓reduceIte, show n - 1 + 1 = n by omega])
    rw [← hL_rew, hS_sbp, hL_sbp]
    have hsp : (S N * h (u N) - ∑ n ∈ Finset.Ico 1 N, S n * (h (u (n + 1)) - h (u n))) -
        (Llog N * h (u N) - ∑ n ∈ Finset.Ico 1 N, Llog n * (h (u (n + 1)) - h (u n))) =
        (S N - Llog N) * h (u N) - ∑ n ∈ Finset.Ico 1 N, (S n - Llog n) * (h (u (n + 1)) - h (u n)) := by
      have hcongr : (∑ n ∈ Finset.Ico 1 N, S n * (h (u (n + 1)) - h (u n))) -
          (∑ n ∈ Finset.Ico 1 N, Llog n * (h (u (n + 1)) - h (u n))) =
          ∑ n ∈ Finset.Ico 1 N, (S n - Llog n) * (h (u (n + 1)) - h (u n)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    rw [hsp]
    have htri := abs_sub ((S N - Llog N) * h (u N)) (∑ n ∈ Finset.Ico 1 N, (S n - Llog n) * (h (u (n + 1)) - h (u n)))
    have hb1 : |(S N - Llog N) * h (u N)| ≤ 6 * M := by
      rw [abs_mul]; exact mul_le_mul (hR_bd N (by omega)) (hbd (u N) (hu_mem N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))) (abs_nonneg _) (by norm_num)
    have hb2 : |∑ n ∈ Finset.Ico 1 N, (S n - Llog n) * (h (u (n + 1)) - h (u n))| ≤ 6 * K := by
      calc _ ≤ ∑ n ∈ Finset.Ico 1 N, |(S n - Llog n) * (h (u (n + 1)) - h (u n))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico 1 N, 6 * (K * (u (n + 1) - u n)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
            rw [abs_mul]
            have hlipn := hlip (u (n + 1)) (hu_mem (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
              (u n) (hu_mem n (Finset.mem_Icc.mpr ⟨hn1, by omega⟩))
            rw [abs_of_nonneg (sub_nonneg.mpr (hu_mono n hn1))] at hlipn
            exact mul_le_mul (hR_bd n hn1) hlipn (abs_nonneg _) (by norm_num)
        _ = 6 * K * ∑ n ∈ Finset.Ico 1 N, (u (n + 1) - u n) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 6 * K * (u N - u 1) := by rw [htel_u N (by omega)]
        _ ≤ 6 * K * 1 := by
            have hu1 : u 1 = 0 := by simp [u]
            have huN := (hu_mem N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).2
            rw [hu1, sub_zero]; nlinarith
        _ = 6 * K := by ring
    linarith
  have hriem : |(1 / Real.log x) * (∑ n ∈ Finset.Ico 1 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) * h (u (n + 1))) -
      ∫ t in (0 : ℝ)..1, h t| ≤ (2 * M + 2 * K) / Real.log x := by
    have hstep_eq : (1 / Real.log x) * (∑ n ∈ Finset.Ico 1 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) * h (u (n + 1))) =
        ∑ n ∈ Finset.Ico 1 N, (u (n + 1) - u n) * h (u (n + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by dsimp only [u]; ring
    rw [hstep_eq]
    have hint_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable h volume a b := fun a b ha hab hb =>
      (hcont.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
    have hsplit_int : ∫ t in (0 : ℝ)..1, h t =
        (∑ n ∈ Finset.Ico 1 N, ∫ t in u n..u (n + 1), h t) + ∫ t in u N..1, h t := by
      have htel_int : ∀ m : ℕ, 1 ≤ m → m ≤ N →
          ∫ t in (0 : ℝ)..u m, h t = ∑ n ∈ Finset.Ico 1 m, ∫ t in u n..u (n + 1), h t := fun m hm hmN => by
        induction m with
        | zero => omega
        | succ m ih =>
          rcases eq_or_ne m 0 with rfl | hm0
          · simp [u]
          · have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp), ← ih (by omega) (by omega), add_comm (∫ t in u m..u (m + 1), h t)]
            have hm_mem := hu_mem m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have hm1_mem := hu_mem (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmN⟩)
            exact (intervalIntegral.integral_add_adjacent_intervals
              (hint_all 0 (u m) le_rfl hm_mem.1 hm_mem.2)
              (hint_all (u m) (u (m + 1)) hm_mem.1 (hu_mono m (by omega)) hm1_mem.2)).symm
      rw [← htel_int N (by omega) le_rfl]
      have hN_mem := hu_mem N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_all 0 (u N) le_rfl hN_mem.1 hN_mem.2)
        (hint_all (u N) 1 hN_mem.1 hN_mem.2 le_rfl)).symm
    rw [hsplit_int]
    have hsp : (∑ n ∈ Finset.Ico 1 N, (u (n + 1) - u n) * h (u (n + 1))) -
        ((∑ n ∈ Finset.Ico 1 N, ∫ t in u n..u (n + 1), h t) + ∫ t in u N..1, h t) =
        (∑ n ∈ Finset.Ico 1 N, ∫ t in u n..u (n + 1), (h (u (n + 1)) - h t)) - ∫ t in u N..1, h t := by
      have hcongr : (∑ n ∈ Finset.Ico 1 N, (u (n + 1) - u n) * h (u (n + 1))) -
          (∑ n ∈ Finset.Ico 1 N, ∫ t in u n..u (n + 1), h t) =
          ∑ n ∈ Finset.Ico 1 N, ∫ t in u n..u (n + 1), (h (u (n + 1)) - h t) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
        have hn_mem := hu_mem n (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
        have hn1_mem := hu_mem (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hint_all (u n) (u (n + 1)) hn_mem.1 (hu_mono n hn1) hn1_mem.2),
          intervalIntegral.integral_const, smul_eq_mul]
      linarith
    rw [hsp]
    have htri := abs_sub (∑ n ∈ Finset.Ico 1 N, ∫ t in u n..u (n + 1), (h (u (n + 1)) - h t)) (∫ t in u N..1, h t)
    have hcap : |∫ t in u N..1, h t| ≤ M / Real.log x := by
      have hN_mem := hu_mem N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have h1mu : 1 - u N ≤ 1 / Real.log x := by
        dsimp only [u]
        have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hlog_diff : Real.log x - Real.log (N : ℝ) ≤ 1 := by
          rw [← Real.log_div (by linarith) hNpos.ne']
          calc Real.log (x / (N : ℝ)) ≤ x / (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hNpos)
            _ ≤ 1 := by
              rw [sub_le_iff_le_add, div_le_iff₀ hNpos]; norm_num
              have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
              linarith
        rw [show 1 - Real.log (N : ℝ) / Real.log x = (Real.log x - Real.log (N : ℝ)) / Real.log x by
          field_simp [hlogx.ne']]
        exact div_le_div_of_nonneg_right hlog_diff hlogx.le
      calc |∫ t in u N..1, h t| ≤ ∫ t in u N..1, |h t| := intervalIntegral.abs_integral_le_integral_abs hN_mem.2
        _ ≤ ∫ _t in u N..1, M := intervalIntegral.integral_mono_on hN_mem.2
            (hint_all (u N) 1 hN_mem.1 hN_mem.2 le_rfl).abs intervalIntegrable_const
            fun t ht => hbd t ⟨le_trans hN_mem.1 ht.1, ht.2⟩
        _ = (1 - u N) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (1 / Real.log x) * M := mul_le_mul_of_nonneg_right h1mu hM
        _ = M / Real.log x := by ring
    have hmain : |∑ n ∈ Finset.Ico 1 N, ∫ t in u n..u (n + 1), (h (u (n + 1)) - h t)| ≤ 2 * K / Real.log x := by
      have hterm : ∀ n ∈ Finset.Ico 1 N,
          |∫ t in u n..u (n + 1), (h (u (n + 1)) - h t)| ≤ K * (u (n + 1) - u n) ^ 2 := fun n hn => by
        obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
        have hn_mem := hu_mem n (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
        have hn1_mem := hu_mem (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hmon := hu_mono n hn1
        calc |∫ t in u n..u (n + 1), (h (u (n + 1)) - h t)|
            ≤ ∫ t in u n..u (n + 1), |h (u (n + 1)) - h t| := intervalIntegral.abs_integral_le_integral_abs hmon
          _ ≤ ∫ _t in u n..u (n + 1), K * (u (n + 1) - u n) := by
              refine intervalIntegral.integral_mono_on hmon
                (intervalIntegrable_const.sub (hint_all (u n) (u (n + 1)) hn_mem.1 hmon hn1_mem.2)).abs
                intervalIntegrable_const fun t ht => ?_
              have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hn_mem.1 ht.1, le_trans ht.2 hn1_mem.2⟩
              have hl := hlip (u (n + 1)) hn1_mem t ht_mem
              rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hl
              exact hl.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hK)
          _ = K * (u (n + 1) - u n) ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hstep_max : ∀ n ∈ Finset.Ico 1 N, u (n + 1) - u n ≤ 1 / Real.log x := fun n hn => by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
        dsimp only [u]; rw [← sub_div]
        refine div_le_div_of_nonneg_right ?_ hlogx.le
        rw [← Real.log_div (by positivity) (by positivity)]
        calc Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
          _ = 1 / (n : ℝ) := by push_cast; field_simp [(by linarith : (n : ℝ) ≠ 0)]; ring
          _ ≤ 1 := div_le_one_of_le₀ hn1 (by linarith)
      have hsq_le : ∑ n ∈ Finset.Ico 1 N, (u (n + 1) - u n) ^ 2 ≤ 1 / Real.log x := by
        calc ∑ n ∈ Finset.Ico 1 N, (u (n + 1) - u n) ^ 2
            ≤ ∑ n ∈ Finset.Ico 1 N, (1 / Real.log x) * (u (n + 1) - u n) := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [sq]; exact mul_le_mul_of_nonneg_right (hstep_max n hn)
                (sub_nonneg.mpr (hu_mono n (Finset.mem_Ico.mp hn).1))
          _ = (1 / Real.log x) * ∑ n ∈ Finset.Ico 1 N, (u (n + 1) - u n) := (Finset.mul_sum _ _ _).symm
          _ = (1 / Real.log x) * (u N - u 1) := by rw [htel_u N (by omega)]
          _ ≤ (1 / Real.log x) * 1 := by
              have hu1 : u 1 = 0 := by simp [u]
              have huN := (hu_mem N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).2
              rw [hu1, sub_zero]; exact mul_le_mul_of_nonneg_left huN (by positivity)
          _ = 1 / Real.log x := mul_one _
      calc |∑ n ∈ Finset.Ico 1 N, ∫ t in u n..u (n + 1), (h (u (n + 1)) - h t)|
          ≤ ∑ n ∈ Finset.Ico 1 N, |∫ t in u n..u (n + 1), (h (u (n + 1)) - h t)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico 1 N, K * (u (n + 1) - u n) ^ 2 := Finset.sum_le_sum hterm
        _ = K * ∑ n ∈ Finset.Ico 1 N, (u (n + 1) - u n) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ K * (1 / Real.log x) := mul_le_mul_of_nonneg_left hsq_le hK
        _ ≤ 2 * K / Real.log x := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hlogx.le
    have hM_nn : 0 ≤ M / Real.log x := by positivity
    have hrew : (2 * M + 2 * K) / Real.log x = 2 * (M / Real.log x) + 2 * K / Real.log x := by ring
    linarith
  have hdiv_sbp : |(1 / Real.log x) * (∑ n ∈ Finset.Ioc 0 N, (Λ n / (n : ℝ)) * h (u n)) -
      (1 / Real.log x) * (∑ n ∈ Finset.Ico 1 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) * h (u (n + 1)))| ≤
      (6 * M + 6 * K) / Real.log x := by
    rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hlogx), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hdiff_sbp hlogx.le
  have htot := abs_sub_le
    (∑ p ∈ primeSet x, h (u p) * (Real.log (p : ℝ) / ((p : ℝ) * Real.log x)))
    ((1 / Real.log x) * (∑ n ∈ Finset.Ioc 0 N, (Λ n / (n : ℝ)) * h (u n)))
    (∫ t in (0 : ℝ)..1, h t)
  have htot2 := abs_sub_le
    ((1 / Real.log x) * (∑ n ∈ Finset.Ioc 0 N, (Λ n / (n : ℝ)) * h (u n)))
    ((1 / Real.log x) * (∑ n ∈ Finset.Ico 1 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) * h (u (n + 1))))
    (∫ t in (0 : ℝ)..1, h t)
  have hcomb : (200 * M) / Real.log x + (6 * M + 6 * K) / Real.log x + (2 * M + 2 * K) / Real.log x ≤
      (220 * M + 20 * K) / Real.log x := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) hlogx.le
  linarith

/-- **Prime-Sum `L^1`-Variance Bound via `I(λ)` (`companion-result` Thm. 1(2)):**
There exists an absolute constant `C_v > 0` such that for ALL `lam ∈ (0, 1/2]` and `x ≥ 2`,
`∑_{p ≤ x} w_λ(log p / log x)² / p ≤ log log x + I(λ) + C_v * (1 + (log(1/λ))² / log x)`. -/
theorem prime_sum_w_lambda_sq_le_I_var :
    ∃ C_v : ℝ, 0 < C_v ∧
      ∀ {lam x : ℝ}, 0 < lam → lam ≤ 1 / 2 → 2 ≤ x →
        ∑ p ∈ primeSet x, (w_lambda lam (Real.log (p : ℝ) / Real.log x)) ^ 2 / (p : ℝ) ≤
          Real.log (Real.log x) + I_var lam + C_v * (1 + (Real.log (1 / lam)) ^ 2 / Real.log x) := by
  refine ⟨200000, by norm_num, fun {lam x} hlam0 hlam1 hx => ?_⟩
  set K := Real.log (1 / lam) + 1
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hL_nn : 0 ≤ Real.log (1 / lam) := Real.log_nonneg ((one_le_div hlam0).mpr (by linarith))
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith
  obtain ⟨hbd, hlip⟩ := h_var_ext_bounds_and_lip hlam0 hlam1
  have hab := (abs_le.mp (abel_mertens_lipschitz (by positivity) (by positivity) hx hbd hlip)).2
  rw [← I_var_eq_ext hlam0] at hab
  have hdiff_eq : ∑ p ∈ primeSet x, (w_lambda lam (Real.log (p : ℝ) / Real.log x)) ^ 2 / (p : ℝ) =
      (∑ p ∈ primeSet x, (1 : ℝ) / (p : ℝ)) +
      ∑ p ∈ primeSet x, h_var_ext lam (Real.log (p : ℝ) / Real.log x) * (Real.log (p : ℝ) / ((p : ℝ) * Real.log x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := primeSet_prime x p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hpx : (p : ℝ) ≤ x := (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
      (Nat.floor_le (by linarith))
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hu0 : 0 < Real.log (p : ℝ) / Real.log x := div_pos hlp hlogx
    have hu1 : Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one hlogx).mpr (Real.log_le_log hp_pos hpx)
    rw [h_var_ext_eq_div hlam0 hu0 hu1]
    field_simp [hp_pos.ne', hlp.ne', hlogx.ne']; ring
  rw [hdiff_eq]
  have hmert := sum_inv_prime_le hx
  have hKsq : K ^ 2 ≤ 2 * (1 + (Real.log (1 / lam)) ^ 2) := by
    dsimp only [K]; nlinarith [sq_nonneg (Real.log (1 / lam) - 1)]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log x := by linarith [Real.log_le_log (by norm_num) hx, Real.log_two_gt_d9]
  have h1 : (220 * (120 * K ^ 2) + 20 * (800 * K ^ 2)) / Real.log x = 42400 * K ^ 2 / Real.log x := by ring
  have h2 : 42400 * K ^ 2 / Real.log x ≤ 84800 / Real.log x + 84800 * ((Real.log (1 / lam)) ^ 2 / Real.log x) := by
    have : 42400 * K ^ 2 ≤ 84800 + 84800 * (Real.log (1 / lam)) ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right this hlogx.le
    have hrew : (84800 + 84800 * (Real.log (1 / lam)) ^ 2) / Real.log x =
        84800 / Real.log x + 84800 * ((Real.log (1 / lam)) ^ 2 / Real.log x) := by ring
    linarith
  have h3 : 84800 / Real.log x ≤ 169600 := by rw [div_le_iff₀ hlogx]; linarith
  have h4 : 0 ≤ (Real.log (1 / lam)) ^ 2 / Real.log x := by positivity
  change ∑ p ∈ primeSet x, 1 / (p : ℝ) ≤ Real.log (Real.log x) + 64 at hmert
  change _ ≤ (220 * (120 * K ^ 2) + 20 * (800 * K ^ 2)) / Real.log x at hab
  linarith

/-- Corollary: whenever `(log(1/λ))² ≤ log x`, `∑_{p ≤ x} w_λ(log p / log x)² / p ≤ log log x + I(λ) + O(1)`. -/
theorem prime_sum_w_lambda_sq_le_I_var_large_x :
    ∃ C_v : ℝ, 0 < C_v ∧
      ∀ {lam x : ℝ}, 0 < lam → lam ≤ 1 / 2 → 2 ≤ x → (Real.log (1 / lam)) ^ 2 ≤ Real.log x →
        ∑ p ∈ primeSet x, (w_lambda lam (Real.log (p : ℝ) / Real.log x)) ^ 2 / (p : ℝ) ≤
          Real.log (Real.log x) + I_var lam + C_v := by
  obtain ⟨C_v, hCv, h⟩ := prime_sum_w_lambda_sq_le_I_var
  refine ⟨2 * C_v, by positivity, fun {lam x} hlam0 hlam1 hx hbig => ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hratio : (Real.log (1 / lam)) ^ 2 / Real.log x ≤ 1 := (div_le_one hlogx).mpr hbig
  have h1 := h hlam0 hlam1 hx
  nlinarith

/-! ## 3. Uniform `lam_eff ≥ lam` Weight & Variance Helpers (Feeding `GenHarper*`) -/

/-- Uniform pointwise weight ceiling for all `lam_eff ≥ lam > 0` and `u ∈ (0, 1]`:
`|w_λ_eff(u)| ≤ 11 + Z_lam(λ)`. -/
theorem abs_w_lambda_le_uniform {lam lam_eff u : ℝ} (hlam : 0 < lam) (hle : lam ≤ lam_eff)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |w_lambda lam_eff u| ≤ 11 + Z_lam lam := by
  have hle0 : 0 < lam_eff := lt_of_lt_of_le hlam hle
  have hg := abs_le.mp (g_lambda_approx_uniform hle0 hu0 hu1)
  have hZ := Z_lam_anti hlam hle
  have hZ_nn : 0 ≤ Z_lam lam_eff := Z_lam_nonneg hle0
  have h2u : 0 ≤ 2 * u * (1 - u) ∧ 2 * u * (1 - u) ≤ 1 / 2 := ⟨by nlinarith, by nlinarith [sq_nonneg (u - 1 / 2)]⟩
  have habs_g : |g_lambda lam_eff u| ≤ 11 + Z_lam lam := by
    rw [abs_le]; constructor <;> nlinarith
  rw [← g_lambda_mul_exp_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he1 : Real.exp (-(lam_eff * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [abs_nonneg (g_lambda lam_eff u)]

/-- Small-`u` weight ceiling: when `u * (10 + 2 * Z_lam lam) ≤ 1`, `|w_λ_eff(u)| ≤ 2`. -/
theorem abs_w_lambda_small_u_le_two {lam lam_eff u : ℝ} (hlam : 0 < lam) (hle : lam ≤ lam_eff)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hsmall : u * (10 + 2 * Z_lam lam) ≤ 1) :
    |w_lambda lam_eff u| ≤ 2 := by
  have hle0 : 0 < lam_eff := lt_of_lt_of_le hlam hle
  have hg := abs_le.mp (g_lambda_approx_uniform hle0 hu0 hu1)
  have hZ := Z_lam_anti hlam hle
  have hZ_nn : 0 ≤ Z_lam lam_eff := Z_lam_nonneg hle0
  have h2uZ_nn : 0 ≤ 2 * u * (1 - u) * Z_lam lam_eff := mul_nonneg (by nlinarith) hZ_nn
  have h2uZ : 2 * u * (1 - u) * Z_lam lam_eff ≤ 2 * u * Z_lam lam := by
    calc 2 * u * (1 - u) * Z_lam lam_eff
        ≤ (2 * u) * Z_lam lam_eff := mul_le_mul_of_nonneg_right (by nlinarith) hZ_nn
      _ ≤ (2 * u) * Z_lam lam := mul_le_mul_of_nonneg_left hZ (by positivity)
  have habs_g : |g_lambda lam_eff u| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [← g_lambda_mul_exp_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he1 : Real.exp (-(lam_eff * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [abs_nonneg (g_lambda lam_eff u)]

/-- Uniform `lam_eff ≥ lam` prime-sum variance upper bound (for all `x ≥ 2`, `0 < lam ≤ lam_eff`):
`∑_{p ≤ x} w_{lam_eff}(log p / log x)² / p ≤ log log x + 64 + 30 * (10 + 2 * Z_lam lam)²`. -/
theorem prime_sum_w_lambda_sq_le_uniform {lam lam_eff x : ℝ} (hlam : 0 < lam) (hle : lam ≤ lam_eff)
    (hx : 2 ≤ x) :
    ∑ p ∈ primeSet x, (w_lambda lam_eff (Real.log (p : ℝ) / Real.log x)) ^ 2 / (p : ℝ) ≤
      Real.log (Real.log x) + 64 + 30 * (10 + 2 * Z_lam lam) ^ 2 := by
  have hle0 : 0 < lam_eff := lt_of_lt_of_le hlam hle
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set K := 10 + 2 * Z_lam lam
  have hK10 : 10 ≤ K := by dsimp only [K]; linarith [Z_lam_nonneg hlam]
  have hterm : ∀ p ∈ primeSet x,
      (w_lambda lam_eff (Real.log (p : ℝ) / Real.log x)) ^ 2 / (p : ℝ) ≤
        (1 : ℝ) / (p : ℝ) + (2 * K + K ^ 2) * (Real.log (p : ℝ) / (Real.log x * (p : ℝ))) := fun p hp => by
    have hpr := primeSet_prime x p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hpx : (p : ℝ) ≤ x := (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
      (Nat.floor_le (by linarith))
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    set u := Real.log (p : ℝ) / Real.log x
    have hu0 : 0 < u := div_pos hlp hlogx
    have hu1 : u ≤ 1 := (div_le_one hlogx).mpr (Real.log_le_log hp_pos hpx)
    have hg := abs_le.mp (g_lambda_approx_uniform hle0 hu0 hu1)
    have hZ := Z_lam_anti hlam hle
    have hZ_nn : 0 ≤ Z_lam lam_eff := Z_lam_nonneg hle0
    have h2uZ_nn : 0 ≤ 2 * u * (1 - u) * Z_lam lam_eff := mul_nonneg (by nlinarith) hZ_nn
    have h2uZ : 2 * u * (1 - u) * Z_lam lam_eff ≤ 2 * u * Z_lam lam := by
      calc 2 * u * (1 - u) * Z_lam lam_eff
          ≤ (2 * u) * Z_lam lam_eff := mul_le_mul_of_nonneg_right (by nlinarith) hZ_nn
        _ ≤ (2 * u) * Z_lam lam := mul_le_mul_of_nonneg_left hZ (by positivity)
    have habs_g : |g_lambda lam_eff u| ≤ 1 + u * K := by
      dsimp only [K]; rw [abs_le]; constructor <;> linarith
    have habs_w : |w_lambda lam_eff u| ≤ 1 + u * K := by
      rw [← g_lambda_mul_exp_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      have he1 : Real.exp (-(lam_eff * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [abs_nonneg (g_lambda lam_eff u)]
    have hsq : w_lambda lam_eff u ^ 2 ≤ 1 + (2 * K + K ^ 2) * u := by
      have h1 : |w_lambda lam_eff u| ^ 2 ≤ (1 + u * K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_w 2
      rw [sq_abs] at h1
      have hu2 : u ^ 2 ≤ u := by nlinarith
      nlinarith [sq_nonneg K]
    have hdiv := div_le_div_of_nonneg_right hsq hp_pos.le
    convert hdiv using 1; dsimp only [u]; field_simp [hp_pos.ne', hlogx.ne']
  have hsum2 : ∑ p ∈ primeSet x, Real.log (p : ℝ) / (Real.log x * (p : ℝ)) ≤ 14 := by
    have hrew : ∑ p ∈ primeSet x, Real.log (p : ℝ) / (Real.log x * (p : ℝ)) =
        (1 / Real.log x) * ∑ p ∈ primeSet x, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log x := by linarith [Real.log_le_log (by norm_num) hx, Real.log_two_gt_d9]
    have h1 := sum_log_div_prime_le hx
    calc (1 / Real.log x) * ∑ p ∈ primeSet x, Real.log (p : ℝ) / (p : ℝ)
        ≤ (1 / Real.log x) * (Real.log x + 6) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (1 / Real.log x) * (14 * Real.log x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 14 := by field_simp [hlogx.ne']
  calc ∑ p ∈ primeSet x, (w_lambda lam_eff (Real.log (p : ℝ) / Real.log x)) ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ primeSet x, ((1 : ℝ) / (p : ℝ) + (2 * K + K ^ 2) * (Real.log (p : ℝ) / (Real.log x * (p : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ = (∑ p ∈ primeSet x, (1 : ℝ) / (p : ℝ)) +
        (2 * K + K ^ 2) * ∑ p ∈ primeSet x, Real.log (p : ℝ) / (Real.log x * (p : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (Real.log (Real.log x) + 64) + (2 * K + K ^ 2) * 14 :=
        add_le_add (sum_inv_prime_le hx) (mul_le_mul_of_nonneg_left hsum2 (by positivity))
    _ ≤ Real.log (Real.log x) + 64 + 30 * K ^ 2 := by nlinarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `I_var_asymptotic` at `λ = 1/2`, `abs_w_lambda_le_uniform`, and
`prime_sum_w_lambda_sq_le_I_var` existence. -/
example :
    |I_var (1 / 2) - (1 / 3 : ℝ) * (Real.log (1 / (1 / 2 : ℝ))) ^ 2| ≤
      19 * Real.log (1 / (1 / 2 : ℝ)) + 255 ∧
    |w_lambda (1 / 2) (1 / 2)| ≤ 11 + Z_lam (1 / 2) ∧
    (∃ C_v : ℝ, 0 < C_v ∧
      ∀ {lam x : ℝ}, 0 < lam → lam ≤ 1 / 2 → 2 ≤ x →
        ∑ p ∈ primeSet x, (w_lambda lam (Real.log (p : ℝ) / Real.log x)) ^ 2 / (p : ℝ) ≤
          Real.log (Real.log x) + I_var lam + C_v * (1 + (Real.log (1 / lam)) ^ 2 / Real.log x)) :=
  ⟨I_var_asymptotic (by norm_num) le_rfl,
   abs_w_lambda_le_uniform (by norm_num) le_rfl (by norm_num) (by norm_num),
   prime_sum_w_lambda_sq_le_I_var⟩

end MultiscaleBulk.OptLambda
