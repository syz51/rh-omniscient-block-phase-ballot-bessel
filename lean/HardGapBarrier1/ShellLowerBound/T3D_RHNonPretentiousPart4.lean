/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib
import FormalMath.RiemannJensen.Analysis.ZetaBounds
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart3

set_option autoImplicit false

/-!
# Track 3D — Universal Euler-Product Bridge & Mertens II (`T3D_RHNonPretentiousPart4`)

Pure-Mathlib module (zero `sorry`, zero custom axioms) providing:
1. `prime_sum_LSeries_approx`: for any `1`-bounded `g : ℕ → ℂ` and `X ≥ 4`, `σ = 1 + 1 / log X`,
   `‖∑_{p ≤ X} g(p)/p - LSeries (fun n => g n * (Λ n / log n)) σ‖ ≤ 20`,
2. `mertens_second_approx`: `|∑_{p ≤ X} 1 / p - log log X| ≤ 22`,
3. `prime_sum_cos_eq_log_zeta`: `|∑_{p ≤ X} cos(t log p)/p - log ‖ζ(1 + 1/log X + it)‖| ≤ 20`,
4. `prime_sum_chi_eq_log_L`: `|∑_{p ≤ X} Re(χ(p) p^{-it})/p - log ‖L(1 + 1/log X + it, χ)‖| ≤ 20`.
-/

namespace HardGapBarrier1.ShellLowerBound

open Complex Real

/-- **Universal Euler-product prime-sum bridge (`prime_sum_LSeries_approx`):**
For ANY `1`-bounded `g : ℕ → ℂ` and `X ≥ 4`, with `σ = 1 + 1 / log X`,
`‖∑_{p ≤ X} g(p)/p - LSeries (fun n => g n * (Λ n / log n)) σ‖ ≤ 20`. -/
theorem prime_sum_LSeries_approx {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {X : ℝ} (hX : 4 ≤ X) :
    let σ : ℝ := 1 + 1 / Real.log X
    ‖(∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, g p / (p : ℂ)) -
      LSeries (fun n : ℕ => g n * ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) (σ : ℂ)‖ ≤ 20 := by
  intro σ
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX_pos]
  set f : ℕ → ℂ := fun n => g n * ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)
  have hsum_f : LSeriesSummable f (σ : ℂ) := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) (by simpa using hσ_gt1)
    dsimp only [f]
    rw [norm_mul, Complex.norm_real]
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ∧
        ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 := by
      rcases le_or_gt n 1 with hn | hn
      · interval_cases n <;> simp
      · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        exact ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog.le,
          (div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log⟩
    rw [Real.norm_of_nonneg hΛ.1]
    calc ‖g n‖ * (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ))
        ≤ 1 * 1 := mul_le_mul (hg n) hΛ.2 hΛ.1 zero_le_one
      _ = 1 := one_mul 1
  set P : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  have hsplit : LSeries f (σ : ℂ) =
      (∑ p ∈ P, LSeries.term f (σ : ℂ) p) +
      ∑' n : ℕ, Set.indicator (P : Set ℕ)ᶜ (LSeries.term f (σ : ℂ)) n := by
    unfold LSeries
    have hsub := hsum_f.sum_add_tsum_compl (s := P)
    rw [← hsub]; congr 1
    exact tsum_subtype (P : Set ℕ)ᶜ (LSeries.term f (σ : ℂ))
  rw [hsplit, show (∑ p ∈ P, g p / (p : ℂ)) - ((∑ p ∈ P, LSeries.term f (σ : ℂ) p) +
      ∑' n : ℕ, Set.indicator (P : Set ℕ)ᶜ (LSeries.term f (σ : ℂ)) n) =
      (∑ p ∈ P, (g p / (p : ℂ) - LSeries.term f (σ : ℂ) p)) -
      ∑' n : ℕ, Set.indicator (P : Set ℕ)ᶜ (LSeries.term f (σ : ℂ)) n by rw [Finset.sum_sub_distrib]; ring]
  have hhead : ‖∑ p ∈ P, (g p / (p : ℂ) - LSeries.term f (σ : ℂ) p)‖ ≤ 7 := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun p hp => ?_).trans (sum_prime_head_diff_le_seven hX)
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
    have hterm : LSeries.term f (σ : ℂ) p = g p / (((p : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [LSeries.term_of_ne_zero hpr.ne_zero]
      dsimp only [f]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, div_self hlogp, Complex.ofReal_one, mul_one,
        ← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg p)]
    rw [hterm, show g p / (p : ℂ) - g p / (((p : ℝ) ^ σ : ℝ) : ℂ) =
      g p * (((1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg p)
  have hcomp : ‖∑' n : ℕ, Set.indicator (P : Set ℕ)ᶜ (LSeries.term f (σ : ℂ)) n‖ ≤ 13 := by
    have hsum_c : Summable (fun n : ℕ => Set.indicator (P : Set ℕ)ᶜ (LSeries.term f (σ : ℂ)) n) :=
      Summable.of_norm_bounded hsum_f.norm fun n => by
        by_cases hnp : n ∈ P
        · rw [Set.indicator_of_notMem (by simpa using hnp), norm_zero]; exact norm_nonneg _
        · rw [Set.indicator_of_mem (by simpa using hnp)]
    have hbound : ∀ n : ℕ, ‖Set.indicator (P : Set ℕ)ᶜ (LSeries.term f (σ : ℂ)) n‖ ≤
        (if Nat.Prime n then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ))) +
        (if Nat.Prime n ∧ ⌊X⌋₊ < n then (1 : ℝ) / (n : ℝ) ^ σ else 0) := by
      intro n
      by_cases hnp : n ∈ P
      · rw [Set.indicator_of_notMem (by simpa using hnp), norm_zero]
        have h1 : 0 ≤ (if Nat.Prime n then (0 : ℝ)
            else ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ))) := by
          split_ifs
          · exact le_rfl
          · rcases le_or_gt n 1 with hn | hn
            · interval_cases n <;> simp
            · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
                (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
        have h2 : 0 ≤ (if Nat.Prime n ∧ ⌊X⌋₊ < n then (1 : ℝ) / (n : ℝ) ^ σ else 0) := by split_ifs <;> positivity
        linarith
      · rw [Set.indicator_of_mem (by simpa using hnp)]
        by_cases hpr : Nat.Prime n
        · have hgt : ⌊X⌋₊ < n := by
            by_contra hle; push Not at hle
            exact hnp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hle⟩, hpr⟩)
          simp only [hpr, hgt, and_self, ↓reduceIte, zero_add]
          rw [LSeries.term_of_ne_zero hpr.ne_zero]
          dsimp only [f]
          have hlogp : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, div_self hlogp, Complex.ofReal_one, mul_one,
            norm_div, Complex.norm_natCast_cpow_of_pos hpr.pos, Complex.ofReal_re]
          exact div_le_div_of_nonneg_right (hg n) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
        · simp only [hpr, false_and, ↓reduceIte, add_zero]
          rcases le_or_gt n 1 with hn | hn
          · interval_cases n <;> simp [f]
          · rw [LSeries.term_of_ne_zero (by omega)]
            dsimp only [f]
            rw [norm_div, norm_mul, Complex.norm_real,
              Complex.norm_natCast_cpow_of_pos (by omega : 0 < n), Complex.ofReal_re]
            have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
            rw [Real.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog.le)]
            calc ‖g n‖ * (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / (n : ℝ) ^ σ
                ≤ 1 * (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / (n : ℝ) ^ σ :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hg n)
                    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog.le)) (by positivity)
              _ = ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ)) := by ring
    have hs1 : Summable (fun n : ℕ => if Nat.Prime n then (0 : ℝ)
        else ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun n => by
        split_ifs
        · exact le_rfl
        · rcases le_or_gt n 1 with hn | hn
          · interval_cases n <;> simp
          · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))))
        (fun n => by
          split_ifs
          · positivity
          · rcases le_or_gt n 1 with hn | hn
            · interval_cases n <;> simp [Real.rpow_nonneg]
            · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
              calc ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ))
                  = (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / (n : ℝ) ^ σ := by ring
                _ ≤ 1 / (n : ℝ) ^ σ := div_le_div_of_nonneg_right ((div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log) (by positivity))
        (Real.summable_one_div_nat_rpow.mpr hσ_gt1)
    have hs2 : Summable (fun n : ℕ => if Nat.Prime n ∧ ⌊X⌋₊ < n then (1 : ℝ) / (n : ℝ) ^ σ else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity])
        (Real.summable_one_div_nat_rpow.mpr hσ_gt1)
    calc ‖∑' n : ℕ, Set.indicator (P : Set ℕ)ᶜ (LSeries.term f (σ : ℂ)) n‖
        ≤ ∑' n : ℕ, ‖Set.indicator (P : Set ℕ)ᶜ (LSeries.term f (σ : ℂ)) n‖ := norm_tsum_le_tsum_norm hsum_c.norm
      _ ≤ ∑' n : ℕ, ((if Nat.Prime n then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ))) +
            (if Nat.Prime n ∧ ⌊X⌋₊ < n then (1 : ℝ) / (n : ℝ) ^ σ else 0)) :=
          hsum_c.norm.tsum_le_tsum hbound (hs1.add hs2)
      _ = (∑' n : ℕ, if Nat.Prime n then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ))) +
          (∑' n : ℕ, if Nat.Prime n ∧ ⌊X⌋₊ < n then (1 : ℝ) / (n : ℝ) ^ σ else 0) := hs1.tsum_add hs2
      _ ≤ 1 + 12 := add_le_add (sum_nonprime_vonMangoldt_le_one hσ_gt1) (sum_prime_tail_le_twelve hX)
      _ = 13 := by norm_num
  calc ‖(∑ p ∈ P, (g p / (p : ℂ) - LSeries.term f (σ : ℂ) p)) -
          ∑' n : ℕ, Set.indicator (P : Set ℕ)ᶜ (LSeries.term f (σ : ℂ)) n‖
      ≤ ‖∑ p ∈ P, (g p / (p : ℂ) - LSeries.term f (σ : ℂ) p)‖ +
        ‖∑' n : ℕ, Set.indicator (P : Set ℕ)ᶜ (LSeries.term f (σ : ℂ)) n‖ := norm_sub_le _ _
    _ ≤ 7 + 13 := add_le_add hhead hcomp
    _ = 20 := by norm_num

/-- **Mertens' second theorem (`mertens_second_approx`):**
`|∑_{p ≤ X} 1 / p - Real.log (Real.log X)| ≤ 22` for `X ≥ 4`. -/
theorem mertens_second_approx {X : ℝ} (hX : 4 ≤ X) :
    |(∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X)| ≤ 22 := by
  have hlogX_gt1 : 1 < Real.log X := by
    have : Real.exp 1 < X := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  have hlogX_pos : 0 < Real.log X := by linarith
  set σ : ℝ := 1 + 1 / Real.log X
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX_pos]
  have hbridge := prime_sum_LSeries_approx (g := fun _ => (1 : ℂ)) (fun _ => by simp) hX
  have hre : |(∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (riemannZeta (σ : ℂ)).re| ≤ 20 := by
    have h1 : ((∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℂ) / (p : ℂ)) -
        LSeries (fun n : ℕ => (1 : ℂ) * ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) (σ : ℂ)).re =
        (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (riemannZeta (σ : ℂ)).re := by
      have heqL : LSeries (fun n : ℕ => (1 : ℂ) * ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) (σ : ℂ) =
          LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℂ) / Real.log (n : ℝ))) (σ : ℂ) := by
        congr 1; funext n; simp [Complex.ofReal_div]
      have hre_L : (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℂ) / Real.log (n : ℝ))) (σ : ℂ)).re =
          Real.log (riemannZeta (σ : ℂ)).re := by
        have hexp := riemannZeta_eq_exp_LSeries (s := (σ : ℂ)) (by simpa using hσ_gt1)
        have hpos : 0 < (riemannZeta (σ : ℂ)).re := lt_trans zero_lt_one (RiemannJensen.one_lt_re_riemannZeta hσ_gt1)
        have him0 : (riemannZeta (σ : ℂ)).im = 0 := by
          rw [← Complex.conj_eq_iff_im, ← riemannZeta_conj, Complex.conj_ofReal]
        have hnorm : ‖riemannZeta (σ : ℂ)‖ = (riemannZeta (σ : ℂ)).re := by
          rw [Complex.norm_eq_sqrt_sq_add_sq, him0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos.le]
        have := congrArg (fun z : ℂ => Real.log ‖z‖) hexp
        simpa [Complex.norm_exp, Real.log_exp, hnorm] using this
      rw [Complex.sub_re, heqL, hre_L]
      congr 1
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun p _ => by
        rw [show (1 : ℂ) / (p : ℂ) = (((1 : ℝ) / (p : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [← h1]; exact (Complex.abs_re_le_norm _).trans hbridge
  have hzeta_ge : Real.log X ≤ (riemannZeta (σ : ℂ)).re := by
    rw [RiemannJensen.re_riemannZeta_eq_tsum_one_div_rpow hσ_gt1]
    have hsum_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using Real.summable_one_div_nat_rpow.mpr hσ_gt1
    have hcomp := AntitoneOn.integral_le_tsum_comp_add (f := fun x : ℝ => x ^ (-σ)) 1
      ((Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -σ ≤ 0)).mono
        (Set.Ici_subset_Ioi.mpr zero_lt_one))
      hsum_rpow (fun t ht => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt ht)) _)
    rw [Nat.cast_one, integral_Ioi_rpow_of_lt (by linarith : -σ < -1) zero_lt_one] at hcomp
    have hrew : -(1 : ℝ) ^ (-σ + 1) / (-σ + 1) = Real.log X := by
      rw [Real.one_rpow]; dsimp only [σ]; field_simp [hlogX_pos.ne']; ring
    rw [hrew] at hcomp
    have htsum_eq : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) = ∑' n : ℕ, 1 / (n : ℝ) ^ σ := by
      rw [← Summable.sum_add_tsum_nat_add 1 (Real.summable_one_div_nat_rpow.mpr hσ_gt1)]
      simp only [Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow (by linarith : σ ≠ 0), div_zero, zero_add]
      refine tsum_congr fun n => ?_
      rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
    linarith
  have hzeta_le : (riemannZeta (σ : ℂ)).re ≤ 2 * Real.log X := by
    have h := RiemannJensen.re_riemannZeta_le_div_sub_one hσ_gt1
    have hrew : σ / (σ - 1) = Real.log X + 1 := by dsimp only [σ]; field_simp [hlogX_pos.ne']; ring
    linarith
  have hlog_diff : |Real.log (riemannZeta (σ : ℂ)).re - Real.log (Real.log X)| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [Real.log_le_log hlogX_pos hzeta_ge]
    · have h1 := Real.log_le_log (lt_of_lt_of_le hlogX_pos hzeta_ge) hzeta_le
      rw [Real.log_mul (by norm_num) hlogX_pos.ne'] at h1
      linarith [Real.log_two_lt_d9]
  linarith [abs_sub_le (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (Real.log (riemannZeta (σ : ℂ)).re) (Real.log (Real.log X))]

/-- **Prime cosine sum bridge (`prime_sum_cos_eq_log_zeta`):**
`|∑_{p ≤ X} cos(t log p)/p - log ‖ζ(1 + 1/log X + it)‖| ≤ 20` for `X ≥ 4`. -/
theorem prime_sum_cos_eq_log_zeta {X : ℝ} (hX : 4 ≤ X) (t : ℝ) :
    let σ : ℝ := 1 + 1 / Real.log X
    |(∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)) -
      Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| ≤ 20 := by
  intro σ
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX_pos]
  set g : ℕ → ℂ := fun n => if n = 0 then 0 else (n : ℂ) ^ (-(t : ℂ) * I)
  have hg : ∀ n, ‖g n‖ ≤ 1 := fun n => by
    dsimp only [g]; split_ifs with hn
    · simp
    · rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn)]
      simp
  have hbridge := prime_sum_LSeries_approx hg hX
  have hre : ((∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, g p / (p : ℂ)) -
      LSeries (fun n : ℕ => g n * ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) (σ : ℂ)).re =
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)) -
      Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ := by
    rw [Complex.sub_re]; congr 1
    · rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hgp : g p = Complex.exp ((-(t * Real.log (p : ℝ)) : ℝ) * I) := by
        dsimp only [g]; simp only [hpr.ne_zero, ↓reduceIte]
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpr.ne_zero),
          ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
        congr 1; push_cast; ring
      rw [hgp, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · have heqL : LSeries (fun n : ℕ => g n * ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) (σ : ℂ) =
          LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℂ) / Real.log (n : ℝ))) ((σ : ℂ) + (t : ℂ) * I) := by
        unfold LSeries; refine tsum_congr fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
          dsimp only [g]; simp only [hn, ↓reduceIte, Complex.ofReal_div]
          rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
            show -(t : ℂ) * I = -((t : ℂ) * I) by ring, Complex.cpow_neg]
          ring
      rw [heqL]
      have hexp := riemannZeta_eq_exp_LSeries (s := (σ : ℂ) + (t : ℂ) * I) (by simp; linarith)
      have := congrArg (fun z : ℂ => Real.log ‖z‖) hexp
      simpa [Complex.norm_exp, Real.log_exp] using this
  rw [← hre]; exact (Complex.abs_re_le_norm _).trans hbridge

/-- **Prime character sum bridge (`prime_sum_chi_eq_log_L`):**
`|∑_{p ≤ X} Re(χ(p) p^{-it})/p - log ‖L(1 + 1/log X + it, χ)‖| ≤ 20` for `X ≥ 4`. -/
theorem prime_sum_chi_eq_log_L {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hX : 4 ≤ X) (t : ℝ) :
    let σ : ℝ := 1 + 1 / Real.log X
    |(∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (χ p * (p : ℂ) ^ (-(t : ℂ) * I)).re / (p : ℝ)) -
      Real.log ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖| ≤ 20 := by
  intro σ
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX_pos]
  set g : ℕ → ℂ := fun n => if n = 0 then 0 else χ n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hg : ∀ n, ‖g n‖ ≤ 1 := fun n => by
    dsimp only [g]; split_ifs with hn
    · simp
    · rw [norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn)]
      simpa using χ.norm_le_one n
  have hbridge := prime_sum_LSeries_approx hg hX
  have hre : ((∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, g p / (p : ℂ)) -
      LSeries (fun n : ℕ => g n * ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) (σ : ℂ)).re =
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (χ p * (p : ℂ) ^ (-(t : ℂ) * I)).re / (p : ℝ)) -
      Real.log ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ := by
    rw [Complex.sub_re]; congr 1
    · rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      dsimp only [g]; simp only [hpr.ne_zero, ↓reduceIte]
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    · have heqL : LSeries (fun n : ℕ => g n * ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) (σ : ℂ) =
          LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / Real.log (n : ℝ)) ((σ : ℂ) + (t : ℂ) * I) := by
        unfold LSeries; refine tsum_congr fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
          dsimp only [g]; simp only [hn, ↓reduceIte, Complex.ofReal_div]
          rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
            show -(t : ℂ) * I = -((t : ℂ) * I) by ring, Complex.cpow_neg]
          ring
      rw [heqL]
      have hre_gt : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simp; linarith
      rw [DirichletCharacter.LFunction_eq_LSeries χ hre_gt]
      have hexp := DirichletCharacter.LSeries_eq_exp_LSeries χ hre_gt
      have := congrArg (fun z : ℂ => Real.log ‖z‖) hexp
      simpa [Complex.norm_exp, Real.log_exp] using this
  rw [← hre]; exact (Complex.abs_re_le_norm _).trans hbridge

/-- Non-vacuity witness for `T3D_RHNonPretentiousPart4`. -/
example : |(∑ p ∈ (Finset.Icc 1 ⌊(4 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log 4)| ≤ 22 :=
  mertens_second_approx le_rfl

end HardGapBarrier1.ShellLowerBound
