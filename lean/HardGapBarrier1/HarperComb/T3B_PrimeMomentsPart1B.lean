/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart1A
import HardGapBarrier1.LandauGonek.T3A_BFMShiftedMoment

/-!
# Track 3B — `ccPrimeSum` Prime-Power Split & Truncated Exponential (`T3B_PrimeMomentsPart1B`)

Pure-Mathlib prime-power decomposition of `-ccPrimeSum x lam t` and holomorphic truncated
exponential inequality (`BFM` Lem. 2.4):
1. `ccPrimePoly` & `ccPrimeSqPoly` + `neg_ccPrimeSum_le`:
   `-ccPrimeSum x lam t ≤ (ccPrimePoly x lam (1/2 + it)).re + (ccPrimeSqPoly x lam (1/2 + it)).re + 6`.
2. `truncExp` + `exp_two_re_le_truncExp_sq`:
   for `2 ≤ R` and `‖z‖ ≤ R / 10`, `exp (2 z.re) ≤ exp (2 exp (-R/2)) * ‖truncExp R z‖²`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Prime-Power Split of `ccPrimeSum` -/

/-- Prime-only holomorphic Dirichlet polynomial in `-ccPrimeSum x lam t`:
`∑_{p ≤ x} (-w_λ(log p / log x)) * p^{-s}`. -/
def ccPrimePoly (x lam : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
    ((-w_lambda lam (Real.log (p : ℝ) / Real.log x) : ℝ) : ℂ) * (p : ℂ) ^ (-s)

/-- Prime-square holomorphic Dirichlet polynomial in `-ccPrimeSum x lam t`:
`∑_{p ≤ √x} (-(1/2) w_λ(2 log p / log x)) * (p^2)^{-s}`. -/
def ccPrimeSqPoly (x lam : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.Icc 2 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
    ((-(w_lambda lam (2 * Real.log (p : ℝ) / Real.log x) / 2) : ℝ) : ℂ) * ((p ^ 2 : ℕ) : ℂ) ^ (-s)

/-- Helper: `((n : ℂ) ^ (-(1/2 + i t))).re = cos (t log n) / √n` for `n ≥ 1`. -/
lemma re_natCast_cpow_neg_half_add_I (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ((n : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re =
      Real.cos (t * Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  have harg : (Real.log (n : ℝ) : ℂ) * -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((-(Real.log (n : ℝ) / 2) : ℝ) : ℂ) + ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, Real.cos_neg]
  have hinv : Real.exp (-(Real.log (n : ℝ) / 2)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]; congr 2; ring
  rw [hinv, div_eq_inv_mul]

/-- Bound on proper higher prime powers `p^r` (`r ≥ 3`): `∑_{n ∈ Icc 2 N, p^r, r ≥ 3} 1 / (r √n) ≤ 6`. -/
lemma sum_higher_primePow_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 2 N).filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n ∧ ∀ p : ℕ, Nat.Prime p → n ≠ p ^ 2),
      (Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) ≤ 6 := by
  set H := (Finset.Icc 2 N).filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n ∧ ∀ p : ℕ, Nat.Prime p → n ≠ p ^ 2)
  set φ : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac - 3)
  set box : Finset (ℕ × ℕ) := Finset.Icc 2 (N + 2) ×ˢ Finset.range (N + 2)
  have hmaps : ∀ n ∈ H, φ n ∈ box := fun n hn => by
    obtain ⟨hnIcc, hpp, _, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, r, hp, hr0, hpr⟩ := (isPrimePow_nat_iff n).mp hpp
    have hmf : n.minFac = p := by rw [← hpr, LandauGonek.minFac_prime_pow hp (by omega)]
    have hfac : n.factorization p = r := by rw [← hpr, hp.factorization_pow]; simp
    have hp_le : p ≤ N + 2 := by
      have : p ≤ p ^ r := Nat.le_self_pow (by omega) p
      have : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
      omega
    have hr_lt : r - 3 < N + 2 := by
      have : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
      have : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
      have : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
      omega
    simp only [box, φ, hmf, hfac, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨hp.two_le, hp_le⟩, hr_lt⟩
  have hge3_of_H : ∀ {n p r : ℕ}, n ∈ H → Nat.Prime p → 0 < r → p ^ r = n → 3 ≤ r := by
    intro n p r hn hp hr0 hpr
    obtain ⟨_, _, hnotp, hnot2⟩ := Finset.mem_filter.mp hn
    by_contra hlt; push Not at hlt
    have hr12 : r = 1 ∨ r = 2 := by omega
    rcases hr12 with rfl | rfl
    · rw [pow_one] at hpr; exact hnotp (hpr ▸ hp)
    · exact hnot2 p hp hpr.symm
  have hinj : Set.InjOn φ (H : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq => by
    obtain ⟨_, hpp₁, _, _⟩ := Finset.mem_filter.mp hn₁
    obtain ⟨_, hpp₂, _, _⟩ := Finset.mem_filter.mp hn₂
    obtain ⟨p₁, r₁, hp₁, hr₁, hpr₁⟩ := (isPrimePow_nat_iff n₁).mp hpp₁
    obtain ⟨p₂, r₂, hp₂, hr₂, hpr₂⟩ := (isPrimePow_nat_iff n₂).mp hpp₂
    have hr1_ge : 3 ≤ r₁ := hge3_of_H hn₁ hp₁ hr₁ hpr₁
    have hr2_ge : 3 ≤ r₂ := hge3_of_H hn₂ hp₂ hr₂ hpr₂
    have hmf₁ : n₁.minFac = p₁ := by rw [← hpr₁, LandauGonek.minFac_prime_pow hp₁ (by omega)]
    have hmf₂ : n₂.minFac = p₂ := by rw [← hpr₂, LandauGonek.minFac_prime_pow hp₂ (by omega)]
    have hfac₁ : n₁.factorization p₁ = r₁ := by rw [← hpr₁, hp₁.factorization_pow]; simp
    have hfac₂ : n₂.factorization p₂ = r₂ := by rw [← hpr₂, hp₂.factorization_pow]; simp
    simp only [φ, hmf₁, hmf₂, hfac₁, hfac₂, Prod.mk.injEq] at heq
    rw [← hpr₁, ← hpr₂, heq.1, show r₁ = r₂ by omega]
  have hterm : ∀ n ∈ H,
      (Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) ≤
        ((1 / 3 : ℝ) * (1 / ((φ n).1 : ℝ) ^ (3 / 2 : ℝ))) * (1 / Real.sqrt 2) ^ (φ n).2 := fun n hn => by
    obtain ⟨_, hpp, _, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, r, hp, hr0, hpr⟩ := (isPrimePow_nat_iff n).mp hpp
    have hr3 : 3 ≤ r := hge3_of_H hn hp hr0 hpr
    have hmf : n.minFac = p := by rw [← hpr, LandauGonek.minFac_prime_pow hp (by omega)]
    have hfac : n.factorization p = r := by rw [← hpr, hp.factorization_pow]; simp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hΛdiv : Λ n / Real.log (n : ℝ) = 1 / (r : ℝ) := by
      rw [← hpr, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
      field_simp [hlogp.ne', (show (r : ℝ) ≠ 0 by positivity)]
    have hr_le : 1 / (r : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr3)
    have hsqrt_ge : (p : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt 2 ^ (r - 3) ≤ Real.sqrt (n : ℝ) := by
      have h1 : Real.sqrt (n : ℝ) = (p : ℝ) ^ ((r : ℝ) * (1 / 2 : ℝ)) := by
        rw [← hpr, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) r,
          ← Real.rpow_mul hp_pos.le]
      rw [h1]
      have hexp : (r : ℝ) * (1 / 2 : ℝ) = (3 / 2 : ℝ) + ((r - 3 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
        rw [Nat.cast_sub hr3]; push_cast; ring
      rw [hexp, Real.rpow_add hp_pos, mul_comm (((r - 3 : ℕ) : ℝ)) (1 / 2 : ℝ),
        Real.rpow_mul hp_pos.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hp2_r) (r - 3))
        (Real.rpow_nonneg hp_pos.le _)
    have hinv_sqrt : 1 / Real.sqrt (n : ℝ) ≤
        (1 / (p : ℝ) ^ (3 / 2 : ℝ)) * (1 / Real.sqrt 2) ^ (r - 3) := by
      rw [one_div_pow, one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) hsqrt_ge
    simp only [φ, hmf, hfac]
    rw [hΛdiv, div_eq_mul_one_div]
    calc (1 / (r : ℝ)) * (1 / Real.sqrt (n : ℝ))
        ≤ (1 / 3) * ((1 / (p : ℝ) ^ (3 / 2 : ℝ)) * (1 / Real.sqrt 2) ^ (r - 3)) :=
          mul_le_mul hr_le hinv_sqrt (by positivity) (by norm_num)
      _ = (1 / 3 * (1 / (p : ℝ) ^ (3 / 2 : ℝ))) * (1 / Real.sqrt 2) ^ (r - 3) := by ring
  have hsum_p : ∑ p ∈ Finset.Icc 2 (N + 2), (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    have htel_step : ∀ m : ℕ, 2 ≤ m →
        (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
      have hsm : Real.sqrt ((m - 1 : ℕ) : ℝ) < Real.sqrt (m : ℝ) :=
        Real.sqrt_lt_sqrt hm1_pos.le (by rw [hcast]; linarith)
      have hdiff : Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) =
          1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
        have hpos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by positivity
        rw [eq_div_iff hpos.ne']
        nlinarith [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le, hcast]
      have hge : 1 / (2 * Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) := by
        rw [hdiff]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have h32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
      rw [h32]
      have hsub_eq : 2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
          2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by
        field_simp [(Real.sqrt_pos.mpr hm1_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne']
      rw [hsub_eq]
      have hden_le : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        calc _ ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
              mul_le_mul_of_nonneg_right hsm.le (Real.sqrt_nonneg _)
          _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      calc 1 / ((m : ℝ) * Real.sqrt (m : ℝ))
          = (2 * (1 / (2 * Real.sqrt (m : ℝ)))) / (m : ℝ) := by field_simp [(Real.sqrt_pos.mpr hm_pos).ne', hm_pos.ne']
        _ ≤ (2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ))) / (m : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hge (by norm_num)) hm_pos.le
        _ ≤ (2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ))) /
              (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hden_le
    calc ∑ p ∈ Finset.Icc 2 (N + 2), (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ)
        ≤ ∑ p ∈ Finset.Icc 2 (N + 2), 2 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) :=
          Finset.sum_le_sum fun p hp => htel_step p (Finset.mem_Icc.mp hp).1
      _ = 2 * ∑ p ∈ Finset.Icc 2 (N + 2), (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * (1 / Real.sqrt 1 - 1 / Real.sqrt ((N + 2 : ℕ) : ℝ)) := by
          congr 1
          have hsh : ∑ p ∈ Finset.Icc 2 (N + 2), (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) =
              -(∑ k ∈ Finset.Ico 1 (N + 2), (1 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun p _ => p - 1) ?_ ?_ ?_ ?_
            · intro p hp; rw [Finset.mem_Icc] at hp; rw [Finset.mem_Ico]; omega
            · intro p₁ hp₁ p₂ hp₂ h; rw [Finset.mem_Icc] at hp₁ hp₂; omega
            · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
            · intro p hp; rw [Finset.mem_Icc] at hp; rw [show p - 1 + 1 = p by omega]; ring
          rw [hsh, Finset.sum_Ico_sub (f := fun k : ℕ => 1 / Real.sqrt (k : ℝ)) (by omega)]
          simp
      _ ≤ 4 := by rw [Real.sqrt_one]; linarith [show (0 : ℝ) ≤ 1 / Real.sqrt ((N + 2 : ℕ) : ℝ) by positivity]
  have hsum_j : ∑ j ∈ Finset.range (N + 2), (1 / Real.sqrt 2) ^ j ≤ 4 := by
    set q : ℝ := 1 / Real.sqrt 2
    have hq0 : 0 ≤ q := by positivity
    have hsq2' : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hq_le : q ≤ 3 / 4 := by dsimp only [q]; rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    have hq_lt1 : q < 1 := by linarith
    rw [geom_sum_eq hq_lt1.ne]
    have h1 : (q ^ (N + 2) - 1) / (q - 1) = (1 - q ^ (N + 2)) / (1 - q) := by
      have hne : 1 - q ≠ 0 := by linarith
      have hne' : q - 1 ≠ 0 := by linarith
      field_simp [hne, hne']; ring
    rw [h1]
    have hnum : 1 - q ^ (N + 2) ≤ 1 := by linarith [pow_nonneg hq0 (N + 2)]
    calc (1 - q ^ (N + 2)) / (1 - q) ≤ 1 / (1 / 4 : ℝ) := div_le_div₀ zero_le_one hnum (by norm_num) (by linarith)
      _ = 4 := by norm_num
  set Fφ : ℕ × ℕ → ℝ := fun t => ((1 / 3 : ℝ) * (1 / (t.1 : ℝ) ^ (3 / 2 : ℝ))) * (1 / Real.sqrt 2) ^ t.2
  calc ∑ n ∈ H, (Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)
      ≤ ∑ n ∈ H, Fφ (φ n) := Finset.sum_le_sum hterm
    _ = ∑ t ∈ H.image φ, Fφ t := (Finset.sum_image (f := Fφ) hinj).symm
    _ ≤ ∑ t ∈ box, Fφ t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by dsimp only [Fφ]; positivity
    _ = (1 / 3 : ℝ) * ((∑ p ∈ Finset.Icc 2 (N + 2), (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ)) *
          (∑ j ∈ Finset.range (N + 2), (1 / Real.sqrt 2) ^ j)) := by
        dsimp only [Fφ]
        rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (1 / 3 : ℝ) * (4 * 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsum_p hsum_j (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)) (by norm_num)
    _ ≤ 6 := by norm_num

/-- **Prime-Power Split of `-ccPrimeSum x lam t`:**
For `2 ≤ x`, `lambda_unit ≤ lam`, and any `t : ℝ`,
`-ccPrimeSum x lam t ≤ (ccPrimePoly x lam (1/2 + it)).re + (ccPrimeSqPoly x lam (1/2 + it)).re + 6`. -/
theorem neg_ccPrimeSum_le {x lam : ℝ} (hx : 2 ≤ x) (hlam : lambda_unit ≤ lam) (t : ℝ) :
    -HadamardBFH.ccPrimeSum x lam t ≤
      (ccPrimePoly x lam (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
      (ccPrimeSqPoly x lam (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re + 6 := by
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlam_pos : 0 < lam := lt_of_lt_of_le lambda_unit_pos hlam
  unfold HadamardBFH.ccPrimeSum
  rw [← Finset.sum_neg_distrib]
  set f : ℕ → ℝ := fun n =>
    -((Λ n / Real.log (n : ℝ)) * w_lambda lam (Real.log (n : ℝ) / Real.log x) *
      (Real.cos (t * Real.log (n : ℝ)) / Real.sqrt (n : ℝ)))
  have hpp_only : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, f n =
      ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter IsPrimePow, f n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 ⌊x⌋₊) IsPrimePow]
    have h0 : ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun n => ¬IsPrimePow n), f n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        simp [f, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2]
    rw [h0, add_zero]
  rw [hpp_only]
  set P1 := (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime
  set P2 := ((Finset.Icc 2 ⌊x⌋₊).filter IsPrimePow).filter (fun n => ¬Nat.Prime n ∧ ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2)
  set P3 := (Finset.Icc 2 ⌊x⌋₊).filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n ∧ ∀ p : ℕ, Nat.Prime p → n ≠ p ^ 2)
  have hpart : (Finset.Icc 2 ⌊x⌋₊).filter IsPrimePow = P1 ∪ (P2 ∪ P3) := by
    ext n; simp only [P1, P2, P3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hIcc, hpp⟩
      by_cases hpr : Nat.Prime n
      · exact Or.inl ⟨hIcc, hpr⟩
      · by_cases hsq : ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2
        · exact Or.inr (Or.inl ⟨⟨hIcc, hpp⟩, hpr, hsq⟩)
        · push Not at hsq; exact Or.inr (Or.inr ⟨hIcc, hpp, hpr, hsq⟩)
    · rintro (⟨hIcc, hpr⟩ | ⟨⟨hIcc, hpp⟩, _, _⟩ | ⟨hIcc, hpp, _, _⟩)
      · exact ⟨hIcc, hpr.isPrimePow⟩
      · exact ⟨hIcc, hpp⟩
      · exact ⟨hIcc, hpp⟩
  have hd23 : Disjoint P2 P3 := by
    rw [Finset.disjoint_left]; intro n hn2 hn3
    obtain ⟨_, _, p, hp, heq⟩ := Finset.mem_filter.mp hn2
    exact (Finset.mem_filter.mp hn3).2.2.2 p hp heq
  have hd1 : Disjoint P1 (P2 ∪ P3) := by
    rw [Finset.disjoint_left]; intro n hn1 hn23
    have hpr := (Finset.mem_filter.mp hn1).2
    rcases Finset.mem_union.mp hn23 with hn2 | hn3
    · exact (Finset.mem_filter.mp hn2).2.1 hpr
    · exact (Finset.mem_filter.mp hn3).2.2.1 hpr
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd23]
  have h1 : ∑ n ∈ P1, f n = (ccPrimePoly x lam (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by
    unfold ccPrimePoly; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
    rw [Complex.re_ofReal_mul, re_natCast_cpow_neg_half_add_I p hpr.pos t]
    simp only [f, ArithmeticFunction.vonMangoldt_apply_prime hpr, div_self hlp, one_mul]; ring
  have h2 : ∑ n ∈ P2, f n = (ccPrimeSqPoly x lam (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by
    unfold ccPrimeSqPoly; rw [Complex.re_sum]; symm
    refine Finset.sum_bij (fun p _ => p ^ 2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpIcc, hpr⟩ := Finset.mem_filter.mp hp
      have hp_le : (p : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hpIcc).2) (Nat.floor_le (Real.sqrt_nonneg _))
      have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ x := by
        rw [Nat.cast_pow]
        calc (p : ℝ) ^ 2 ≤ Real.sqrt x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 2
          _ = x := Real.sq_sqrt (by linarith)
      simp only [P2, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨by nlinarith [hpr.two_le], Nat.le_floor hp2_le⟩, hpr.isPrimePow.pow (by omega)⟩,
        fun hpr2 => ?_, p, hpr, rfl⟩
      have hdiv := (Nat.prime_def_lt.mp hpr2).2 p (by nlinarith [hpr.two_le]) (dvd_pow_self p (by omega))
      exact hpr.ne_one hdiv
    · intro p₁ _ p₂ _ heq; exact Nat.pow_left_injective (by omega : 2 ≠ 0) heq
    · intro n hn
      obtain ⟨hn1, _, p, hpr, hpeq⟩ := Finset.mem_filter.mp hn
      subst hpeq
      have hnIcc := (Finset.mem_filter.mp hn1).1
      have hp2_le : (p : ℝ) ^ 2 ≤ x := by
        have : ((p ^ 2 : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hnIcc).2) (Nat.floor_le (by linarith))
        simpa using this
      have hp_le : (p : ℝ) ≤ Real.sqrt x := (Real.le_sqrt (Nat.cast_nonneg _) (by linarith)).mpr hp2_le
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hp_le⟩, hpr⟩, rfl⟩
    · intro p hp
      have hpr := (Finset.mem_filter.mp hp).2
      have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      rw [Complex.re_ofReal_mul, re_natCast_cpow_neg_half_add_I (p ^ 2) (by nlinarith [hpr.two_le]) t]
      simp only [f, ArithmeticFunction.vonMangoldt_apply_pow (by omega : 2 ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow, Real.log_pow]
      have hdiv : Real.log (p : ℝ) / ((2 : ℕ) * Real.log (p : ℝ)) = 1 / 2 := by
        push_cast; field_simp [hlp]
      rw [hdiv]; push_cast; ring
  have h3 : ∑ n ∈ P3, f n ≤ 6 := by
    calc ∑ n ∈ P3, f n ≤ ∑ n ∈ P3, (Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hnIcc, _, _, _⟩ := Finset.mem_filter.mp hn
          obtain ⟨hn2, hnx⟩ := Finset.mem_Icc.mp hnIcc
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hnx_r : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (Nat.floor_le (by linarith))
          have hu0 : 0 < Real.log (n : ℝ) / Real.log x := div_pos hlogn hL
          have hu1 : Real.log (n : ℝ) / Real.log x ≤ 1 := (div_le_one hL).mpr (Real.log_le_log hn_pos hnx_r)
          have hw0 : 0 ≤ w_lambda lam (Real.log (n : ℝ) / Real.log x) := w_lambda_nonneg hlam_pos hu0 hu1
          have hw1 : w_lambda lam (Real.log (n : ℝ) / Real.log x) ≤ 1 :=
            HadamardBFH.w_lambda_le_one_of_ge_lambda_unit hlam hu0 hu1
          refine (le_abs_self (f n)).trans ?_
          dsimp only [f]
          rw [abs_neg, abs_mul, abs_mul, abs_div, abs_div,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hlogn,
            abs_of_nonneg hw0, abs_of_pos (Real.sqrt_pos.mpr hn_pos)]
          calc (Λ n / Real.log n) * w_lambda lam (Real.log n / Real.log x) * (|Real.cos (t * Real.log n)| / Real.sqrt n)
              ≤ (Λ n / Real.log n) * 1 * (1 / Real.sqrt n) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hw1 (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogn.le)
                · exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
                · positivity
                · positivity
            _ = (Λ n / Real.log n) / Real.sqrt n := by ring
      _ ≤ 6 := sum_higher_primePow_le ⌊x⌋₊
  linarith

/-! ## 2. Holomorphic Truncated Exponential Inequality (`BFM` Lem. 2.4) -/

/-- Holomorphic truncated exponential `E_R(z) = ∑_{d=0}^R z^d / d!`. -/
def truncExp (R : ℕ) (z : ℂ) : ℂ :=
  ∑ d ∈ Finset.range (R + 1), z ^ d / (Nat.factorial d : ℂ)

/-- Elementary Stirling lower bound: `(n : ℝ) ^ n / Real.exp n ≤ (n ! : ℝ)` for all `n : ℕ`. -/
lemma pow_div_exp_le_factorial (n : ℕ) :
    (n : ℝ) ^ n / Real.exp (n : ℝ) ≤ (Nat.factorial n : ℝ) := by
  rw [div_le_iff₀ (Real.exp_pos _)]
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hfac_pos] at h
  linarith

/-- **Holomorphic Truncated Exponential Bound (`BFM` Lem. 2.4):**
For `2 ≤ R` and `‖z‖ ≤ R / 10`,
`exp (2 * z.re) ≤ exp (2 * exp (-(R : ℝ) / 2)) * ‖truncExp R z‖²`. -/
theorem exp_two_re_le_truncExp_sq {R : ℕ} (hR : 2 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ (R : ℝ) / 10) :
    Real.exp (2 * z.re) ≤ Real.exp (2 * Real.exp (-(R : ℝ) / 2)) * ‖truncExp R z‖ ^ 2 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hhs : HasSum (fun d : ℕ => z ^ d / (Nat.factorial d : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hsumm : Summable (fun d : ℕ => z ^ d / (Nat.factorial d : ℂ)) := hhs.summable
  have hrem_eq : Complex.exp z - truncExp R z =
      ∑' j : ℕ, z ^ (j + (R + 1)) / (Nat.factorial (j + (R + 1)) : ℂ) := by
    rw [← hhs.tsum_eq, truncExp]
    have hsplit := hsumm.sum_add_tsum_nat_add (R + 1)
    exact (eq_sub_of_add_eq' hsplit).symm
  have hrem_norm : ‖Complex.exp z - truncExp R z‖ ≤
      ‖z‖ ^ (R + 1) / (Nat.factorial (R + 1) : ℝ) * Real.exp ‖z‖ := by
    rw [hrem_eq]
    have hdom_summ : Summable (fun j : ℕ =>
        ‖z‖ ^ (R + 1) / (Nat.factorial (R + 1) : ℝ) * (‖z‖ ^ j / (Nat.factorial j : ℝ))) :=
      (Real.summable_pow_div_factorial ‖z‖).mul_left _
    have hterm_le : ∀ j : ℕ,
        ‖z ^ (j + (R + 1)) / (Nat.factorial (j + (R + 1)) : ℂ)‖ ≤
          ‖z‖ ^ (R + 1) / (Nat.factorial (R + 1) : ℝ) * (‖z‖ ^ j / (Nat.factorial j : ℝ)) := fun j => by
      rw [norm_div, norm_pow, Complex.norm_natCast, pow_add]
      have hfac_le : (Nat.factorial (R + 1) : ℝ) * (Nat.factorial j : ℝ) ≤
          (Nat.factorial (j + (R + 1)) : ℝ) := by
        have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add j (R + 1)
        have hnat := Nat.le_of_dvd (Nat.factorial_pos _) hdvd
        have hmul : Nat.factorial (R + 1) * Nat.factorial j ≤ Nat.factorial (j + (R + 1)) := by
          rwa [mul_comm] at hnat
        exact_mod_cast hmul
      have h1 : ‖z‖ ^ j * ‖z‖ ^ (R + 1) / (Nat.factorial (j + (R + 1)) : ℝ) ≤
          ‖z‖ ^ j * ‖z‖ ^ (R + 1) / ((Nat.factorial (R + 1) : ℝ) * (Nat.factorial j : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_le
      convert h1 using 1; ring
    have hnorm_tsum := norm_tsum_le_tsum_norm (hsumm.comp_injective (add_left_injective (R + 1))).norm
    have htsum_le := (hsumm.comp_injective (add_left_injective (R + 1))).norm.tsum_le_tsum hterm_le hdom_summ
    calc _ ≤ _ := hnorm_tsum.trans htsum_le
      _ = ‖z‖ ^ (R + 1) / (Nat.factorial (R + 1) : ℝ) * ∑' j : ℕ, ‖z‖ ^ j / (Nat.factorial j : ℝ) := tsum_mul_left
      _ = ‖z‖ ^ (R + 1) / (Nat.factorial (R + 1) : ℝ) * Real.exp ‖z‖ := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have herr_small : ‖Complex.exp (-z) * truncExp R z - 1‖ ≤ (1 / 2 : ℝ) * Real.exp (-(R : ℝ) / 2) := by
    have hrew : Complex.exp (-z) * truncExp R z - 1 = -(Complex.exp (-z) * (Complex.exp z - truncExp R z)) := by
      have h1 : Complex.exp (-z) * Complex.exp z = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      linear_combination h1
    rw [hrew, norm_neg, norm_mul, Complex.norm_exp, Complex.neg_re]
    have hneg_re : -z.re ≤ ‖z‖ := by linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
    have hexp_le : Real.exp (-z.re) * Real.exp ‖z‖ ≤ Real.exp (2 * ‖z‖) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h1 : Real.exp (-z.re) * ‖Complex.exp z - truncExp R z‖ ≤
        Real.exp (2 * ‖z‖) * (‖z‖ ^ (R + 1) / (Nat.factorial (R + 1) : ℝ)) := by
      calc _ ≤ Real.exp (-z.re) * (‖z‖ ^ (R + 1) / (Nat.factorial (R + 1) : ℝ) * Real.exp ‖z‖) :=
            mul_le_mul_of_nonneg_left hrem_norm (Real.exp_pos _).le
        _ = (Real.exp (-z.re) * Real.exp ‖z‖) * (‖z‖ ^ (R + 1) / (Nat.factorial (R + 1) : ℝ)) := by ring
        _ ≤ Real.exp (2 * ‖z‖) * (‖z‖ ^ (R + 1) / (Nat.factorial (R + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp_le (by positivity)
    have hst := pow_div_exp_le_factorial (R + 1)
    have hratio : ‖z‖ ^ (R + 1) / (Nat.factorial (R + 1) : ℝ) ≤ (Real.exp 1 / 10) ^ (R + 1) := by
      have hzR1 : ‖z‖ ≤ ((R + 1 : ℕ) : ℝ) / 10 := by push_cast; linarith
      have hdiv_le : ‖z‖ ^ (R + 1) / (Nat.factorial (R + 1) : ℝ) ≤
          ‖z‖ ^ (R + 1) / (((R + 1 : ℕ) : ℝ) ^ (R + 1) / Real.exp ((R + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hst
      have hexp_pow : Real.exp ((R + 1 : ℕ) : ℝ) = Real.exp 1 ^ (R + 1) := by
        rw [← Real.exp_nat_mul, mul_one]
      have halg : ‖z‖ ^ (R + 1) / (((R + 1 : ℕ) : ℝ) ^ (R + 1) / Real.exp ((R + 1 : ℕ) : ℝ)) =
          (‖z‖ * Real.exp 1 / ((R + 1 : ℕ) : ℝ)) ^ (R + 1) := by
        rw [div_div_eq_mul_div, hexp_pow, ← mul_pow, ← div_pow]
      rw [halg] at hdiv_le
      refine hdiv_le.trans (pow_le_pow_left₀ (by positivity) ?_ (R + 1))
      have hR1pos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hR1pos (by norm_num)]
      have : ‖z‖ * 10 ≤ ((R + 1 : ℕ) : ℝ) := by linarith
      nlinarith [Real.exp_pos 1]
    have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hbase : Real.exp 1 / 10 ≤ Real.exp (-(7 / 10 : ℝ)) := by
      have h310 : Real.exp 1 / 10 ≤ 3 / 10 := by linarith
      have hexp7 : (3 / 10 : ℝ) ≤ Real.exp (-(7 / 10 : ℝ)) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        have h1' : Real.exp (7 / 10 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        linarith
      exact h310.trans hexp7
    have hpow_le : (Real.exp 1 / 10) ^ (R + 1) ≤ (1 / 2 : ℝ) * Real.exp (-(7 / 10 : ℝ) * (R : ℝ)) := by
      rw [pow_succ]
      have h1' : (Real.exp 1 / 10) ^ R ≤ Real.exp (-(7 / 10 : ℝ) * (R : ℝ)) := by
        calc (Real.exp 1 / 10) ^ R ≤ (Real.exp (-(7 / 10 : ℝ))) ^ R := pow_le_pow_left₀ (by positivity) hbase R
          _ = Real.exp (-(7 / 10 : ℝ) * (R : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h2' : Real.exp 1 / 10 ≤ 1 / 2 := by linarith
      calc (Real.exp 1 / 10) ^ R * (Real.exp 1 / 10)
          ≤ Real.exp (-(7 / 10 : ℝ) * (R : ℝ)) * (1 / 2) := mul_le_mul h1' h2' (by positivity) (Real.exp_pos _).le
        _ = (1 / 2 : ℝ) * Real.exp (-(7 / 10 : ℝ) * (R : ℝ)) := by ring
    calc _ ≤ Real.exp (2 * ‖z‖) * ((1 / 2 : ℝ) * Real.exp (-(7 / 10 : ℝ) * (R : ℝ))) :=
          h1.trans (mul_le_mul_of_nonneg_left (hratio.trans hpow_le) (Real.exp_pos _).le)
      _ ≤ Real.exp ((R : ℝ) / 5) * ((1 / 2 : ℝ) * Real.exp (-(7 / 10 : ℝ) * (R : ℝ))) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp (-(R : ℝ) / 2) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  set δ : ℝ := Real.exp (-(R : ℝ) / 2)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlb : 1 - (1 / 2 : ℝ) * δ ≤ Real.exp (-z.re) * ‖truncExp R z‖ := by
    have htri : (1 : ℝ) - ‖Complex.exp (-z) * truncExp R z‖ ≤ ‖Complex.exp (-z) * truncExp R z - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (Complex.exp (-z) * truncExp R z)
      rw [norm_one, norm_sub_rev] at this
      exact this
    rw [norm_mul, Complex.norm_exp, Complex.neg_re] at htri
    linarith
  have hinv_le : Real.exp z.re ≤ (1 + δ) * ‖truncExp R z‖ := by
    have hge1 : 1 ≤ (1 - (1 / 2 : ℝ) * δ) * (1 + δ) := by nlinarith
    have h1 : 1 ≤ (1 + δ) * (Real.exp (-z.re) * ‖truncExp R z‖) := by
      calc (1 : ℝ) ≤ (1 - (1 / 2 : ℝ) * δ) * (1 + δ) := hge1
        _ = (1 + δ) * (1 - (1 / 2 : ℝ) * δ) := by ring
        _ ≤ (1 + δ) * (Real.exp (-z.re) * ‖truncExp R z‖) := mul_le_mul_of_nonneg_left hlb (by linarith)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos z.re).le
    have hcancel : Real.exp z.re * ((1 + δ) * (Real.exp (-z.re) * ‖truncExp R z‖)) =
        (1 + δ) * ‖truncExp R z‖ := by
      calc _ = (Real.exp z.re * Real.exp (-z.re)) * ((1 + δ) * ‖truncExp R z‖) := by ring
        _ = 1 * ((1 + δ) * ‖truncExp R z‖) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = _ := one_mul _
    linarith
  have h1d_le : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have hsq := pow_le_pow_left₀ (Real.exp_pos z.re).le (hinv_le.trans (mul_le_mul_of_nonneg_right h1d_le (norm_nonneg _))) 2
  have hlhs : Real.exp z.re ^ 2 = Real.exp (2 * z.re) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hrhs : (Real.exp δ * ‖truncExp R z‖) ^ 2 = Real.exp (2 * δ) * ‖truncExp R z‖ ^ 2 := by
    rw [mul_pow, sq, ← Real.exp_add]; congr 2; ring
  rw [hlhs, hrhs] at hsq
  exact hsq

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `neg_ccPrimeSum_le` at `x = 4, t = 0` and `exp_two_re_le_truncExp_sq` at `R = 2, z = 0`. -/
example :
    -HadamardBFH.ccPrimeSum 4 lambda_unit 0 ≤
      (ccPrimePoly 4 lambda_unit (((1 / 2 : ℝ) : ℂ) + (0 : ℂ) * Complex.I)).re +
      (ccPrimeSqPoly 4 lambda_unit (((1 / 2 : ℝ) : ℂ) + (0 : ℂ) * Complex.I)).re + 6 ∧
    Real.exp (2 * (0 : ℂ).re) ≤ Real.exp (2 * Real.exp (-(2 : ℝ) / 2)) * ‖truncExp 2 0‖ ^ 2 :=
  ⟨neg_ccPrimeSum_le (by norm_num) le_rfl 0,
   exp_two_re_le_truncExp_sq (by norm_num) (by simp; norm_num)⟩

end HardGapBarrier1.HarperComb
