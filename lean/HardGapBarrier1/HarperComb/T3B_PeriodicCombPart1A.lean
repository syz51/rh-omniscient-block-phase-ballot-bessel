/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_CutDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Track 3B — Periodic Comb Kernel, Gaussian Window & Rational Separation (`T3B_PeriodicCombPart1A`)

Analytic primitives for the no-cap `N̄`-periodic Fejér comb on `1 ≤ M ≤ T₀^{3/20}`:
1. Fejér comb `fejerComb K ξ t = (1 / K) ‖∑_{r < K} exp(i r ξ t)‖²` with `combOrder M = max 1 ⌊M / 4⌋₊`:
   - `0 ≤ fejerComb K ξ t ≤ K`, continuity, exact Fourier expansion `fejerComb_eq_sum`.
   - Local lower bound `fejerComb_lower_on_cut`: `M / 32 ≤ fejerComb (combOrder M) (combFreq M T₀) τ`
     on every cut window `[b * Δ_M - η, b * Δ_M + η]`.
2. Gaussian Schwartz window `gaussWin H t₀ t = exp(-π ((t - t₀) / H)²)` (`H = √T₀`):
   - Exact Fourier transform `gaussWin_fourier` via Mathlib `integral_cexp_neg_mul_sq_add_real_mul_I`.
   - Dyadic covering `gaussWin_cover_Icc`: `1 ≤ 60 * ∑_{ℓ ≤ ⌈√T₀⌉} gaussWin √T₀ (T₀ + ℓ √T₀) t`.
3. Rational separation (`comb_resonant_unique_ratio`) and super-exponential non-resonant decay
   (`comb_nonresonant_decay`) above the explicit universal threshold `combMinT0 = (1024 : ℝ) ^ 10`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Fejér Comb Kernel and Local Cut Lower Bound -/

/-- Comb order `K = max 1 ⌊M / 4⌋₊` so `M / 8 ≤ K ≤ M` and `π K / M ≤ π / 4` when `M ≥ 4`. -/
def combOrder (M : ℝ) : ℕ :=
  max 1 (Nat.floor (M / 4))

/-- Fundamental comb frequency `ξ = L_{T₀} / M = 2 π / Δ_M`. -/
def combFreq (M T₀ : ℝ) : ℝ :=
  cutLogT T₀ / M

/-- Nonnegative Fejér comb `Φ_K(ξ, t) = (1 / K) ‖∑_{r < K} e^{i r ξ t}‖²`. -/
def fejerComb (K : ℕ) (ξ t : ℝ) : ℝ :=
  (1 / (K : ℝ)) *
    ‖∑ r ∈ Finset.range K, Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I)‖ ^ 2

lemma combOrder_pos (M : ℝ) : 1 ≤ combOrder M := le_max_left _ _

lemma combOrder_le {M : ℝ} (hM : 1 ≤ M) : (combOrder M : ℝ) ≤ M := by
  unfold combOrder
  rcases le_total 1 (Nat.floor (M / 4)) with h | h
  · rw [max_eq_right h]
    exact (Nat.floor_le (by linarith)).trans (by linarith)
  · rw [max_eq_left h]; exact_mod_cast hM

lemma combOrder_ge (M : ℝ) : M / 8 ≤ (combOrder M : ℝ) := by
  unfold combOrder
  by_cases h8 : M < 8
  · have h1 : (1 : ℝ) ≤ ((max 1 (Nat.floor (M / 4)) : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 _
    linarith
  · push Not at h8
    have hfl : M / 4 - 1 < (Nat.floor (M / 4) : ℝ) := Nat.sub_one_lt_floor (M / 4)
    have hge : (Nat.floor (M / 4) : ℝ) ≤ ((max 1 (Nat.floor (M / 4)) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 1 _
    linarith

lemma fejerComb_nonneg (K : ℕ) (ξ t : ℝ) : 0 ≤ fejerComb K ξ t := by
  unfold fejerComb; positivity

lemma fejerComb_le {K : ℕ} (hK : 1 ≤ K) (ξ t : ℝ) : fejerComb K ξ t ≤ (K : ℝ) := by
  unfold fejerComb
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have htri : ‖∑ r ∈ Finset.range K, Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I)‖ ≤ (K : ℝ) := by
    calc ‖∑ r ∈ Finset.range K, Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I)‖
        ≤ ∑ r ∈ Finset.range K, ‖Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I)‖ := norm_sum_le _ _
      _ = ∑ _r ∈ Finset.range K, (1 : ℝ) :=
          Finset.sum_congr rfl fun _ _ => Complex.norm_exp_ofReal_mul_I _
      _ = (K : ℝ) := by simp
  calc (1 / (K : ℝ)) *
        ‖∑ r ∈ Finset.range K, Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I)‖ ^ 2
      ≤ (1 / (K : ℝ)) * (K : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by positivity)
    _ = (K : ℝ) := by field_simp [hKpos.ne']

lemma continuous_fejerComb (K : ℕ) (ξ : ℝ) : Continuous (fejerComb K ξ) := by
  unfold fejerComb
  fun_prop

/-- Local lower bound `M / 32 ≤ Φ_K(ξ, τ)` on every cut window `[b Δ_M - η, b Δ_M + η]`. -/
lemma fejerComb_lower_on_cut {M T₀ τ : ℝ} {b : ℕ} (hM : 1 ≤ M)
    (hT : Real.exp (Real.exp 1) < T₀)
    (hτ : |τ - (b : ℝ) * cutSpacing M T₀| ≤ cutEta T₀) :
    M / 32 ≤ fejerComb (combOrder M) (combFreq M T₀) τ := by
  by_cases hM4 : M < 4
  · have hfl0 : Nat.floor (M / 4) = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hK1 : combOrder M = 1 := by simp [combOrder, hfl0]
    rw [hK1, fejerComb]
    simp only [Nat.cast_one, one_div, inv_one, one_mul, Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, norm_one, one_pow]
    linarith
  · push Not at hM4
    have hfl1 : 1 ≤ Nat.floor (M / 4) := Nat.le_floor (by norm_num; linarith)
    have hKeq : combOrder M = Nat.floor (M / 4) := max_eq_right hfl1
    set K := combOrder M
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hK_le : (K : ℝ) ≤ M / 4 := by rw [hKeq]; exact Nat.floor_le (by linarith)
    have hK_ge : M / 8 ≤ (K : ℝ) := combOrder_ge M
    set t_b := (b : ℝ) * cutSpacing M T₀
    have hL_pos : 0 < cutLogT T₀ := cutLogT_pos hT
    have hξ_pos : 0 < combFreq M T₀ := div_pos hL_pos (by linarith)
    have hshift : ∀ r : ℕ,
        Complex.exp (((r : ℝ) * combFreq M T₀ * τ : ℝ) * Complex.I) =
          Complex.exp (((r : ℝ) * combFreq M T₀ * (τ - t_b) : ℝ) * Complex.I) := by
      intro r
      have hper : ((r : ℝ) * combFreq M T₀ * τ : ℝ) =
          ((r : ℝ) * combFreq M T₀ * (τ - t_b) : ℝ) + ((r * b : ℕ) : ℝ) * (2 * Real.pi) := by
        unfold combFreq t_b cutSpacing
        push_cast
        have hMne : M ≠ 0 := by linarith
        have hLne : cutLogT T₀ ≠ 0 := hL_pos.ne'
        field_simp [hMne, hLne]
        ring
      rw [hper, Complex.ofReal_add, add_mul, Complex.exp_add]
      have h1 : Complex.exp ((((r * b : ℕ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
        rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
        rw [Complex.exp_nat_mul]
        have h2 : Complex.exp (↑(2 * Real.pi) * Complex.I) = 1 := by
          push_cast; exact Complex.exp_two_pi_mul_I
        rw [h2, one_pow]
      rw [h1, mul_one]
    have hsum_eq :
        ∑ r ∈ Finset.range K, Complex.exp (((r : ℝ) * combFreq M T₀ * τ : ℝ) * Complex.I) =
          ∑ r ∈ Finset.range K, Complex.exp (((r : ℝ) * combFreq M T₀ * (τ - t_b) : ℝ) * Complex.I) :=
      Finset.sum_congr rfl fun r _ => hshift r
    have hre_ge : (K : ℝ) / 2 ≤
        (∑ r ∈ Finset.range K,
          Complex.exp (((r : ℝ) * combFreq M T₀ * (τ - t_b) : ℝ) * Complex.I)).re := by
      rw [Complex.re_sum]
      have hterm : ∀ r ∈ Finset.range K,
          (1 / 2 : ℝ) ≤ (Complex.exp (((r : ℝ) * combFreq M T₀ * (τ - t_b) : ℝ) * Complex.I)).re := by
        intro r hr
        rw [Complex.exp_ofReal_mul_I_re]
        have hr_lt : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hr).le
        have habs : |(r : ℝ) * combFreq M T₀ * (τ - t_b)| ≤ Real.pi / 4 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r), abs_of_pos hξ_pos]
          calc (r : ℝ) * combFreq M T₀ * |τ - t_b|
              ≤ (K : ℝ) * combFreq M T₀ * cutEta T₀ := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right hr_lt hξ_pos.le) hτ
                  (abs_nonneg _) (mul_nonneg hKpos.le hξ_pos.le)
            _ = (K : ℝ) * Real.pi / M := by
                unfold combFreq cutEta
                have hLne : cutLogT T₀ ≠ 0 := hL_pos.ne'
                field_simp [hLne]
            _ ≤ (M / 4) * Real.pi / M :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le Real.pi_pos.le)
                  (by linarith)
            _ = Real.pi / 4 := by field_simp [show M ≠ 0 by linarith]
        have hcos : Real.cos (Real.pi / 4) ≤ Real.cos ((r : ℝ) * combFreq M T₀ * (τ - t_b)) := by
          rw [← Real.cos_abs ((r : ℝ) * combFreq M T₀ * (τ - t_b))]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
        have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        rw [Real.cos_pi_div_four] at hcos
        linarith
      calc (K : ℝ) / 2 = ∑ _r ∈ Finset.range K, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ ∑ r ∈ Finset.range K,
            (Complex.exp (((r : ℝ) * combFreq M T₀ * (τ - t_b) : ℝ) * Complex.I)).re :=
          Finset.sum_le_sum hterm
    have hnorm_ge : (K : ℝ) / 2 ≤
        ‖∑ r ∈ Finset.range K, Complex.exp (((r : ℝ) * combFreq M T₀ * τ : ℝ) * Complex.I)‖ := by
      rw [hsum_eq]
      exact hre_ge.trans (Complex.re_le_norm _)
    unfold fejerComb
    calc M / 32 ≤ (K : ℝ) / 4 := by linarith
      _ = (1 / (K : ℝ)) * ((K : ℝ) / 2) ^ 2 := by field_simp [hKpos.ne']; ring
      _ ≤ (1 / (K : ℝ)) *
            ‖∑ r ∈ Finset.range K, Complex.exp (((r : ℝ) * combFreq M T₀ * τ : ℝ) * Complex.I)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm_ge 2) (by positivity)

/-- Exact fiber cardinality `#{ (a, b) ∈ [0, K)² : a - b = r } = K - |r|` for `|r| < K`. -/
private lemma card_diff_fiber (K : ℕ) {r : ℤ} (hr : r ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ)) :
    ((Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = r)).card =
      K - r.natAbs := by
  have hr_lt : r.natAbs < K := by
    have hmem := Finset.mem_Ioo.mp hr
    omega
  have hcard :
      ((Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = r)).card =
        (Finset.range (K - r.natAbs)).card := by
    by_cases h0 : 0 ≤ r
    · refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_product.mp h1.1
        have ha := Finset.mem_range.mp h2.1
        have hb := Finset.mem_range.mp h2.2
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        ext
        · omega
        · exact heq
      · intro b hb
        have hb' := Finset.mem_range.mp hb
        refine ⟨(b + r.natAbs, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
    · push Not at h0
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_product.mp h1.1
        have ha := Finset.mem_range.mp h2.1
        have hb := Finset.mem_range.mp h2.2
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        ext
        · exact heq
        · omega
      · intro a ha
        have ha' := Finset.mem_range.mp ha
        refine ⟨(a, a + r.natAbs), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
  simpa using hcard

/-- Exact Fourier expansion of the Fejér comb:
`Φ_K(ξ, t) = ∑_{|r| < K} (1 - |r| / K) e^{i r ξ t}`. -/
lemma fejerComb_eq_sum {K : ℕ} (hK : 1 ≤ K) (ξ t : ℝ) :
    ((fejerComb K ξ t : ℝ) : ℂ) =
      ∑ r ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        ((1 - ((r.natAbs : ℝ) / (K : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hsq : ((‖∑ r ∈ Finset.range K, Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      (∑ a ∈ Finset.range K, Complex.exp (((a : ℝ) * ξ * t : ℝ) * Complex.I)) *
        (∑ b ∈ Finset.range K, Complex.exp (-(((b : ℝ) * ξ * t : ℝ) * Complex.I))) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hprod :
      (∑ a ∈ Finset.range K, Complex.exp (((a : ℝ) * ξ * t : ℝ) * Complex.I)) *
        (∑ b ∈ Finset.range K, Complex.exp (-(((b : ℝ) * ξ * t : ℝ) * Complex.I))) =
      ∑ p ∈ Finset.range K ×ˢ Finset.range K,
        Complex.exp (((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * ξ * t : ℝ) * Complex.I) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfib :
      ∑ p ∈ Finset.range K ×ˢ Finset.range K,
        Complex.exp (((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * ξ * t : ℝ) * Complex.I) =
      ∑ r ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        (((K - r.natAbs : ℕ) : ℂ)) * Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Ioo (-(K : ℤ)) (K : ℤ))
      (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hconst :
          ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = r),
            Complex.exp (((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * ξ * t : ℝ) * Complex.I) =
          ∑ _p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = r),
            Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, card_diff_fiber K hr]
    · intro p hp
      have h2 := Finset.mem_product.mp hp
      have ha := Finset.mem_range.mp h2.1
      have hb := Finset.mem_range.mp h2.2
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  unfold fejerComb
  rw [Complex.ofReal_mul, hsq, hprod, hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_le : r.natAbs ≤ K := by
    have hmem := Finset.mem_Ioo.mp hr; omega
  rw [← mul_assoc]
  congr 1
  have hreal : (1 / (K : ℝ)) * ((K - r.natAbs : ℕ) : ℝ) = 1 - (r.natAbs : ℝ) / (K : ℝ) := by
    rw [Nat.cast_sub hr_le]
    field_simp [hKpos.ne']
  exact_mod_cast hreal

/-! ## 2. Gaussian Schwartz Window and Exact Fourier Transform -/

/-- Gaussian Schwartz window `ψ_{H, t₀}(t) = exp(-π ((t - t₀) / H)²)`. -/
def gaussWin (H t₀ t : ℝ) : ℝ :=
  Real.exp (-(Real.pi * ((t - t₀) / H) ^ 2))

lemma gaussWin_pos (H t₀ t : ℝ) : 0 < gaussWin H t₀ t := Real.exp_pos _

lemma gaussWin_nonneg (H t₀ t : ℝ) : 0 ≤ gaussWin H t₀ t := (gaussWin_pos H t₀ t).le

lemma continuous_gaussWin (H t₀ : ℝ) : Continuous (gaussWin H t₀) :=
  Real.continuous_exp.comp
    (continuous_const.mul (((continuous_id.sub continuous_const).div_const H).pow 2)).neg

/-- Completing-the-square algebraic identity for the shifted Gaussian integrand. -/
private lemma gaussWin_shift_eq {H : ℝ} (hH : 0 < H) (t₀ ω u : ℝ) :
    ((gaussWin H t₀ (u + t₀) : ℝ) : ℂ) * Complex.exp ((ω * (u + t₀) : ℝ) * Complex.I) =
      (Complex.exp ((ω * t₀ : ℝ) * Complex.I) *
        ((Real.exp (-(H ^ 2 * ω ^ 2 / (4 * Real.pi))) : ℝ) : ℂ)) *
        Complex.exp (-(((Real.pi / H ^ 2 : ℝ) : ℂ)) *
          ((u : ℂ) + ((-(H ^ 2 * ω / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) ^ 2) := by
  simp only [gaussWin, add_sub_cancel_right]
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hHne : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hpine : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hHne, hpine]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Exact Gaussian Fourier transform:
`∫_ℝ exp(-π ((t - t₀) / H)²) e^{i ω t} dt = H e^{i ω t₀} exp(-H² ω² / (4 π))`. -/
lemma gaussWin_fourier {H : ℝ} (hH : 0 < H) (t₀ ω : ℝ) :
    ∫ t : ℝ, ((gaussWin H t₀ t : ℝ) : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) =
      (H : ℂ) * Complex.exp ((ω * t₀ : ℝ) * Complex.I) *
        ((Real.exp (-(H ^ 2 * ω ^ 2 / (4 * Real.pi))) : ℝ) : ℂ) := by
  have hshift := (MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun t : ℝ => ((gaussWin H t₀ t : ℝ) : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)) t₀).symm
  rw [hshift]
  set b : ℂ := ((Real.pi / H ^ 2 : ℝ) : ℂ)
  set c : ℝ := -(H ^ 2 * ω / (2 * Real.pi))
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; exact div_pos Real.pi_pos (sq_pos_of_pos hH)
  simp_rw [gaussWin_shift_eq hH t₀ ω, MeasureTheory.integral_const_mul]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb c]
  have hroot : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = (H : ℂ) := by
    have hdiv : (Real.pi : ℂ) / b = (((H ^ 2 : ℝ) : ℂ)) := by
      simp only [b]
      have hHne : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
      have hpine : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast; field_simp [hHne, hpine]
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (sq_nonneg H)]
    have hreal : (H ^ 2) ^ (1 / 2 : ℝ) = H := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hH.le]
    simpa using congrArg Complex.ofReal hreal
  rw [hroot]; ring

lemma integrable_gaussWin_mul_cexp {H : ℝ} (hH : 0 < H) (t₀ ω : ℝ) :
    Integrable (fun t : ℝ =>
      ((gaussWin H t₀ t : ℝ) : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)) := by
  set b : ℂ := ((Real.pi / H ^ 2 : ℝ) : ℂ)
  set c : ℝ := -(H ^ 2 * ω / (2 * Real.pi))
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; exact div_pos Real.pi_pos (sq_pos_of_pos hH)
  have h1 : Integrable (fun u : ℝ =>
      ((gaussWin H t₀ (u + t₀) : ℝ) : ℂ) * Complex.exp ((ω * (u + t₀) : ℝ) * Complex.I)) :=
    ((GaussianFourier.integrable_cexp_neg_mul_sq_add_real_mul_I hb c).const_mul _).congr
      (Filter.Eventually.of_forall fun u => (gaussWin_shift_eq hH t₀ ω u).symm)
  simpa using h1.comp_sub_right t₀

/-- Dyadic covering of `[T₀, 2 T₀]` by `⌈√T₀⌉₊ + 1` Gaussian windows of width `H = √T₀`. -/
lemma gaussWin_cover_Icc {T₀ t : ℝ} (hT : 1 ≤ T₀) (ht : t ∈ Set.Icc T₀ (2 * T₀)) :
    (1 : ℝ) ≤ 60 * ∑ ℓ ∈ Finset.range (Nat.ceil (Real.sqrt T₀) + 1),
      gaussWin (Real.sqrt T₀) (T₀ + (ℓ : ℝ) * Real.sqrt T₀) t := by
  set H := Real.sqrt T₀
  have hH : 1 ≤ H := by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; exact hT
  have hHpos : 0 < H := by linarith
  have hHsq : H ^ 2 = T₀ := Real.sq_sqrt (by linarith)
  set ℓ := Nat.floor ((t - T₀) / H)
  have hq_nn : 0 ≤ (t - T₀) / H := div_nonneg (by linarith [ht.1]) hHpos.le
  have hq_le : (t - T₀) / H ≤ H := by
    rw [div_le_iff₀ hHpos]; nlinarith [ht.2, hHsq]
  have hℓ_mem : ℓ ∈ Finset.range (Nat.ceil H + 1) := by
    rw [Finset.mem_range]
    have h1 : ℓ ≤ Nat.ceil H := by
      have : (ℓ : ℝ) ≤ (Nat.ceil H : ℝ) := (Nat.floor_le hq_nn).trans (hq_le.trans (Nat.le_ceil H))
      exact_mod_cast this
    omega
  have hdiff_nn : 0 ≤ (t - (T₀ + (ℓ : ℝ) * H)) / H := by
    have hfl : (ℓ : ℝ) ≤ (t - T₀) / H := Nat.floor_le hq_nn
    rw [le_div_iff₀ hHpos] at hfl
    exact div_nonneg (by linarith) hHpos.le
  have hdiff_le : (t - (T₀ + (ℓ : ℝ) * H)) / H ≤ 1 := by
    have hlt : (t - T₀) / H < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hHpos] at hlt
    rw [div_le_one hHpos]; linarith
  have hsq_le : ((t - (T₀ + (ℓ : ℝ) * H)) / H) ^ 2 ≤ 1 := by nlinarith
  have hterm : Real.exp (-Real.pi) ≤ gaussWin H (T₀ + (ℓ : ℝ) * H) t := by
    unfold gaussWin
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hexp_lt : Real.exp Real.pi < 60 := by
    have h1 : Real.exp Real.pi < Real.exp 4 := Real.exp_lt_exp.mpr Real.pi_lt_four
    have h2 : Real.exp 4 < 60 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h4 : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      linarith [show ((2.72 : ℝ) ^ 4) < 60 by norm_num]
    linarith
  have h60 : 1 ≤ 60 * Real.exp (-Real.pi) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    exact hexp_lt.le
  calc (1 : ℝ) ≤ 60 * Real.exp (-Real.pi) := h60
    _ ≤ 60 * gaussWin H (T₀ + (ℓ : ℝ) * H) t := mul_le_mul_of_nonneg_left hterm (by norm_num)
    _ ≤ 60 * ∑ ℓ' ∈ Finset.range (Nat.ceil H + 1), gaussWin H (T₀ + (ℓ' : ℝ) * H) t :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j : ℕ => gaussWin H (T₀ + (j : ℝ) * H) t)
            (fun j _ => gaussWin_nonneg _ _ _) hℓ_mem)
          (by norm_num)

/-! ## 3. Rational Separation and Non-Resonant Gaussian Decay -/

/-- Explicit universal threshold above which rational separation (`4 < T₀^{1/10}`) and
Gaussian non-resonant decay (`64 π² < T₀^{1/10}`) both hold without asymptotics. -/
def combMinT0 : ℝ :=
  (1024 : ℝ) ^ (10 : ℕ)

lemma combMinT0_gt_ee2 : Real.exp (Real.exp 2) + 1 < combMinT0 := by
  unfold combMinT0
  have he2 : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
    linarith [show ((2.72 : ℝ) ^ 2) < 8 by norm_num]
  have hee2 : Real.exp (Real.exp 2) < Real.exp 8 := Real.exp_lt_exp.mpr he2
  have he8 : Real.exp 8 < 4000 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h : (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
    linarith [show ((2.72 : ℝ) ^ 8) < 4000 by norm_num]
  linarith [show (4001 : ℝ) < (1024 : ℝ) ^ (10 : ℕ) by norm_num]

lemma rpow_one_tenth_ge {T₀ : ℝ} (hT : combMinT0 ≤ T₀) : (1024 : ℝ) ≤ T₀ ^ (1 / 10 : ℝ) := by
  have h1 : ((1024 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 1024 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [← h1]
  exact Real.rpow_le_rpow (by positivity) hT (by norm_num)

/-- **Unique Reduced Resonant Ratio:** for `X ≤ T₀^{3/20}` and `T₀ ≥ combMinT0`, any two pairs
`(n₁, m₁), (n₂, m₂) ∈ [1, X]²` within `T₀^{-2/5}` of the same comb frequency `ω₀` share the
exact same ratio `n₁ * m₂ = n₂ * m₁`. -/
lemma comb_resonant_unique_ratio {T₀ ω₀ : ℝ} {X n₁ m₁ n₂ m₂ : ℕ}
    (hT : combMinT0 ≤ T₀) (hX : (X : ℝ) ≤ T₀ ^ (3 / 20 : ℝ))
    (hn₁ : n₁ ∈ Finset.Icc 1 X) (hm₁ : m₁ ∈ Finset.Icc 1 X)
    (hn₂ : n₂ ∈ Finset.Icc 1 X) (hm₂ : m₂ ∈ Finset.Icc 1 X)
    (hres₁ : |ω₀ + Real.log ((n₁ : ℝ) / (m₁ : ℝ))| < T₀ ^ (-(2 / 5 : ℝ)))
    (hres₂ : |ω₀ + Real.log ((n₂ : ℝ) / (m₂ : ℝ))| < T₀ ^ (-(2 / 5 : ℝ))) :
    n₁ * m₂ = n₂ * m₁ := by
  by_contra hne
  have hTpos : 0 < T₀ := lt_of_lt_of_le (by unfold combMinT0; positivity) hT
  have hn₁p : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn₁).1; omega : 0 < n₁)
  have hm₁p : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm₁).1; omega : 0 < m₁)
  have hn₂p : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn₂).1; omega : 0 < n₂)
  have hm₂p : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm₂).1; omega : 0 < m₂)
  have hlog_diff : |Real.log (((n₁ * m₂ : ℕ) : ℝ) / ((n₂ * m₁ : ℕ) : ℝ))| < 2 * T₀ ^ (-(2 / 5 : ℝ)) := by
    have heq : Real.log (((n₁ * m₂ : ℕ) : ℝ) / ((n₂ * m₁ : ℕ) : ℝ)) =
        (ω₀ + Real.log ((n₁ : ℝ) / (m₁ : ℝ))) - (ω₀ + Real.log ((n₂ : ℝ) / (m₂ : ℝ))) := by
      push_cast
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul hn₁p.ne' hm₂p.ne',
        Real.log_mul hn₂p.ne' hm₁p.ne', Real.log_div hn₁p.ne' hm₁p.ne',
        Real.log_div hn₂p.ne' hm₂p.ne']
      ring
    rw [heq]
    calc |(ω₀ + Real.log ((n₁ : ℝ) / (m₁ : ℝ))) - (ω₀ + Real.log ((n₂ : ℝ) / (m₂ : ℝ)))|
        ≤ |ω₀ + Real.log ((n₁ : ℝ) / (m₁ : ℝ))| + |ω₀ + Real.log ((n₂ : ℝ) / (m₂ : ℝ))| :=
          abs_sub _ _
      _ < T₀ ^ (-(2 / 5 : ℝ)) + T₀ ^ (-(2 / 5 : ℝ)) := add_lt_add hres₁ hres₂
      _ = 2 * T₀ ^ (-(2 / 5 : ℝ)) := by ring
  have hlower : ∀ a b : ℕ, 1 ≤ b → b < a → (b : ℝ) ≤ T₀ ^ (3 / 10 : ℝ) →
      1 / (2 * T₀ ^ (3 / 10 : ℝ)) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
    intro a b hb1 hba hb_le
    have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hge : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show b + 1 ≤ a by omega)
    have h3 : 1 / ((b : ℝ) + 1) ≤ Real.log (((b : ℝ) + 1) / (b : ℝ)) := by
      have hstep := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : (0 : ℝ) < (b : ℝ) + 1) hbp)
      refine le_trans ?_ hstep
      rw [inv_div]
      have : 1 - (b : ℝ) / ((b : ℝ) + 1) = 1 / ((b : ℝ) + 1) := by
        field_simp [show (b : ℝ) + 1 ≠ 0 by linarith]; ring
      rw [this]
    have h4 : Real.log (((b : ℝ) + 1) / (b : ℝ)) ≤ Real.log ((a : ℝ) / (b : ℝ)) :=
      Real.log_le_log (div_pos (by linarith) hbp) (div_le_div_of_nonneg_right hge hbp.le)
    have h5 : 1 / (2 * T₀ ^ (3 / 10 : ℝ)) ≤ 1 / ((b : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by linarith) ?_
      have hb1' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      linarith
    exact h5.trans (h3.trans h4)
  have hprod_le : ∀ u v : ℕ, u ∈ Finset.Icc 1 X → v ∈ Finset.Icc 1 X →
      ((u * v : ℕ) : ℝ) ≤ T₀ ^ (3 / 10 : ℝ) := by
    intro u v hu hv
    have hu' : (u : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hu).2
    have hv' : (v : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).2
    have hXnn : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
    calc ((u * v : ℕ) : ℝ) = (u : ℝ) * (v : ℝ) := by push_cast; rfl
      _ ≤ (X : ℝ) * (X : ℝ) := mul_le_mul hu' hv' (Nat.cast_nonneg v) hXnn
      _ ≤ T₀ ^ (3 / 20 : ℝ) * T₀ ^ (3 / 20 : ℝ) :=
          mul_le_mul hX hX hXnn (Real.rpow_nonneg hTpos.le _)
      _ = T₀ ^ (3 / 10 : ℝ) := by rw [← Real.rpow_add hTpos]; norm_num
  have hbig : 2 * T₀ ^ (-(2 / 5 : ℝ)) ≤ 1 / (2 * T₀ ^ (3 / 10 : ℝ)) := by
    have h10 := rpow_one_tenth_ge hT
    have hpos3 : 0 < T₀ ^ (3 / 10 : ℝ) := Real.rpow_pos_of_pos hTpos _
    rw [le_div_iff₀ (by positivity)]
    have hmul : T₀ ^ (-(2 / 5 : ℝ)) * T₀ ^ (3 / 10 : ℝ) = (T₀ ^ (1 / 10 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hTpos, ← Real.rpow_neg hTpos.le]; norm_num
    calc 2 * T₀ ^ (-(2 / 5 : ℝ)) * (2 * T₀ ^ (3 / 10 : ℝ))
        = 4 * (T₀ ^ (-(2 / 5 : ℝ)) * T₀ ^ (3 / 10 : ℝ)) := by ring
      _ = 4 / T₀ ^ (1 / 10 : ℝ) := by rw [hmul, ← div_eq_mul_inv]
      _ ≤ 4 / 1024 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h10
      _ ≤ 1 := by norm_num
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hlower (n₂ * m₁) (n₁ * m₂) (by
      have := (Finset.mem_Icc.mp hn₁).1; have := (Finset.mem_Icc.mp hm₂).1; nlinarith)
      hlt (hprod_le n₁ m₂ hn₁ hm₂)
    have hneg : Real.log (((n₁ * m₂ : ℕ) : ℝ) / ((n₂ * m₁ : ℕ) : ℝ)) =
        -Real.log (((n₂ * m₁ : ℕ) : ℝ) / ((n₁ * m₂ : ℕ) : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    have habs : Real.log (((n₂ * m₁ : ℕ) : ℝ) / ((n₁ * m₂ : ℕ) : ℝ)) =
        |Real.log (((n₁ * m₂ : ℕ) : ℝ) / ((n₂ * m₁ : ℕ) : ℝ))| := by
      rw [hneg, abs_neg, abs_of_nonneg (le_trans (by positivity) h1)]
    linarith
  · have h1 := hlower (n₁ * m₂) (n₂ * m₁) (by
      have := (Finset.mem_Icc.mp hn₂).1; have := (Finset.mem_Icc.mp hm₁).1; nlinarith)
      hgt (hprod_le n₂ m₁ hn₂ hm₁)
    have habs : Real.log (((n₁ * m₂ : ℕ) : ℝ) / ((n₂ * m₁ : ℕ) : ℝ)) ≤
        |Real.log (((n₁ * m₂ : ℕ) : ℝ) / ((n₂ * m₁ : ℕ) : ℝ))| := le_abs_self _
    linarith

/-- Non-resonant Gaussian decay: for `T₀ ≥ combMinT0`, `K ≤ T₀^{3/20}`, `X ≤ T₀^{3/20}`, and
`|ω| ≥ T₀^{-2/5}`, the Gaussian factor kills `2 K X`:
`2 * K * X * exp(-T₀ * ω² / (4 π)) ≤ 1`. -/
lemma comb_nonresonant_decay {T₀ ω : ℝ} {K X : ℕ}
    (hT : combMinT0 ≤ T₀) (hK : (K : ℝ) ≤ T₀ ^ (3 / 20 : ℝ))
    (hX : (X : ℝ) ≤ T₀ ^ (3 / 20 : ℝ)) (hω : T₀ ^ (-(2 / 5 : ℝ)) ≤ |ω|) :
    2 * (K : ℝ) * (X : ℝ) * Real.exp (-(T₀ * ω ^ 2 / (4 * Real.pi))) ≤ 1 := by
  have hTpos : 0 < T₀ := lt_of_lt_of_le (by unfold combMinT0; positivity) hT
  have hsq : T₀ ^ (-(4 / 5 : ℝ)) ≤ ω ^ 2 := by
    have h1 : (T₀ ^ (-(2 / 5 : ℝ))) ^ 2 ≤ |ω| ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hTpos.le _) hω 2
    rw [sq_abs, ← Real.rpow_mul_natCast hTpos.le] at h1
    have hexp : (-(2 / 5 : ℝ)) * (2 : ℕ) = -(4 / 5 : ℝ) := by norm_num
    rwa [hexp] at h1
  have hexp_arg : T₀ ^ (1 / 5 : ℝ) / (4 * Real.pi) ≤ T₀ * ω ^ 2 / (4 * Real.pi) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc T₀ ^ (1 / 5 : ℝ) = T₀ ^ (1 : ℝ) * T₀ ^ (-(4 / 5 : ℝ)) := by
          rw [← Real.rpow_add hTpos]; norm_num
      _ = T₀ * T₀ ^ (-(4 / 5 : ℝ)) := by rw [Real.rpow_one]
      _ ≤ T₀ * ω ^ 2 := mul_le_mul_of_nonneg_left hsq hTpos.le
  set z := T₀ ^ (1 / 5 : ℝ) / (4 * Real.pi)
  have hz_nn : 0 ≤ z := by positivity
  have hexp_ge : z ^ 2 / 2 ≤ Real.exp z := by
    have hsum := Real.sum_le_exp_of_nonneg hz_nn 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hKX : 2 * (K : ℝ) * (X : ℝ) ≤ z ^ 2 / 2 := by
    have h1 : 2 * (K : ℝ) * (X : ℝ) ≤ 2 * T₀ ^ (3 / 10 : ℝ) := by
      calc 2 * (K : ℝ) * (X : ℝ) ≤ 2 * T₀ ^ (3 / 20 : ℝ) * T₀ ^ (3 / 20 : ℝ) := by
            have hKnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
            have hXnn : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
            nlinarith [mul_le_mul hK hX hXnn (Real.rpow_nonneg hTpos.le _)]
        _ = 2 * (T₀ ^ (3 / 20 : ℝ) * T₀ ^ (3 / 20 : ℝ)) := by ring
        _ = 2 * T₀ ^ (3 / 10 : ℝ) := by rw [← Real.rpow_add hTpos]; norm_num
    have hz2 : z ^ 2 / 2 = T₀ ^ (2 / 5 : ℝ) / (32 * Real.pi ^ 2) := by
      simp only [z]
      have hsq2 : (T₀ ^ (1 / 5 : ℝ)) ^ 2 = T₀ ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_mul_natCast hTpos.le]; norm_num
      ring_nf; rw [hsq2]; ring
    rw [hz2]
    have hpi : 64 * Real.pi ^ 2 ≤ (1024 : ℝ) := by
      have hp4 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      linarith
    have h10 := rpow_one_tenth_ge hT
    have hpow : T₀ ^ (2 / 5 : ℝ) = T₀ ^ (3 / 10 : ℝ) * T₀ ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity), hpow]
    have hpos3 : 0 ≤ T₀ ^ (3 / 10 : ℝ) := Real.rpow_nonneg hTpos.le _
    calc 2 * T₀ ^ (3 / 10 : ℝ) * (32 * Real.pi ^ 2)
        = T₀ ^ (3 / 10 : ℝ) * (64 * Real.pi ^ 2) := by ring
      _ ≤ T₀ ^ (3 / 10 : ℝ) * 1024 := mul_le_mul_of_nonneg_left hpi hpos3
      _ ≤ T₀ ^ (3 / 10 : ℝ) * T₀ ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left h10 hpos3
  calc 2 * (K : ℝ) * (X : ℝ) * Real.exp (-(T₀ * ω ^ 2 / (4 * Real.pi)))
      ≤ Real.exp z * Real.exp (-z) :=
        mul_le_mul (hKX.trans hexp_ge) (Real.exp_le_exp.mpr (neg_le_neg hexp_arg))
          (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `fejerComb_nonneg`, `fejerComb_le`, `combMinT0_gt_ee2`, and
`gaussWin_fourier` instantiate concretely at `K = 1, H = 1`. -/
example :
    0 ≤ fejerComb 1 1 0 ∧ fejerComb 1 1 0 ≤ 1 ∧ Real.exp (Real.exp 2) + 1 < combMinT0 :=
  ⟨fejerComb_nonneg 1 1 0, by simpa using fejerComb_le (le_refl 1) 1 0, combMinT0_gt_ee2⟩

end HardGapBarrier1.HarperComb
