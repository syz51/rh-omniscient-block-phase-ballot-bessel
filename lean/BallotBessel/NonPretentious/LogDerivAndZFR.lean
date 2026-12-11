/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import BallotBessel.NonPretentious.RichertBound
import FormalMath.Zeta23.WeilEF.Landau

/-!
# Logarithmic-Derivative `3-4-1` Inequality and Unified Disk Zero-Free Region

This file establishes:
1. `norm_LFunction_ge_of_one_lt_re`: `δ / 2 ≤ ‖χ.LFunction ((1 + δ : ℝ) + t * I)‖` for `0 < δ ≤ 1`,
   via Möbius inversion (`DirichletCharacter.convolution_mul_moebius`) and pure-MVT telescoping.
2. `three_four_one_neg_re_logDeriv`: nonnegativity of the `3-4-1` combination of `-Re (L'/L)` on
   `σ > 1` without trigonometry (`3 + 4 Re z + Re(z^2) = 2 (1 + Re z)^2 ≥ 0` for `‖z‖ = 1`).
3. `neg_re_logDeriv_zeta_le` & `neg_re_logDeriv_triv_le_zeta`: uniform pole bound
   `-(logDeriv (1_q).LFunction σ).re ≤ 1 / (σ - 1) + C_ζ` on `1 < σ ≤ 2`.
4. `zfr_from_disk_growth` & `richert_disk_ratio_bound`: unified zero-free region on a disk
   via `Zeta23.WeilEF.logDeriv_partial_fraction_disk` + `richert_LFunction_bound`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex Real

namespace BallotBessel.NonPretentious

/-! ### Part 1: Elementary `Re s > 1` lower bound and `3-4-1` inequality -/

/-- Pure-MVT telescoping upper bound `∑' n, (if n = 0 then 0 else n^{-(1+δ)}) ≤ 2 / δ` for `0 < δ ≤ 1`. -/
lemma tsum_rpow_neg_one_add_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) ≤ 2 / δ := by
  refine Real.tsum_le_of_sum_range_le (fun n => by split_ifs <;> positivity) fun N => ?_
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤ (k : ℝ) ^ (-δ) / δ - ((k + 1 : ℕ) : ℝ) ^ (-δ) / δ := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    let f : ℝ → ℝ := fun x => -(x ^ (-δ)) / δ
    have hderiv : ∀ x ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt f (x ^ (-(1 + δ))) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans hk_pos hx.1
      have h1 : HasDerivAt (fun t : ℝ => t ^ (-δ)) ((-δ) * x ^ (-δ - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
      have h2 := h1.neg.div_const δ
      convert h2 using 1
      have hδne : δ ≠ 0 := hδ.ne'
      have hexp : -(1 + δ) = -δ - 1 := by ring
      rw [hexp]; field_simp [hδne]
    have hcont : ContinuousOn f (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
      exact ((Real.continuousAt_rpow_const x (-δ) (Or.inl hx_pos.ne')).neg.div_const δ).continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hderiv
    have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hdiff, div_one] at hslope
    have hmono : ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤ c ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans hk_pos hc.1) hc.2.le (by linarith)
    calc ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤ c ^ (-(1 + δ)) := hmono
      _ = f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) := hslope
      _ = (k : ℝ) ^ (-δ) / δ - ((k + 1 : ℕ) : ℝ) ^ (-δ) / δ := by dsimp only [f]; ring
  have hsum_le : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) ≤ 1 + 1 / δ := by
    intro M
    induction M with
    | zero => simp; positivity
    | succ M ih =>
      rcases M with _ | M
      · simp; positivity
      · rcases M with _ | M
        · simp [Finset.sum_range_succ]; positivity
        · clear ih
          suffices hstrong : ∀ K : ℕ, 1 ≤ K →
              ∑ n ∈ Finset.range (K + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) ≤
                1 + 1 / δ - (K : ℝ) ^ (-δ) / δ by
            have h := hstrong (M + 2) (by omega)
            have hnn : (0 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) ^ (-δ) / δ := by positivity
            linarith
          intro K hK
          induction K with
          | zero => omega
          | succ K ihK =>
            rcases K with _ | K
            · simp [Finset.sum_range_succ]
            · rw [Finset.sum_range_succ]
              have hprev := ihK (by omega)
              have hst := hstep (K + 1) (by omega)
              have hne : K + 1 + 1 ≠ 0 := by omega
              simp only [hne, ↓reduceIte]
              linarith
  have h1 := hsum_le N
  have h1_le : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1
  have h2δ : 1 / δ + 1 / δ = 2 / δ := by ring
  linarith

/-- Lower bound `δ / 2 ≤ ‖χ.LFunction ((1 + δ : ℝ) + t * I)‖` for `0 < δ ≤ 1` and all `χ, t`. -/
theorem norm_LFunction_ge_of_one_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ / 2 ≤ ‖χ.LFunction (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  set s : ℂ := ((1 + δ : ℝ) : ℂ) + (t : ℂ) * I
  have hs : 1 < s.re := by simp [s]; linarith
  have hL : χ.LFunction s = LSeries (fun n => χ (n : ZMod q)) s := χ.LFunction_eq_LSeries hs
  have hsumχ : LSeriesSummable (fun n => χ (n : ZMod q)) s :=
    (DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hs
  have hsumμ : LSeriesSummable
      ((fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s :=
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hprod : LSeries (fun n => χ (n : ZMod q)) s *
      LSeries ((fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s = 1 := by
    rw [← LSeries_convolution' hsumχ hsumμ, DirichletCharacter.convolution_mul_moebius, LSeries_delta]
    simp
  have hμ_norm : ‖LSeries ((fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s‖ ≤ 2 / δ := by
    have hsumm_norm : Summable (fun n : ℕ =>
        ‖LSeries.term ((fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s n‖) :=
      hsumμ.norm
    have hsumm_dom : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) := by
      have h := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)
      refine h.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [Real.zero_rpow (by linarith : (1 + δ : ℝ) ≠ 0)]
      · simp only [hn, ↓reduceIte, Real.rpow_neg (Nat.cast_nonneg n)]
    refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
    refine (hsumm_norm.tsum_le_tsum (fun n => ?_) hsumm_dom).trans (tsum_rpow_neg_one_add_le hδ hδ1)
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hμ1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        by_cases hsf : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
      have hden : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ (1 + δ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp [s]
      rw [hden, Real.rpow_neg hn_pos.le, ← one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc ‖χ (n : ZMod q)‖ * ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 * 1 :=
            mul_le_mul (χ.norm_le_one _) hμ1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have h1 : (1 : ℝ) = ‖χ.LFunction s‖ *
      ‖LSeries ((fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s‖ := by
    rw [hL, ← norm_mul, hprod, norm_one]
  have hL_nn : 0 ≤ ‖χ.LFunction s‖ := norm_nonneg _
  have h2 : (1 : ℝ) ≤ ‖χ.LFunction s‖ * (2 / δ) := by
    rw [h1]; exact mul_le_mul_of_nonneg_left hμ_norm hL_nn
  have h3 : δ / 2 * (2 / δ) = 1 := by field_simp [hδ.ne']
  have h2δ_pos : (0 : ℝ) < 2 / δ := by positivity
  nlinarith

/-- On `Re s > 1`, `-logDeriv χ.LFunction s = LSeries (↗χ * ↗Λ) s`. -/
lemma neg_logDeriv_LFunction_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv χ.LFunction s =
      LSeries (fun n => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  rw [logDeriv_apply, ← neg_div, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs, ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
  rfl

/-- Elementary `3-4-1` nonnegativity for `-Re (L'/L)` on `σ > 1`, proved without trigonometry via
`3 + 4 Re z + Re(z^2) = 2 (1 + Re z)^2 ≥ 0` for `‖z‖ = 1`. -/
theorem three_four_one_neg_re_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ t : ℝ} (hσ : 1 < σ) :
    0 ≤ 3 * (-(logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ : ℂ)).re) +
        4 * (-(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)).re) +
        (-(logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re) := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I).re := by simp [hσ]
  have hrew : ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
      -(logDeriv ψ.LFunction s).re =
        ∑' n : ℕ, (LSeries.term (fun n => ψ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s n).re := by
    intro ψ s hs
    have hsum : Summable (LSeries.term (fun n => ψ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s) :=
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs
    rw [← Complex.neg_re, neg_logDeriv_LFunction_eq_LSeries ψ hs]
    exact Complex.re_tsum hsum
  rw [hrew 1 _ hs0, hrew χ _ hs1, hrew (χ ^ 2) _ hs2]
  have hS0 : Summable (fun n : ℕ =>
      (LSeries.term (fun n => (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re) :=
    Complex.reCLM.summable (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ q) hs0)
  have hS1 : Summable (fun n : ℕ =>
      (LSeries.term (fun n => χ (n : ZMod q) *
        (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ : ℂ) + (t : ℂ) * I) n).re) :=
    Complex.reCLM.summable (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1)
  have hS2 : Summable (fun n : ℕ =>
      (LSeries.term (fun n => (χ ^ 2) (n : ZMod q) *
        (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) n).re) :=
    Complex.reCLM.summable (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) hs2)
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hS0.mul_left 3).tsum_add (hS1.mul_left 4),
    ← ((hS0.mul_left 3).add (hS1.mul_left 4)).tsum_add hS2]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hΛ_nn : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    by_cases hunit : IsUnit (n : ZMod q)
    · have h1q : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hunit
      have hχ_norm1 : ‖χ (n : ZMod q)‖ = 1 := by
        rcases hunit with ⟨u, hu⟩
        have hpow : (χ (n : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
          rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
        have h1 : ‖χ (n : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 ^ Fintype.card (ZMod q)ˣ := by
          rw [one_pow, ← norm_pow, hpow, norm_one]
        exact (pow_left_inj₀ (norm_nonneg _) zero_le_one Fintype.card_ne_zero).mp h1
      set z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * I)
      have hz_norm : ‖z‖ = 1 := by
        rw [norm_mul, hχ_norm1, one_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
      have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have h1 : Complex.normSq z = 1 := by
          rw [Complex.normSq_eq_norm_sq, hz_norm]; norm_num
        rwa [Complex.normSq_apply, ← sq, ← sq] at h1
      have hfactor : ∀ (a : ℂ) (τ : ℝ),
          (a * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * I)).re =
            ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (a * (n : ℂ) ^ (-(τ : ℂ) * I)).re := by
        intro a τ
        have hcp : (n : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * I) =
            (((n : ℝ) ^ σ : ℝ) : ℂ) * (n : ℂ) ^ ((τ : ℂ) * I) := by
          rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), ← Complex.ofReal_natCast,
            Complex.ofReal_cpow hn_pos.le]
        have hinv : ((n : ℂ) ^ ((τ : ℂ) * I))⁻¹ = (n : ℂ) ^ (-(τ : ℂ) * I) := by
          rw [← Complex.cpow_neg, neg_mul]
        have heq : a * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * I) =
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
              (a * (n : ℂ) ^ (-(τ : ℂ) * I)) := by
          rw [hcp, div_eq_mul_inv, mul_inv, hinv, Real.rpow_neg hn_pos.le, Complex.ofReal_mul,
            Complex.ofReal_inv]
          ring
        rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have ht0 : ((1 : DirichletCharacter ℂ q) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) /
          (n : ℂ) ^ (σ : ℂ)).re = ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * 1 := by
        have h := hfactor 1 0
        simpa [h1q] using h
      have ht1 : (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) /
          (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re =
          ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * z.re := hfactor (χ (n : ZMod q)) t
      have ht2 : ((χ ^ 2) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) /
          (n : ℂ) ^ ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re =
          ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (z ^ 2).re := by
        have h := hfactor ((χ ^ 2) (n : ZMod q)) (2 * t)
        rw [h]
        congr 2
        have hz2 : z ^ 2 = (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(((2 * t : ℝ) : ℂ)) * I) := by
          dsimp only [z]
          rw [mul_pow, ← Complex.cpow_nat_mul]
          have hχ2 : (χ ^ 2) (n : ZMod q) = (χ (n : ZMod q)) ^ 2 := by
            rw [sq, MulChar.mul_apply, sq]
          rw [hχ2]
          congr 2; push_cast; ring
        rw [← hz2]
      rw [ht0, ht1, ht2]
      have hcoeff : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) := by positivity
      have hquad : 0 ≤ 3 * 1 + 4 * z.re + (z ^ 2).re := by
        have hsq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
        rw [hsq]; nlinarith [hz_sq, sq_nonneg (1 + z.re)]
      nlinarith
    · simp [MulChar.map_nonunit _ hunit]

/-- Uniform pole bound `-(logDeriv riemannZeta σ).re ≤ 1 / (σ - 1) + C_ζ` on `1 < σ ≤ 2`,
proved cleanly via Riemann's removable singularity theorem for `(z - 1) * riemannZeta z`. -/
theorem neg_re_logDeriv_zeta_le :
    ∃ C_ζ : ℝ, 1 ≤ C_ζ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C_ζ := by
  let g : ℂ → ℂ := fun z => (z - 1) * riemannZeta z
  let F : ℂ → ℂ := Function.update g 1 1
  have hg_diff : DifferentiableOn ℂ g (Set.univ \ {(1 : ℂ)}) := fun z hz =>
    ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta (Set.mem_sdiff_singleton.mp hz).2)).differentiableWithinAt
  have hlim : Filter.Tendsto g (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 1) := riemannZeta_residue_one
  have hF_diff_on : DifferentiableOn ℂ F Set.univ := by
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (fun z => ‖g z - g 1‖) := by
      have hnorm := (hlim.sub_const (g 1)).norm
      have hev : ∀ᶠ z in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, ‖g z - g 1‖ ≤ ‖1 - g 1‖ + 1 :=
        hnorm.eventually (ge_mem_nhds (by linarith : ‖1 - g 1‖ < ‖1 - g 1‖ + 1))
      exact ⟨‖1 - g 1‖ + 1, hev⟩
    have hlim_eq : Filter.limUnder (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) g = 1 := hlim.limUnder_eq
    have h1 := Complex.differentiableOn_update_limUnder_of_isLittleO
      (s := Set.univ) (c := 1) Filter.univ_mem hg_diff hbdd.isLittleO_sub_self_inv
    rwa [hlim_eq] at h1
  have hF_diff : Differentiable ℂ F := differentiableOn_univ.mp hF_diff_on
  have hF_an : ∀ z : ℂ, AnalyticAt ℂ F z := fun z => hF_diff.analyticAt z
  have hF_nz : ∀ σ ∈ Set.Icc (1 : ℝ) 2, F (σ : ℂ) ≠ 0 := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with rfl | hlt
    · simp [F]
    · have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast hlt.ne'
      simp only [F, Function.update_of_ne hne, g]
      exact mul_ne_zero (sub_ne_zero.mpr hne)
        (riemannZeta_ne_zero_of_one_le_re (by simpa using hlt.le))
  have hcont : ContinuousOn (fun σ : ℝ => ‖logDeriv F (σ : ℂ)‖) (Set.Icc 1 2) := by
    intro σ hσ
    have h1 : ContinuousAt (logDeriv F) (σ : ℂ) :=
      ((hF_an (σ : ℂ)).deriv.continuousAt).div (hF_an (σ : ℂ)).continuousAt (hF_nz σ hσ)
    exact (h1.norm.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 1 M, le_max_left _ _, fun σ hσ1 hσ2 => ?_⟩
  have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ1.ne'
  have hev : F =ᶠ[nhds (σ : ℂ)] g :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hne) fun z hz => Function.update_of_ne hz _ _
  have hld_eq : logDeriv F (σ : ℂ) = logDeriv g (σ : ℂ) := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.self_of_nhds]
  have hld_g : logDeriv g (σ : ℂ) = 1 / ((σ : ℂ) - 1) + logDeriv riemannZeta (σ : ℂ) := by
    have h1 : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne
    have h2 : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simpa using hσ1.le)
    have hmul := logDeriv_fun_mul (f := fun z : ℂ => z - 1) (g := riemannZeta) (σ : ℂ) h1 h2
      (differentiableAt_id.sub (differentiableAt_const 1)) (differentiableAt_riemannZeta hne)
    rw [show g = fun z => (z - 1) * riemannZeta z from rfl, hmul]
    simp [logDeriv_apply]
  have hre : (logDeriv F (σ : ℂ)).re = 1 / (σ - 1) + (logDeriv riemannZeta (σ : ℂ)).re := by
    rw [hld_eq, hld_g, Complex.add_re]
    congr 1
    have hcast : ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, show (1 : ℂ) / ((σ - 1 : ℝ) : ℂ) = ((1 / (σ - 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have hMσ : ‖logDeriv F (σ : ℂ)‖ ≤ M := by
    have := hM σ ⟨hσ1.le, hσ2⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using this
  have habs : |(logDeriv F (σ : ℂ)).re| ≤ max 1 M :=
    (Complex.abs_re_le_norm _).trans (hMσ.trans (le_max_right _ _))
  linarith [(abs_le.mp habs).1]

/-- Term-by-term comparison `-(logDeriv (1_q).LFunction σ).re ≤ -(logDeriv riemannZeta σ).re` on `σ > 1`. -/
lemma neg_re_logDeriv_triv_le_zeta {q : ℕ} [NeZero q] {σ : ℝ} (hσ : 1 < σ) :
    -(logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ : ℂ)).re ≤
      -(logDeriv riemannZeta (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have h1 : -(logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (fun n => (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_LFunction_eq_LSeries 1 hs]
    exact Complex.re_tsum (DirichletCharacter.LSeriesSummable_twist_vonMangoldt 1 hs)
  have h2 : -(logDeriv riemannZeta (σ : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    have hzd : -logDeriv riemannZeta (σ : ℂ) =
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) := by
      rw [logDeriv_apply, ← neg_div]
      exact (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs).symm
    rw [← Complex.neg_re, hzd]
    exact Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
  rw [h1, h2]
  have hS1 : Summable (fun n : ℕ =>
      (LSeries.term (fun n => (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re) :=
    Complex.reCLM.summable (DirichletCharacter.LSeriesSummable_twist_vonMangoldt 1 hs)
  have hS2 : Summable (fun n : ℕ =>
      (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re) :=
    Complex.reCLM.summable (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
  refine hS1.tsum_le_tsum (fun n => ?_) hS2
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hcp : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
    by_cases hu : IsUnit (n : ZMod q)
    · simp [MulChar.one_apply hu]
    · rw [MulChar.map_nonunit _ hu, zero_mul, zero_div, Complex.zero_re, hcp,
        ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

/-! ### Part 2: Unified Disk Zero-Free Region -/

private lemma one_le_analyticOrderNatAt_of_zero {f : ℂ → ℂ} {s₀ ρ : ℂ} {R : ℝ}
    (hfa : AnalyticOnNhd ℂ f (Metric.closedBall s₀ R)) (hf0 : f s₀ ≠ 0)
    (hρ_ball : ρ ∈ Metric.ball s₀ R) (hρ_zero : f ρ = 0) :
    1 ≤ analyticOrderNatAt f ρ := by
  have hfan : AnalyticAt ℂ f ρ := hfa ρ (Metric.ball_subset_closedBall hρ_ball)
  have hne_top : analyticOrderAt f ρ ≠ ⊤ := by
    intro htop
    have hev : f =ᶠ[nhds ρ] 0 := analyticOrderAt_eq_top.mp htop
    have hzero := (hfa.mono Metric.ball_subset_closedBall).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball s₀ R).isPreconnected hρ_ball hev
    exact hf0 (hzero (Metric.mem_ball_self (Metric.pos_of_mem_ball hρ_ball)))
  have hne_zero : analyticOrderAt f ρ ≠ 0 := by
    intro h0; exact (hfan.analyticOrderAt_eq_zero.mp h0) hρ_zero
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hn0 : n ≠ 0 := by intro h0; subst h0; exact hne_zero hn.symm
  have hnat : analyticOrderNatAt f ρ = n := by
    rw [analyticOrderNatAt, ← hn, ENat.toNat_natCast]
  omega

/-- **Unified Disk Zero-Free Region (`zfr_from_disk_growth`):**
Given `0 < R ≤ 1/4`, `5 ≤ |t|`, `2 ≤ B`, and `‖ψ.LFunction w‖ ≤ B * ‖ψ.LFunction (1 + R/2 + τ*I)‖`
on `closedBall (1 + R/2 + τ*I) (24/25 * R)` for both `(χ, t)` and `(χ^2, 2*t)`, any zero `β + t*I`
of `χ.LFunction` satisfies `1 - β ≥ (3 / (52 * (250000000 + 6 * C_ζ))) * R / Real.log B`. -/
theorem zfr_from_disk_growth {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {C_ζ R B t β : ℝ} (hCζ : 1 ≤ C_ζ)
    (hzeta : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C_ζ)
    (hR_pos : 0 < R) (hR_le : R ≤ 1 / 4) (hB2 : 2 ≤ B) (ht : 5 ≤ |t|)
    (hχ_bnd : ∀ w ∈ Metric.closedBall (((1 + R / 2 : ℝ) : ℂ) + (t : ℂ) * I) (24 / 25 * R),
      ‖χ.LFunction w‖ ≤ B * ‖χ.LFunction (((1 + R / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖)
    (hχ2_bnd : ∀ w ∈ Metric.closedBall (((1 + R / 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I) (24 / 25 * R),
      ‖(χ ^ 2).LFunction w‖ ≤ B * ‖(χ ^ 2).LFunction (((1 + R / 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖)
    (hzero : χ.LFunction ((β : ℂ) + (t : ℂ) * I) = 0) :
    3 / (52 * (250000000 + 6 * C_ζ)) * R / Real.log B ≤ 1 - β := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlogB : (1 / 2 : ℝ) ≤ Real.log B := hlog2.trans (Real.log_le_log (by norm_num) hB2)
  have hlogB_pos : 0 < Real.log B := by linarith
  set M_err : ℝ := 250000000 + 6 * C_ζ
  have hMerr_pos : 0 < M_err := by dsimp only [M_err]; linarith
  have hβ_lt1 : β < 1 := by
    by_contra hge; push Not at hge
    have hne1 : ((β : ℂ) + (t : ℂ) * I) ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at ht; linarith
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hne1) (by simpa using hge) hzero
  by_cases hfar : R / 4 ≤ 1 - β
  · refine le_trans ?_ hfar
    have h1 : 3 / (52 * M_err) * R / Real.log B ≤ 3 / (52 * 250000000) * R / (1 / 2) := by
      refine div_le_div₀ (by positivity) ?_ (by norm_num) hlogB
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by dsimp only [M_err]; linarith)) hR_pos.le
    linarith
  · push Not at hfar
    have hdisk_an : ∀ (ψ : DirichletCharacter ℂ q) (τ : ℝ), 5 ≤ |τ| →
        AnalyticOnNhd ℂ ψ.LFunction (Metric.closedBall (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I) R) := by
      intro ψ τ hτ w hw
      have hw1 : w ≠ 1 := by
        intro h1
        have hdist : ‖w - (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ R := by
          simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
        have him : |τ| ≤ ‖w - (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ := by
          have h1im : (w - (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I)).im = -τ := by simp [h1]
          rw [← abs_neg τ, ← h1im]
          exact Complex.abs_im_le_norm _
        linarith
      have hdon : DifferentiableOn ℂ ψ.LFunction {(1 : ℂ)}ᶜ := fun z hz =>
        (ψ.differentiableAt_LFunction z (Or.inl (Set.mem_compl_singleton_iff.mp hz))).differentiableWithinAt
      exact hdon.analyticOnNhd isOpen_ne w (Set.mem_compl_singleton_iff.mpr hw1)
    set s₀ : ℂ := ((1 + R / 2 : ℝ) : ℂ) + (t : ℂ) * I
    set s₀' : ℂ := ((1 + R / 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I
    have hs₀_ne : χ.LFunction s₀ ≠ 0 := by
      have hne1 : s₀ ≠ 1 := by intro h; have := congrArg Complex.im h; simp [s₀] at this; rw [this, abs_zero] at ht; linarith
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hne1) (by simp [s₀]; linarith)
    have hs₀'_ne : (χ ^ 2).LFunction s₀' ≠ 0 := by
      have hne1 : s₀' ≠ 1 := by intro h; have := congrArg Complex.im h; simp [s₀'] at this; rw [this, abs_zero] at ht; linarith
      exact (χ ^ 2).LFunction_ne_zero_of_one_le_re (Or.inr hne1) (by simp [s₀']; linarith)
    have h2t : 5 ≤ |2 * t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    obtain ⟨Z₁, hZ₁_set, _, hZ₁_pf⟩ :=
      Zeta23.WeilEF.logDeriv_partial_fraction_disk hR_pos (hdisk_an χ t ht) hs₀_ne hB2 hχ_bnd
    obtain ⟨Z₂, hZ₂_set, _, hZ₂_pf⟩ :=
      Zeta23.WeilEF.logDeriv_partial_fraction_disk hR_pos (hdisk_an (χ ^ 2) (2 * t) h2t) hs₀'_ne hB2 hχ2_bnd
    set δ : ℝ := R / (4 * M_err * Real.log B)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ R / 4 := by
      have hden : (4 : ℝ) ≤ 4 * M_err * Real.log B := by nlinarith only [hMerr_pos, hlogB, hCζ]
      exact div_le_div_of_nonneg_left hR_pos.le (by norm_num) hden
    set σ₀ : ℝ := 1 + δ
    have hσ₀_gt1 : 1 < σ₀ := by linarith
    have hσ₀_le2 : σ₀ ≤ 2 := by linarith
    have hzero_term_nn : ∀ (ψ : DirichletCharacter ℂ q) (s ρ' : ℂ),
        1 < s.re → ψ.LFunction ρ' = 0 → ρ' ≠ 1 →
        0 ≤ ((analyticOrderNatAt ψ.LFunction ρ' : ℂ) / (s - ρ')).re := by
      intro ψ s ρ' hsre hρ0 hρ1
      have hρre : ρ'.re < 1 := by
        by_contra hge; push Not at hge
        exact ψ.LFunction_ne_zero_of_one_le_re (Or.inr hρ1) hge hρ0
      have hre_pos : 0 < (s - ρ').re := by simp; linarith
      rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        Complex.inv_re]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hre_pos.le (Complex.normSq_nonneg _))
    set ρ : ℂ := (β : ℂ) + (t : ℂ) * I
    have hρ_dist : ‖ρ - s₀‖ ≤ 3 / 4 * R := by
      have hsub : ρ - s₀ = (((β - (1 + R / 2) : ℝ) : ℂ)) := by dsimp only [ρ, s₀]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have hρ_mem : ρ ∈ Z₁ := by
      have : ρ ∈ (Z₁ : Set ℂ) := by
        rw [hZ₁_set]; exact ⟨by rw [Metric.mem_closedBall, Complex.dist_eq]; linarith, hzero⟩
      exact Finset.mem_coe.mp this
    have hmρ_ge1 : (1 : ℝ) ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) := by
      have hball : ρ ∈ Metric.ball s₀ R := by rw [Metric.mem_ball, Complex.dist_eq]; linarith
      exact_mod_cast one_le_analyticOrderNatAt_of_zero (hdisk_an χ t ht) hs₀_ne hball hzero
    set s₁ : ℂ := (σ₀ : ℂ) + (t : ℂ) * I
    set s₂ : ℂ := (σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I
    have hs₁_mem : s₁ ∈ Metric.closedBall s₀ (83 / 100 * R) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hsub : s₁ - s₀ = (((δ - R / 2 : ℝ) : ℂ)) := by dsimp only [s₁, s₀, σ₀]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have hs₂_mem : s₂ ∈ Metric.closedBall s₀' (83 / 100 * R) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hsub : s₂ - s₀' = (((δ - R / 2 : ℝ) : ℂ)) := by dsimp only [s₂, s₀', σ₀]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have hs₁_nz : χ.LFunction s₁ ≠ 0 :=
      χ.LFunction_ne_zero_of_one_le_re (Or.inr fun h => by
        have := congrArg Complex.im h; simp [s₁] at this; rw [this, abs_zero] at ht; linarith) (by simp [s₁]; linarith)
    have hs₂_nz : (χ ^ 2).LFunction s₂ ≠ 0 :=
      (χ ^ 2).LFunction_ne_zero_of_one_le_re (Or.inr fun h => by
        have := congrArg Complex.im h; simp [s₂] at this; rw [this, abs_zero] at ht; linarith) (by simp [s₂]; linarith)
    have hpf1 := hZ₁_pf s₁ hs₁_mem hs₁_nz
    have hpf2 := hZ₂_pf s₂ hs₂_mem hs₂_nz
    have hsum1_ge : 1 / (σ₀ - β) ≤ (∑ ρ' ∈ Z₁, (analyticOrderNatAt χ.LFunction ρ' : ℂ) / (s₁ - ρ')).re := by
      rw [Complex.re_sum]
      have hsingle : 1 / (σ₀ - β) ≤ ((analyticOrderNatAt χ.LFunction ρ : ℂ) / (s₁ - ρ)).re := by
        have hsub : s₁ - ρ = ((σ₀ - β : ℝ) : ℂ) := by dsimp only [s₁, ρ]; push_cast; ring
        rw [hsub, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
        exact div_le_div_of_nonneg_right hmρ_ge1 (by linarith)
      refine hsingle.trans (Finset.single_le_sum
        (f := fun ρ' => ((analyticOrderNatAt χ.LFunction ρ' : ℂ) / (s₁ - ρ')).re) (fun ρ' hρ' => ?_) hρ_mem)
      have hmem : ρ' ∈ Metric.closedBall s₀ (22 / 25 * R) ∧ χ.LFunction ρ' = 0 := by
        have := Finset.mem_coe.mpr hρ'; rwa [hZ₁_set] at this
      have hne1 : ρ' ≠ 1 := by
        intro h1
        have hdist : ‖ρ' - s₀‖ ≤ 22 / 25 * R := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hmem.1
        have him : |t| ≤ ‖ρ' - s₀‖ := by
          have : (ρ' - s₀).im = -t := by simp [h1, s₀]
          simpa [this, abs_neg] using Complex.abs_im_le_norm (ρ' - s₀)
        linarith
      exact hzero_term_nn χ s₁ ρ' (by simp [s₁]; linarith) hmem.2 hne1
    have hsum2_ge : 0 ≤ (∑ ρ' ∈ Z₂, (analyticOrderNatAt (χ ^ 2).LFunction ρ' : ℂ) / (s₂ - ρ')).re := by
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun ρ' hρ' => ?_
      have hmem : ρ' ∈ Metric.closedBall s₀' (22 / 25 * R) ∧ (χ ^ 2).LFunction ρ' = 0 := by
        have := Finset.mem_coe.mpr hρ'; rwa [hZ₂_set] at this
      have hne1 : ρ' ≠ 1 := by
        intro h1
        have hdist : ‖ρ' - s₀'‖ ≤ 22 / 25 * R := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hmem.1
        have him : |2 * t| ≤ ‖ρ' - s₀'‖ := by
          have : (ρ' - s₀').im = -(2 * t) := by simp [h1, s₀']
          simpa [this, abs_neg] using Complex.abs_im_le_norm (ρ' - s₀')
        linarith
      exact hzero_term_nn (χ ^ 2) s₂ ρ' (by simp [s₂]; linarith) hmem.2 hne1
    have hre1 : -(logDeriv χ.LFunction s₁).re ≤ -(1 / (σ₀ - β)) + 44795000 / R * Real.log B := by
      have habs := (Complex.abs_re_le_norm _).trans hpf1
      rw [Complex.sub_re] at habs
      linarith [(abs_le.mp habs).1]
    have hre2 : -(logDeriv (χ ^ 2).LFunction s₂).re ≤ 44795000 / R * Real.log B := by
      have habs := (Complex.abs_re_le_norm _).trans hpf2
      rw [Complex.sub_re] at habs
      linarith [(abs_le.mp habs).1]
    have hre0 : -(logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ₀ : ℂ)).re ≤ 1 / δ + C_ζ := by
      have h := (neg_re_logDeriv_triv_le_zeta (q := q) hσ₀_gt1).trans (hzeta σ₀ hσ₀_gt1 hσ₀_le2)
      rwa [show σ₀ - 1 = δ by dsimp only [σ₀]; ring] at h
    have h341 : 0 ≤ 3 * (-(logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ₀ : ℂ)).re) +
        4 * (-(logDeriv χ.LFunction s₁).re) + (-(logDeriv (χ ^ 2).LFunction s₂).re) :=
      three_four_one_neg_re_logDeriv χ (σ := σ₀) (t := t) hσ₀_gt1
    have hCζ_le : 3 * C_ζ ≤ 6 * C_ζ / R * Real.log B := by
      have hR4 : (4 : ℝ) ≤ 1 / R := (le_div_iff₀ hR_pos).mpr (by linarith)
      have h1 : (1 : ℝ) ≤ 2 / R * Real.log B := by
        have hrew : 2 / R * Real.log B = 2 * (1 / R) * Real.log B := by ring
        rw [hrew]; nlinarith only [hR4, hlogB]
      calc 3 * C_ζ = 3 * C_ζ * 1 := by ring
        _ ≤ 3 * C_ζ * (2 / R * Real.log B) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = 6 * C_ζ / R * Real.log B := by ring
    have herr_comb : 3 * C_ζ + 5 * (44795000 / R * Real.log B) ≤ M_err / R * Real.log B := by
      have h250 : 5 * (44795000 / R * Real.log B) ≤ 250000000 / R * Real.log B := by
        have hnn : (0 : ℝ) ≤ Real.log B / R := by positivity
        have h1 : 5 * (44795000 / R * Real.log B) = 223975000 * (Real.log B / R) := by ring
        have h2 : 250000000 / R * Real.log B = 250000000 * (Real.log B / R) := by ring
        rw [h1, h2]; linarith only [hnn]
      calc 3 * C_ζ + 5 * (44795000 / R * Real.log B)
          ≤ 6 * C_ζ / R * Real.log B + 250000000 / R * Real.log B := add_le_add hCζ_le h250
        _ = M_err / R * Real.log B := by dsimp only [M_err]; ring
    have herr_eq : M_err / R * Real.log B = 1 / (4 * δ) := by
      dsimp only [δ]; field_simp [hR_pos.ne', hMerr_pos.ne', hlogB_pos.ne']
    have hineq : 4 / (σ₀ - β) ≤ 13 / (4 * δ) := by
      have h3δ : 3 * (1 / δ) = 3 / δ := by ring
      have h4β : 4 * (1 / (σ₀ - β)) = 4 / (σ₀ - β) := by ring
      have hsum : 0 ≤ 3 / δ - 4 / (σ₀ - β) + 1 / (4 * δ) := by
        linarith only [h341, hre0, hre1, hre2, herr_comb, herr_eq, h3δ, h4β]
      have h13 : 3 / δ + 1 / (4 * δ) = 13 / (4 * δ) := by field_simp [hδ_pos.ne']; ring
      linarith only [hsum, h13]
    have hσβ_pos : 0 < σ₀ - β := by linarith
    have hmul : 16 * δ ≤ 13 * (σ₀ - β) := by
      have h1 := (div_le_div_iff₀ hσβ_pos (by positivity : 0 < 4 * δ)).mp hineq
      linarith only [h1]
    have h1β : 3 / 13 * δ ≤ 1 - β := by
      dsimp only [σ₀] at hmul; linarith only [hmul]
    calc 3 / (52 * M_err) * R / Real.log B = 3 / 13 * δ := by
          dsimp only [δ]; field_simp [hMerr_pos.ne', hlogB_pos.ne']; ring
      _ ≤ 1 - β := h1β

/-- Richert disk ratio bound for `zfr_from_disk_growth` at `τ ∈ {t, 2 * t}` (`|t| ≥ 5`, `0 < R ≤ 1/4`). -/
lemma richert_disk_ratio_bound {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {R t τ : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1 / 4) (ht : 5 ≤ |t|)
    (hτ_lo : |t| ≤ |τ|) (hτ_hi : |τ| ≤ 2 * |t|)
    {w : ℂ} (hw : w ∈ Metric.closedBall (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I) (24 / 25 * R)) :
    ‖ψ.LFunction w‖ ≤
      ((4 / R) * 100 * Real.exp 80 * (q : ℝ) *
        (3 * (|t| + 2)) ^ (10000 * R ^ (3 / 2 : ℝ)) * Real.log (3 * (|t| + 2))) *
      ‖ψ.LFunction (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ := by
  have hdist : ‖w - (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ 24 / 25 * R := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
  have hre_diff : |w.re - (1 + R / 2)| ≤ 24 / 25 * R := by
    have := Complex.abs_re_le_norm (w - (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I))
    simpa using this.trans hdist
  have him_diff : |w.im - τ| ≤ 24 / 25 * R := by
    have := Complex.abs_im_le_norm (w - (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I))
    simpa using this.trans hdist
  have hw_re_lo : 3 / 4 ≤ w.re := by linarith [(abs_le.mp hre_diff).1]
  have hw_re_hi : w.re ≤ 2 := by linarith [(abs_le.mp hre_diff).2]
  have hw_im_lo : 4 ≤ |w.im| := by
    have h1 := abs_sub_abs_le_abs_sub w.im τ
    have h2 := abs_sub_abs_le_abs_sub τ w.im
    rw [abs_sub_comm] at h2
    linarith [h1, h2]
  have hw_im_hi : |w.im| + 2 ≤ 3 * (|t| + 2) := by
    have h1 := abs_sub_abs_le_abs_sub w.im τ
    linarith [h1]
  have hmax_le : max 0 (1 - w.re) ≤ R := max_le hR_pos.le (by linarith [(abs_le.mp hre_diff).1])
  have hrich := richert_LFunction_bound ψ hw_re_lo hw_re_hi hw_im_lo
  have hw_eq : ((w.re : ℂ) + (w.im : ℂ) * I) = w := Complex.re_add_im w
  rw [hw_eq] at hrich
  have hpow_le : (|w.im| + 2) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)) ≤
      (3 * (|t| + 2)) ^ (10000 * R ^ (3 / 2 : ℝ)) := by
    calc (|w.im| + 2) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ))
        ≤ (3 * (|t| + 2)) ^ (10000 * (max 0 (1 - w.re)) ^ (3 / 2 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hw_im_hi (by positivity)
      _ ≤ (3 * (|t| + 2)) ^ (10000 * R ^ (3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_left _ _) hmax_le (by norm_num)) (by norm_num))
  have hlog_le : Real.log (|w.im| + 2) ≤ Real.log (3 * (|t| + 2)) :=
    Real.log_le_log (by positivity) hw_im_hi
  have hnum : ‖ψ.LFunction w‖ ≤ 100 * Real.exp 80 * (q : ℝ) *
      (3 * (|t| + 2)) ^ (10000 * R ^ (3 / 2 : ℝ)) * Real.log (3 * (|t| + 2)) := by
    refine hrich.trans ?_
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    refine mul_le_mul ?_ hlog_le (Real.log_nonneg (by linarith)) (by positivity)
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hden : R / 4 ≤ ‖ψ.LFunction (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ := by
    have h := norm_LFunction_ge_of_one_lt_re ψ (δ := R / 2) (t := τ) (by linarith) (by linarith)
    linarith
  have h4R : (1 : ℝ) ≤ (4 / R) * ‖ψ.LFunction (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ := by
    have h1 : (4 / R) * (R / 4) = 1 := by field_simp [hR_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 4 / R)]
  have hlog3t_nn : 0 ≤ Real.log (3 * (|t| + 2)) := Real.log_nonneg (by linarith)
  calc ‖ψ.LFunction w‖
      ≤ (100 * Real.exp 80 * (q : ℝ) *
          (3 * (|t| + 2)) ^ (10000 * R ^ (3 / 2 : ℝ)) * Real.log (3 * (|t| + 2))) * 1 := by linarith
    _ ≤ (100 * Real.exp 80 * (q : ℝ) *
          (3 * (|t| + 2)) ^ (10000 * R ^ (3 / 2 : ℝ)) * Real.log (3 * (|t| + 2))) *
          ((4 / R) * ‖ψ.LFunction (((1 + R / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖) :=
        mul_le_mul_of_nonneg_left h4R (by positivity)
    _ = _ := by ring

/-- Non-vacuity witness for `LogDerivAndZFR`. -/
example : (1 / 4 : ℝ) ≤ ‖(1 : DirichletCharacter ℂ 1).LFunction (((1 + (1 / 2 : ℝ) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)‖ := by
  have h := norm_LFunction_ge_of_one_lt_re (1 : DirichletCharacter ℂ 1)
    (δ := 1 / 2) (t := 0) (by norm_num) (by norm_num)
  linarith

end BallotBessel.NonPretentious
