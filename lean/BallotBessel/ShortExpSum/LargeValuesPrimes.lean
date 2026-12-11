/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart1
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart2
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart3a
import OpenAI.PrimeGaps.AdditiveSieve
import BallotBessel.ShortExpSum.ZetaVKLogDeriv

/-!
# Unconditional Vinogradov–Korobov Large-Values Bound for Primes (`LargeValuesPrimes`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
unconditional MR16 Lemma 11 (`halasz_primes_uncond`) via finite-height rectangle contour shift
(`R_cut = X^2 + |u| + 16`) in the VK zero-free region (`ZetaVKLogDeriv`) + `gram_large_sieve`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real MeasureTheory Filter
open HardGapBarrier1.ShellLowerBound
open OpenAI.PrimeGaps

namespace BallotBessel.ShortExpSum

private lemma integral_inv_one_add_sq_tail_vk {R : ℝ} (hR : 0 < R) :
    ∫ t in (Set.Icc (-R) R)ᶜ, (1 : ℝ) / (1 + t ^ 2) ≤ 2 / R := by
  have hcompl : (Set.Icc (-R) R)ᶜ = Set.Iio (-R) ∪ Set.Ioi R := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h; by_cases h1 : -R ≤ t
      · exact Or.inr (lt_of_not_ge fun h2 => h ⟨h1, h2⟩)
      · exact Or.inl (lt_of_not_ge h1)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iio (-R)) (Set.Ioi R) :=
    Set.disjoint_left.mpr fun t h1 h2 => by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hint_all : Integrable (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) := by
    simpa [one_div] using integrable_inv_one_add_sq
  have hpos_int : ∫ t in Set.Ioi R, (1 : ℝ) / (1 + t ^ 2) ≤ 1 / R := by
    have hpow : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ))) (Set.Ioi R) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hR
    have hmono : ∫ t in Set.Ioi R, (1 : ℝ) / (1 + t ^ 2) ≤ ∫ t in Set.Ioi R, t ^ (-(2 : ℝ)) := by
      refine setIntegral_mono_on hint_all.integrableOn hpow measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := lt_trans hR ht
      rw [Real.rpow_neg ht_pos.le, Real.rpow_two, ← one_div]
      exact one_div_le_one_div_of_le (sq_pos_of_pos ht_pos) (by linarith)
    have hval := integral_Ioi_rpow_of_lt (a := -(2 : ℝ)) (c := R) (by norm_num) hR
    have hval' : ∫ t in Set.Ioi R, t ^ (-(2 : ℝ)) = 1 / R := by
      rw [hval, show (-(2 : ℝ) + 1) = -1 by norm_num, Real.rpow_neg_one]; ring
    linarith
  have hneg_int : ∫ t in Set.Iio (-R), (1 : ℝ) / (1 + t ^ 2) = ∫ t in Set.Ioi R, (1 : ℝ) / (1 + t ^ 2) := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio]
    have h1 := integral_comp_neg_Iic (-R) (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2))
    simp only [neg_sq, neg_neg] at h1; exact h1
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn, hneg_int]
  exact (add_le_add hpos_int hpos_int).trans_eq (by ring)

set_option maxHeartbeats 400000 in
private lemma rieszSum_vk_rect_identity {X u R_cut T_box σ₀ : ℝ}
    (hX_pos : 0 < X) (hR_pos : 0 < R_cut) (hu_lt : |u| < R_cut) (hT : 2 * R_cut ≤ T_box)
    (hσ₀_lo : 3 / 4 ≤ σ₀) (hσ₀_lt1 : σ₀ < 1)
    (hnz_box : ∀ σ t : ℝ, σ₀ ≤ σ → |t| ≤ T_box → (σ : ℂ) + (t : ℂ) * I ≠ 1 →
      riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0) :
    let g : ℂ → ℂ := fun s => (X : ℂ) ^ s * ((-deriv riemannZeta (s + (u : ℂ) * I) / riemannZeta (s + (u : ℂ) * I)) / (s * (s + 1)))
    let p : ℂ := 1 - (u : ℂ) * I
    let A : ℂ := (X : ℂ) ^ p / (p * (p + 1))
    (1 / (2 * Real.pi) : ℂ) * (∫ y in (-R_cut)..R_cut, g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      A + (1 / (2 * Real.pi) : ℂ) * (∫ y in (-R_cut)..R_cut, g ((σ₀ : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * Real.pi * I)) * (HIntegral g σ₀ 2 (-R_cut) - HIntegral g σ₀ 2 R_cut) := by
  intro g p A
  let z : ℂ := (σ₀ : ℂ) - (R_cut : ℂ) * I
  let w : ℂ := (2 : ℂ) + (R_cut : ℂ) * I
  have hzr : z.re = σ₀ := by simp [z]
  have hwr : w.re = 2 := by simp [w]
  have hzi : z.im = -R_cut := by simp [z]
  have hwi : w.im = R_cut := by simp [w]
  have hp_in : Rectangle z w ∈ nhds p := by
    rw [rectangle_mem_nhds_iff, hzr, hwr, hzi, hwi, Set.uIoo_of_le (by linarith), Set.uIoo_of_le (by linarith)]
    have hpb := abs_lt.mp hu_lt
    exact ⟨⟨by simp [p]; linarith, by simp [p]⟩, ⟨by simp [p]; linarith [hpb.2], by simp [p]; linarith [hpb.1]⟩⟩
  let φ : ℂ → ℂ := fun s => (X : ℂ) ^ s / (s * (s + 1))
  let ψ : ℂ → ℂ := fun s => DirichletCharacter.LFunctionTrivChar₁ 1 (s + (u : ℂ) * I)
  let U : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ |s.im| < R_cut + 1}
  have hU_open : IsOpen U := by
    change IsOpen ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | (abs ∘ Complex.im) s < R_cut + 1})
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hp_in_U : p ∈ U := ⟨by simp [p]; norm_num, by simp [p]; linarith⟩
  have hφ_diff : DifferentiableOn ℂ φ U := fun s hs => by
    have hs0 : s ≠ 0 := fun h => by subst h; simp [U] at hs; linarith [hs.1]
    have hs1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [hs.1]
    exact ((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))).div
      (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))) (mul_ne_zero hs0 hs1)).differentiableWithinAt
  have hψ_diff : Differentiable ℂ ψ := fun s =>
    DifferentiableAt.comp (g := DirichletCharacter.LFunctionTrivChar₁ 1) (f := fun v => v + (u : ℂ) * I) s
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1 _) (differentiableAt_id.add (differentiableAt_const _))
  have hrect_sub : Rectangle z w ⊆ U := fun s hs => by
    have h1 := hs.1; have h2 := hs.2
    rw [hzr, hwr, Set.uIcc_of_le (by linarith)] at h1
    rw [hzi, hwi, Set.uIcc_of_le (by linarith)] at h2
    exact ⟨by linarith [h1.1], by have := abs_le.mpr h2; linarith⟩
  have hψ_nz_rect : ∀ s ∈ Rectangle z w, ψ s ≠ 0 := fun s hs => by
    have h1 := hs.1; have h2 := hs.2
    rw [hzr, hwr, Set.uIcc_of_le (by linarith)] at h1
    rw [hzi, hwi, Set.uIcc_of_le (by linarith)] at h2
    by_cases hsp : s = p
    · subst hsp; simp only [ψ, show p + (u : ℂ) * I = 1 by simp [p], DirichletCharacter.LFunctionTrivChar₁,
        Function.update_self, Nat.primeFactors_one, Finset.prod_empty]; exact one_ne_zero
    · have hne1 : s + (u : ℂ) * I ≠ 1 := fun h => hsp (by dsimp only [p]; linear_combination h)
      simp only [ψ, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne1, DirichletCharacter.LFunction_modOne_eq]
      have him_le : |s.im + u| ≤ T_box := (abs_add_le s.im u).trans (by linarith [abs_le.mpr h2])
      have heq : (s.re : ℂ) + ((s.im + u : ℝ) : ℂ) * I = s + (u : ℂ) * I := by
        conv_rhs => rw [← Complex.re_add_im s]
        push_cast; ring
      have hnz := hnz_box s.re (s.im + u) h1.1 him_le (by rwa [heq])
      rw [heq] at hnz
      exact mul_ne_zero (sub_ne_zero.mpr hne1) hnz
  let h_rem : ℂ → ℂ := fun s => dslope φ p s - φ s * (deriv ψ s / ψ s)
  have hh_holo : HolomorphicOn h_rem (Rectangle z w) := fun s hs => by
    have h1 : DifferentiableAt ℂ (dslope φ p) s :=
      (((Complex.differentiableOn_dslope (hU_open.mem_nhds hp_in_U)).mpr hφ_diff) s (hrect_sub hs)).differentiableAt
        (hU_open.mem_nhds (hrect_sub hs))
    have h2 : DifferentiableAt ℂ φ s := (hφ_diff s (hrect_sub hs)).differentiableAt (hU_open.mem_nhds (hrect_sub hs))
    have h3 : DifferentiableAt ℂ (fun v => deriv ψ v / ψ v) s :=
      (hψ_diff.analyticAt s).deriv.differentiableAt.div (hψ_diff s) (hψ_nz_rect s hs)
    exact (h1.sub (h2.mul h3)).differentiableWithinAt
  have hpp : Set.EqOn (g - fun s => A / (s - p)) h_rem (Rectangle z w \ {p}) := fun s hs => by
    have hsp : s ≠ p := fun h => hs.2 h
    have hne1 : s + (u : ℂ) * I ≠ 1 := fun h => hsp (by dsimp only [p]; linear_combination h)
    have hψ_loc : ψ =ᶠ[𝓝 s] fun v : ℂ => (v - p) * riemannZeta (v + (u : ℂ) * I) := by
      filter_upwards [isOpen_ne.mem_nhds hsp] with v hv
      have hvne1 : v + (u : ℂ) * I ≠ 1 := fun h => hv (by dsimp only [p]; linear_combination h)
      simp only [ψ, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hvne1,
        DirichletCharacter.LFunction_modOne_eq, show v - p = (v + (u : ℂ) * I) - 1 by simp [p]; ring]
    have hderiv_ψ : deriv ψ s = riemannZeta (s + (u : ℂ) * I) + (s - p) * deriv riemannZeta (s + (u : ℂ) * I) := by
      rw [hψ_loc.deriv_eq]
      have hd1 : HasDerivAt (fun v : ℂ => v - p) 1 s := (hasDerivAt_id s).sub_const p
      have hd2 : HasDerivAt (fun v : ℂ => riemannZeta (v + (u : ℂ) * I)) (deriv riemannZeta (s + (u : ℂ) * I)) s :=
        HasDerivAt.comp_add_const s ((u : ℂ) * I) (differentiableAt_riemannZeta hne1).hasDerivAt
      have hmul := (hd1.mul hd2).deriv
      rw [one_mul] at hmul; exact hmul
    have hψ_s : ψ s = (s - p) * riemannZeta (s + (u : ℂ) * I) := hψ_loc.self_of_nhds
    have hζ_ne : riemannZeta (s + (u : ℂ) * I) ≠ 0 := fun h0 => hψ_nz_rect s hs.1 (by rw [hψ_s, h0, mul_zero])
    change g s - A / (s - p) = dslope φ p s - φ s * (deriv ψ s / ψ s)
    rw [dslope_of_ne φ hsp, slope_def_field, hderiv_ψ, hψ_s]
    dsimp only [g, φ, A]; field_simp [sub_ne_zero.mpr hsp, hζ_ne]; ring
  have hres := ResidueTheoremOnRectangleWithSimplePole (by rw [hzr, hwr]; linarith only [hσ₀_lt1])
    (by rw [hzi, hwi]; linarith only [hR_pos]) hp_in hh_holo hpp
  rw [← hres, RectangleIntegral', RectangleIntegral, hzr, hwr, hzi, hwi]
  unfold VIntegral; simp only [smul_eq_mul]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi, Complex.I_ne_zero]; ring_nf

private lemma norm_add_sub_add_le (a b c d : ℂ) : ‖a + b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith only [norm_add_le (a + b - c) d, norm_sub_le (a + b) c, norm_add_le a b]

set_option maxHeartbeats 1000000 in
/-- **Unconditional VK Finite-Rectangle Riesz-Mellin Bound for `vonMangoldt` (`rieszSum_vonMangoldt_vk_bound`):**
There exist absolute constants `c_V ∈ (0, 1 / 128]` and `C_V > 0` such that for all `X ≥ 2` and all `u : ℝ`:
`‖rieszSum (fun n => Λ(n) * n^{-iu}) X‖ ≤ C_V * (X / (1 + u^2) + X * exp(-c_V * log X / (log(X + |u| + 16))^{3/4}) * (log(X + |u| + 16))^2)`. -/
theorem rieszSum_vonMangoldt_vk_bound :
    ∃ c_V C_V : ℝ, 0 < c_V ∧ c_V ≤ 1 / 128 ∧ 0 < C_V ∧
      ∀ X : ℝ, 2 ≤ X → ∀ u : ℝ,
        ‖rieszSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)) X‖ ≤
          C_V * (X / (1 + u ^ 2) +
            X * Real.exp (-c_V * Real.log X / (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ)) *
              (Real.log (X + |u| + 16)) ^ 2) := by
  obtain ⟨c_Z, C_ld, hcZ_pos, hcZ_le, hCld_pos, hvk⟩ := zeta_logderiv_vk_bound
  let B₂ : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖
  have hB₂_nn : 0 ≤ B₂ := tsum_nonneg fun _ => norm_nonneg _
  set c_V : ℝ := c_Z / 16
  have hcV_pos : 0 < c_V := by dsimp only [c_V]; positivity
  have hcV_le : c_V ≤ 1 / 128 := by dsimp only [c_V]; linarith
  set C_V : ℝ := 1 + 2 * B₂ + 1000 * C_ld
  refine ⟨c_V, C_V, hcV_pos, hcV_le, by positivity, fun X hX u => ?_⟩
  have hX_pos : 0 < X := by linarith
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)
  have ha_sum : LSeriesSummable a (2 : ℂ) := by
    have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by simp)
    refine hΛ.norm.of_norm_bounded fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, a, norm_div, norm_mul, Complex.norm_real,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hre : (-(u : ℂ) * I).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
  have hL_eq : ∀ s : ℂ, 1 < s.re → LSeries a s = -deriv riemannZeta (s + (u : ℂ) * I) / riemannZeta (s + (u : ℂ) * I) := fun s hs => by
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp [hs])]
    unfold LSeries; refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, a]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), show -(u : ℂ) * I = -((u : ℂ) * I) by ring, Complex.cpow_neg]; ring
  have hm := rieszSum_mellinInv (σ := 2) (x := X) (by norm_num) hX_pos a ha_sum
  rw [← hm, mellinInv_inv_eq hX_pos]
  let g : ℂ → ℂ := fun s => (X : ℂ) ^ s * ((-deriv riemannZeta (s + (u : ℂ) * I) / riemannZeta (s + (u : ℂ) * I)) / (s * (s + 1)))
  have hrew_int : ∫ y : ℝ, (X : ℂ) ^ (((2 : ℝ) : ℂ) + (y : ℂ) * I) *
        (LSeries a (((2 : ℝ) : ℂ) + (y : ℂ) * I) / ((((2 : ℝ) : ℂ) + (y : ℂ) * I) * (((2 : ℝ) : ℂ) + (y : ℂ) * I + 1))) =
      ∫ y : ℝ, g (((2 : ℝ) : ℂ) + (y : ℂ) * I) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only [g]; rw [hL_eq _ (by simp)])
  rw [hrew_int]
  set R_cut : ℝ := X ^ 2 + |u| + 16
  have hR_ge20 : 20 ≤ R_cut := by dsimp only [R_cut]; nlinarith [abs_nonneg u]
  have hR_pos : 0 < R_cut := by linarith
  set T_box : ℝ := 2 * R_cut
  have hT_ge16 : 16 ≤ T_box := by dsimp only [T_box]; linarith
  obtain ⟨hnz_box, hld_left, hld_hor⟩ := hvk T_box hT_ge16
  set η : ℝ := c_Z / (Real.log (T_box + 17)) ^ (3 / 4 : ℝ)
  set σ₀ : ℝ := 1 - η / 4
  have hlogT_ge2 : 2 ≤ Real.log (T_box + 17) := by
    have h16 : Real.exp 2 < 16 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 2) (by linarith)).le
  have hlogT_pos : 0 < Real.log (T_box + 17) := by linarith
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le18 : η ≤ 1 / 8 := (div_le_self hcZ_pos.le (Real.one_le_rpow (by linarith) (by norm_num))).trans hcZ_le
  have hσ₀_lo : 3 / 4 ≤ σ₀ := by dsimp only [σ₀]; linarith
  have hσ₀_lt1 : σ₀ < 1 := by dsimp only [σ₀]; linarith
  -- Compare `log (T_box + 17)` with `log (X + |u| + 16)`
  have hlog_base_ge2 : 2 ≤ Real.log (X + |u| + 16) := by
    have h16 : Real.exp 2 < 16 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 2) (by linarith [abs_nonneg u])).le
  have hlog_cmp : Real.log (T_box + 17) ≤ 3 * Real.log (X + |u| + 16) := by
    have h1 : T_box + 17 ≤ (X + |u| + 16) ^ (3 : ℕ) := by
      dsimp only [T_box, R_cut]; nlinarith [abs_nonneg u, sq_nonneg (X + |u| + 16)]
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hη_ge : c_V / (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ) ≤ η / 4 := by
    have hpow : (Real.log (T_box + 17)) ^ (3 / 4 : ℝ) ≤ 4 * (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ) := by
      calc (Real.log (T_box + 17)) ^ (3 / 4 : ℝ) ≤ (3 * Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow hlogT_pos.le hlog_cmp (by norm_num)
        _ = (3 : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 4 * (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (by norm_num : (3 : ℝ) ^ (1 : ℝ) ≤ 4)) (by positivity)
    dsimp only [η, c_V]
    rw [div_div, div_div, show (16 : ℝ) * (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ) =
      (4 * (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ)) * 4 by ring]
    exact div_le_div_of_nonneg_left hcZ_pos.le (by positivity) (by linarith)
  have hXσ₀_le : X ^ σ₀ ≤ X * Real.exp (-c_V * Real.log X / (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ)) := by
    rw [show σ₀ = 1 + (-(η / 4)) by dsimp only [σ₀]; ring, Real.rpow_add hX_pos, Real.rpow_one,
      Real.rpow_def_of_pos hX_pos]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hX_pos.le
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hη_ge hlogX_nn
    linarith [show -c_V * Real.log X / (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ) =
        -(Real.log X * (c_V / (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ))) by ring,
      show Real.log X * -(η / 4) = -(Real.log X * (η / 4)) by ring]
  have h1_le_Xexp : 1 ≤ X * Real.exp (-c_V * Real.log X / (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : c_V * Real.log X / (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ) ≤ Real.log X := by
      have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      exact (div_le_self (by positivity) h1).trans (by nlinarith)
    have h3 : Real.exp (-Real.log X) ≤ Real.exp (-c_V * Real.log X / (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ)) :=
      Real.exp_le_exp.mpr (by rw [neg_mul, neg_div]; linarith)
    calc (1 : ℝ) = X * Real.exp (-Real.log X) := by rw [Real.exp_neg, Real.exp_log hX_pos]; field_simp [hX_pos.ne']
      _ ≤ X * Real.exp (-c_V * Real.log X / (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h3 hX_pos.le
  -- Integrability & tail bound on `Re s = 2`
  have h2_pt : ∀ y : ℝ, ‖g (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ X ^ 2 * B₂ / (1 + y ^ 2) := fun y => by
    dsimp only [g]; rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre2 : (((2 : ℝ) : ℂ) + (y : ℂ) * I).re = 2 := by simp
    have hld2 : ‖-deriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I) / riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I)‖ ≤ B₂ := by
      rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp)]
      have hs2 := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I) (by simp)
      refine (norm_tsum_le_tsum_norm hs2.norm).trans (le_of_eq (tsum_congr fun n => ?_))
      by_cases hn : n = 0
      · simp [hn]
      · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        have : (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I).re = (2 : ℂ).re := by simp
        rw [this]
    have hden : 1 + y ^ 2 ≤ ‖(((2 : ℝ) : ℂ) + (y : ℂ) * I) * (((2 : ℝ) : ℂ) + (y : ℂ) * I + 1)‖ := by
      have := norm_s_mul_s_add_one_ge (σ := 2) (y := y) (by norm_num); linarith
    rw [hre2, Real.rpow_two]
    calc X ^ 2 * (‖-deriv riemannZeta _ / riemannZeta _‖ / _) ≤ X ^ 2 * (B₂ / (1 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ hB₂_nn hld2 (by positivity) hden) (sq_nonneg X)
      _ = X ^ 2 * B₂ / (1 + y ^ 2) := by ring
  have hint2 : Integrable (fun y : ℝ => g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hcont : Continuous (fun y : ℝ => g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      set s₀ : ℂ := ((2 : ℝ) : ℂ) + (y : ℂ) * I
      have hne1 : s₀ + (u : ℂ) * I ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₀] at this
      have hnz : riemannZeta (s₀ + (u : ℂ) * I) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s₀])
      have hana := differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds hne1)
      have hd_g : DifferentiableAt ℂ g s₀ :=
        (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))).mul
          ((DifferentiableAt.comp (g := fun w => -deriv riemannZeta w / riemannZeta w) (f := fun z => z + (u : ℂ) * I) s₀
            ((hana.deriv.differentiableAt.neg).div hana.differentiableAt hnz) (differentiableAt_id.add (differentiableAt_const _))).div
            (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1)))
            (mul_ne_zero (fun h => by have := congrArg Complex.re h; simp [s₀] at this)
              (fun h => by have := congrArg Complex.re h; simp [s₀] at this; norm_num at this)))
      exact ContinuousAt.comp (g := g) (f := fun t : ℝ => ((2 : ℝ) : ℂ) + (t : ℂ) * I) hd_g.continuousAt
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hint_inv : Integrable (fun y : ℝ => (1 : ℝ) / (1 + y ^ 2)) := by simpa [one_div] using integrable_inv_one_add_sq
    refine (hint_inv.const_mul (X ^ 2 * B₂)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    exact (h2_pt y).trans_eq (by ring)
  have hsplit_2 : ∫ y : ℝ, g (((2 : ℝ) : ℂ) + (y : ℂ) * I) =
      (∫ y in (-R_cut)..R_cut, g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) +
      ∫ y in (Set.Icc (-R_cut) R_cut)ᶜ, g (((2 : ℝ) : ℂ) + (y : ℂ) * I) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact (MeasureTheory.integral_add_compl measurableSet_Icc hint2).symm
  have htail_2 : ‖∫ y in (Set.Icc (-R_cut) R_cut)ᶜ, g (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 2 * B₂ := by
    have hint_inv : Integrable (fun y : ℝ => (1 : ℝ) / (1 + y ^ 2)) := by simpa [one_div] using integrable_inv_one_add_sq
    calc ‖∫ y in (Set.Icc (-R_cut) R_cut)ᶜ, g (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y in (Set.Icc (-R_cut) R_cut)ᶜ, ‖g (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in (Set.Icc (-R_cut) R_cut)ᶜ, (X ^ 2 * B₂) * ((1 : ℝ) / (1 + y ^ 2)) :=
          setIntegral_mono_on hint2.norm.integrableOn (hint_inv.const_mul _).integrableOn measurableSet_Icc.compl
            fun y _ => (h2_pt y).trans_eq (by ring)
      _ = (X ^ 2 * B₂) * ∫ y in (Set.Icc (-R_cut) R_cut)ᶜ, (1 : ℝ) / (1 + y ^ 2) := integral_const_mul _ _
      _ ≤ (X ^ 2 * B₂) * (2 / R_cut) := mul_le_mul_of_nonneg_left (integral_inv_one_add_sq_tail_vk hR_pos) (by positivity)
      _ ≤ 2 * B₂ := by
          have hX2_le_R : X ^ 2 ≤ R_cut := by dsimp only [R_cut]; linarith [abs_nonneg u]
          have hdiv1 : X ^ 2 / R_cut ≤ 1 := (div_le_one hR_pos).mpr hX2_le_R
          calc (X ^ 2 * B₂) * (2 / R_cut) = (2 * B₂) * (X ^ 2 / R_cut) := by ring
            _ ≤ (2 * B₂) * 1 := mul_le_mul_of_nonneg_left hdiv1 (by positivity)
            _ = 2 * B₂ := by ring
  -- Finite-rectangle residue theorem on `[σ₀, 2] × [-R_cut, R_cut]`
  let p : ℂ := 1 - (u : ℂ) * I
  let A : ℂ := (X : ℂ) ^ p / (p * (p + 1))
  have hrect_eq : (1 / (2 * Real.pi) : ℂ) * (∫ y in (-R_cut)..R_cut, g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      A + (1 / (2 * Real.pi) : ℂ) * (∫ y in (-R_cut)..R_cut, g ((σ₀ : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * Real.pi * I)) * (HIntegral g σ₀ 2 (-R_cut) - HIntegral g σ₀ 2 R_cut) :=
    rieszSum_vk_rect_identity hX_pos hR_pos (by dsimp only [R_cut]; nlinarith only [hX]) (by dsimp only [T_box]; linarith)
      hσ₀_lo hσ₀_lt1 hnz_box
  -- Bound the 3 pieces: pole `A`, horizontal edges `HIntegral`, and left vertical edge at `σ₀`
  have hA_norm : ‖A‖ ≤ X / (1 + u ^ 2) := by
    dsimp only [A]; rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hpre : p.re = 1 := by simp [p]
    have hden : 1 + u ^ 2 ≤ ‖p * (p + 1)‖ := by
      rw [show p = ((1 : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * I by simp [p]; ring]
      simpa [neg_sq] using norm_s_mul_s_add_one_ge (σ := 1) (y := -u) zero_lt_one
    rw [hpre, Real.rpow_one]; exact div_le_div_of_nonneg_left hX_pos.le (by positivity) hden
  have hH_bd : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖HIntegral g σ₀ 2 (sgn * R_cut)‖ ≤ 2 * C_ld * (Real.log (T_box + 17)) ^ 2 := fun sgn hsgn => by
    have hpt : ∀ x ∈ Set.uIcc σ₀ 2, ‖g ((x : ℂ) + ((sgn * R_cut : ℝ) : ℂ) * I)‖ ≤
        C_ld * (Real.log (T_box + 17)) ^ 2 := fun x hx => by
      rw [Set.uIcc_of_le (by linarith only [hσ₀_lt1])] at hx
      dsimp only [g]; rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((x : ℂ) + ((sgn * R_cut : ℝ) : ℂ) * I).re = x := by simp
      have hsabs : |sgn * R_cut| = R_cut := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR_pos]
      have habs_im : 5 ≤ |sgn * R_cut + u| ∧ |sgn * R_cut + u| ≤ T_box := by
        have h1 := abs_sub_abs_le_abs_sub (sgn * R_cut) (-u); rw [sub_neg_eq_add, abs_neg, hsabs] at h1
        have h2 := abs_add_le (sgn * R_cut) u; rw [hsabs] at h2
        exact ⟨by dsimp only [R_cut] at h1 ⊢; nlinarith only [h1, hX, abs_nonneg u],
          by dsimp only [T_box, R_cut] at h2 ⊢; nlinarith only [h2, hX, abs_nonneg u]⟩
      rw [show (x : ℂ) + ((sgn * R_cut : ℝ) : ℂ) * I + (u : ℂ) * I = (x : ℂ) + ((sgn * R_cut + u : ℝ) : ℂ) * I by push_cast; ring]
      have hld := hld_hor x (sgn * R_cut + u) hx.1 hx.2 habs_im.1 habs_im.2
      have hden : R_cut ^ 2 ≤ ‖((x : ℂ) + ((sgn * R_cut : ℝ) : ℂ) * I) * ((x : ℂ) + ((sgn * R_cut : ℝ) : ℂ) * I + 1)‖ := by
        have h1 : R_cut ≤ ‖(x : ℂ) + ((sgn * R_cut : ℝ) : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * R_cut : ℝ) : ℂ) * I)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at this
          linarith only [this, hsabs]
        have h2 : R_cut ≤ ‖(x : ℂ) + ((sgn * R_cut : ℝ) : ℂ) * I + 1‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * R_cut : ℝ) : ℂ) * I + 1)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add, one_im] at this
          linarith only [this, hsabs]
        rw [norm_mul, sq]; exact mul_le_mul h1 h2 hR_pos.le (norm_nonneg _)
      have hX_pow : X ^ x ≤ X ^ 2 := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hX]) hx.2).trans_eq (Real.rpow_two X)
      have hX2_le : X ^ 2 / R_cut ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hR_pos)).mpr
        (pow_le_pow_left₀ hX_pos.le (by dsimp only [R_cut]; nlinarith only [hX, abs_nonneg u] : X ≤ R_cut) 2)
      rw [hre]
      calc X ^ x * (‖-deriv riemannZeta _ / riemannZeta _‖ / _)
          ≤ X ^ 2 * ((C_ld * (Real.log (T_box + 17)) ^ 2) / R_cut ^ 2) :=
            mul_le_mul hX_pow (div_le_div₀ (by positivity) hld (sq_pos_of_pos hR_pos) hden) (by positivity) (sq_nonneg X)
        _ = (C_ld * (Real.log (T_box + 17)) ^ 2) * (X ^ 2 / R_cut ^ 2) := by ring
        _ ≤ C_ld * (Real.log (T_box + 17)) ^ 2 := mul_le_of_le_one_right (by positivity) hX2_le
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hpt x (Set.uIoc_subset_uIcc hx))
    dsimp only [HIntegral]
    calc ‖∫ x in σ₀..(2 : ℝ), g ((x : ℂ) + ((sgn * R_cut : ℝ) : ℂ) * I)‖
        ≤ (C_ld * (Real.log (T_box + 17)) ^ 2) * |(2 : ℝ) - σ₀| := hbd
      _ ≤ (C_ld * (Real.log (T_box + 17)) ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith only [hσ₀_lt1])]; linarith only [hσ₀_lo]) (by positivity)
      _ = 2 * C_ld * (Real.log (T_box + 17)) ^ 2 := by ring
  have hleft_bd : ‖(1 / (2 * Real.pi) : ℂ) * ∫ y in (-R_cut)..R_cut, g ((σ₀ : ℂ) + (y : ℂ) * I)‖ ≤
      10 * C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2 := by
    have hpt : ∀ y ∈ Set.Icc (-R_cut) R_cut, ‖g ((σ₀ : ℂ) + (y : ℂ) * I)‖ ≤
        (2 * C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2) * ((1 : ℝ) / (1 + y ^ 2)) := fun y hy => by
      dsimp only [g]; rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((σ₀ : ℂ) + (y : ℂ) * I).re = σ₀ := by simp
      have hyu : |y + u| ≤ T_box := by
        have hy_le : |y| ≤ R_cut := abs_le.mpr hy
        have hu_le : |u| ≤ R_cut := by dsimp only [R_cut]; nlinarith only [hX, abs_nonneg u]
        exact (abs_add_le y u).trans (by dsimp only [T_box]; linarith only [hy_le, hu_le])
      rw [show (σ₀ : ℂ) + (y : ℂ) * I + (u : ℂ) * I = (σ₀ : ℂ) + ((y + u : ℝ) : ℂ) * I by push_cast; ring]
      have hld := hld_left (y + u) hyu
      have hden : (1 / 2 : ℝ) * (1 + y ^ 2) ≤ ‖((σ₀ : ℂ) + (y : ℂ) * I) * ((σ₀ : ℂ) + (y : ℂ) * I + 1)‖ := by
        have := norm_s_mul_s_add_one_ge (σ := σ₀) (y := y) (by linarith only [hσ₀_lo]); nlinarith only [this, sq_nonneg y, hσ₀_lo]
      rw [hre]
      calc X ^ σ₀ * (‖-deriv riemannZeta _ / riemannZeta _‖ / _)
          ≤ X ^ σ₀ * ((C_ld * (Real.log (T_box + 17)) ^ 2) / ((1 / 2 : ℝ) * (1 + y ^ 2))) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hld (by positivity) hden) (by positivity)
        _ = (2 * C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2) * ((1 : ℝ) / (1 + y ^ 2)) := by
            field_simp [show (1 : ℝ) + y ^ 2 ≠ 0 by positivity]
    have hcont_l : ContinuousOn (fun y : ℝ => g ((σ₀ : ℂ) + (y : ℂ) * I)) (Set.Icc (-R_cut) R_cut) := fun y hy => by
      set s₀ : ℂ := (σ₀ : ℂ) + (y : ℂ) * I
      have hne1 : s₀ + (u : ℂ) * I ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₀] at this; linarith only [this, hσ₀_lt1]
      have hyu : |y + u| ≤ T_box := (abs_add_le y u).trans (by dsimp only [T_box, R_cut]; linarith only [abs_le.mpr hy, abs_nonneg u, sq_nonneg X])
      have hnz : riemannZeta (s₀ + (u : ℂ) * I) ≠ 0 := by
        have h := hnz_box σ₀ (y + u) le_rfl hyu (by rw [show (σ₀ : ℂ) + ((y + u : ℝ) : ℂ) * I = s₀ + (u : ℂ) * I by dsimp only [s₀]; push_cast; ring]; exact hne1)
        rwa [show (σ₀ : ℂ) + ((y + u : ℝ) : ℂ) * I = s₀ + (u : ℂ) * I by dsimp only [s₀]; push_cast; ring] at h
      have hana := differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds hne1)
      have hd_g : DifferentiableAt ℂ g s₀ :=
        (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))).mul
          ((DifferentiableAt.comp (g := fun w => -deriv riemannZeta w / riemannZeta w) (f := fun v => v + (u : ℂ) * I) s₀
            ((hana.deriv.differentiableAt.neg).div hana.differentiableAt hnz) (differentiableAt_id.add (differentiableAt_const _))).div
            (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1)))
            (mul_ne_zero (fun h => by have := congrArg Complex.re h; simp [s₀] at this; linarith only [this, hσ₀_lo])
              (fun h => by have := congrArg Complex.re h; simp [s₀] at this; linarith only [this, hσ₀_lo])))
      exact (ContinuousAt.comp (g := g) (f := fun t : ℝ => (σ₀ : ℂ) + (t : ℂ) * I) hd_g.continuousAt
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
    have hint_inv : Integrable (fun y : ℝ => (1 : ℝ) / (1 + y ^ 2)) volume := by simpa [one_div] using integrable_inv_one_add_sq
    have hinv_le4 : ∫ y in Set.Icc (-R_cut) R_cut, (1 : ℝ) / (1 + y ^ 2) ≤ 4 := by
      calc ∫ y in Set.Icc (-R_cut) R_cut, (1 : ℝ) / (1 + y ^ 2)
          ≤ ∫ y : ℝ, (1 : ℝ) / (1 + y ^ 2) := setIntegral_le_integral hint_inv (Filter.Eventually.of_forall fun _ => by positivity)
        _ = Real.pi := by simp [one_div]
        _ ≤ 4 := by linarith only [Real.pi_lt_four]
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hinv1 : 1 / (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ (by linarith only [Real.pi_gt_three]) (by positivity)
    rw [intervalIntegral.integral_of_le (by linarith only [hR_pos]), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hint_le : ‖∫ y in Set.Icc (-R_cut) R_cut, g ((σ₀ : ℂ) + (y : ℂ) * I)‖ ≤
        8 * C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2 := by
      calc _ ≤ ∫ y in Set.Icc (-R_cut) R_cut, ‖g ((σ₀ : ℂ) + (y : ℂ) * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in Set.Icc (-R_cut) R_cut, (2 * C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2) * ((1 : ℝ) / (1 + y ^ 2)) :=
            setIntegral_mono_on hcont_l.norm.integrableOn_Icc (hint_inv.const_mul _).integrableOn measurableSet_Icc hpt
        _ = (2 * C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2) * ∫ y in Set.Icc (-R_cut) R_cut, (1 : ℝ) / (1 + y ^ 2) :=
            integral_const_mul _ _
        _ ≤ (2 * C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2) * 4 := mul_le_mul_of_nonneg_left hinv_le4 (by positivity)
        _ = 8 * C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2 := by ring
    calc 1 / (2 * Real.pi) * ‖∫ y in Set.Icc (-R_cut) R_cut, g ((σ₀ : ℂ) + (y : ℂ) * I)‖
        ≤ 1 * (8 * C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2) := mul_le_mul hinv1 hint_le (norm_nonneg _) zero_le_one
      _ ≤ 10 * C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2 := by
          have hnn : 0 ≤ C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2 := by positivity
          linarith only [hnn]
  -- Combine all 4 pieces!
  rw [hsplit_2, mul_add, hrect_eq]
  have h1pi : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact div_le_one_of_le₀ (by linarith only [Real.pi_gt_three]) (by positivity)
  have h1piI : ‖(1 / (2 * Real.pi * I) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
    exact div_le_one_of_le₀ (by linarith only [Real.pi_gt_three]) (by positivity)
  have hH_comb : ‖(1 / (2 * Real.pi * I) : ℂ) * (HIntegral g σ₀ 2 (-R_cut) - HIntegral g σ₀ 2 R_cut)‖ ≤
      4 * C_ld * (Real.log (T_box + 17)) ^ 2 := by
    rw [norm_mul]
    have h1 := (norm_sub_le _ _).trans (add_le_add (by simpa using hH_bd (-1) (Or.inr rfl)) (by simpa using hH_bd 1 (Or.inl rfl)))
    exact (mul_le_of_le_one_left (norm_nonneg _) h1piI).trans (by linarith only [h1])
  have htail_comb : ‖(1 / (2 * Real.pi) : ℂ) * ∫ y in (Set.Icc (-R_cut) R_cut)ᶜ, g (((2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 2 * B₂ := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h1pi).trans htail_2
  have hlog_sq : (Real.log (T_box + 17)) ^ 2 ≤ 9 * (Real.log (X + |u| + 16)) ^ 2 := by
    have h := pow_le_pow_left₀ hlogT_pos.le hlog_cmp 2; rw [mul_pow] at h; norm_num at h; exact h
  set E_exp : ℝ := X * Real.exp (-c_V * Real.log X / (Real.log (X + |u| + 16)) ^ (3 / 4 : ℝ))
  have hE_ge1 : 1 ≤ E_exp := h1_le_Xexp
  have hE_pos : 0 < E_exp := by linarith only [hE_ge1]
  set z₂ : ℂ := (1 / (2 * Real.pi) : ℂ) * (∫ y in (-R_cut)..R_cut, g ((σ₀ : ℂ) + (y : ℂ) * I))
  set z₃ : ℂ := (1 / (2 * Real.pi * I)) * (HIntegral g σ₀ 2 (-R_cut) - HIntegral g σ₀ 2 R_cut)
  set z₄ : ℂ := (1 / (2 * Real.pi) : ℂ) * ∫ y in (Set.Icc (-R_cut) R_cut)ᶜ, g (((2 : ℝ) : ℂ) + (y : ℂ) * I)
  have htot : ‖A + z₂ - z₃ + z₄‖ ≤
      X / (1 + u ^ 2) + (10 * C_ld * E_exp + 4 * C_ld) * (9 * (Real.log (X + |u| + 16)) ^ 2) + 2 * B₂ := by
    have htri : ‖A + z₂ - z₃ + z₄‖ ≤ ‖A‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ := norm_add_sub_add_le A z₂ z₃ z₄
    have hleft' : 10 * C_ld * X ^ σ₀ * (Real.log (T_box + 17)) ^ 2 ≤ 10 * C_ld * E_exp * (Real.log (T_box + 17)) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXσ₀_le (by positivity)) (sq_nonneg _)
    have hcomb1 : (10 * C_ld * E_exp + 4 * C_ld) * (Real.log (T_box + 17)) ^ 2 ≤
        (10 * C_ld * E_exp + 4 * C_ld) * (9 * (Real.log (X + |u| + 16)) ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    linarith only [htri, hA_norm, hleft_bd, hH_comb, htail_comb, hleft', hcomb1]
  have h2B2 : 2 * B₂ ≤ 2 * B₂ * (E_exp * (Real.log (X + |u| + 16)) ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by nlinarith only [hE_ge1, hlog_base_ge2])
  have h4Cld : 4 * C_ld * (9 * (Real.log (X + |u| + 16)) ^ 2) ≤ 36 * C_ld * (E_exp * (Real.log (X + |u| + 16)) ^ 2) := by
    have hnn : 0 ≤ 36 * C_ld * (Real.log (X + |u| + 16)) ^ 2 := by positivity
    nlinarith only [hE_ge1, hnn]
  refine htot.trans ?_
  have hnn1 : 0 ≤ X / (1 + u ^ 2) := by positivity
  have hnn2 : 0 ≤ E_exp * (Real.log (X + |u| + 16)) ^ 2 := by positivity
  have htermA : X / (1 + u ^ 2) ≤ C_V * (X / (1 + u ^ 2)) :=
    le_mul_of_one_le_left hnn1 (by dsimp only [C_V]; linarith only [hB₂_nn, hCld_pos])
  have htermB : (10 * C_ld * E_exp + 4 * C_ld) * (9 * (Real.log (X + |u| + 16)) ^ 2) + 2 * B₂ ≤
      C_V * (E_exp * (Real.log (X + |u| + 16)) ^ 2) := by
    have h90 : (10 * C_ld * E_exp + 4 * C_ld) * (9 * (Real.log (X + |u| + 16)) ^ 2) =
        90 * C_ld * (E_exp * (Real.log (X + |u| + 16)) ^ 2) + 4 * C_ld * (9 * (Real.log (X + |u| + 16)) ^ 2) := by ring
    have hle_c : 90 * C_ld + 36 * C_ld + 2 * B₂ ≤ C_V := by dsimp only [C_V]; linarith only [hB₂_nn, hCld_pos]
    have hmul := mul_le_mul_of_nonneg_right hle_c hnn2
    linarith only [h90, h2B2, h4Cld, hmul]
  have hdist : C_V * (X / (1 + u ^ 2) + E_exp * (Real.log (X + |u| + 16)) ^ 2) =
      C_V * (X / (1 + u ^ 2)) + C_V * (E_exp * (Real.log (X + |u| + 16)) ^ 2) := by ring
  linarith only [htermA, htermB, hdist]

private lemma conj_natCast_cpow_mul_I_vk {n : ℕ} (hn : 0 < n) (t : ℝ) :
    starRingEnd ℂ ((n : ℂ) ^ ((t : ℂ) * I)) = (n : ℂ) ^ (-(t : ℂ) * I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    ← Complex.ofReal_log hn_pos.le, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma natCast_cpow_neg_mul_pos_vk {n : ℕ} (hn : 0 < n) (t₁ t₂ : ℝ) :
    (n : ℂ) ^ (-(t₁ : ℂ) * I) * (n : ℂ) ^ ((t₂ : ℂ) * I) = (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I) := by
  rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]; congr 1; push_cast; ring

private lemma sum_fin_succ_eq_sum_Ioc_vk {M : ℕ} (f : ℕ → ℂ) (hf0 : f 0 = 0) :
    ∑ i : Fin (M + 1), f i.1 = ∑ n ∈ Finset.Ioc 0 M, f n := by
  rw [Fin.sum_univ_eq_sum_range (fun n => f n) (M + 1)]
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ioc 0 M) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp), hf0, zero_add]

/-- **Headline Unconditional MR16 Lemma 11 (`halasz_primes_uncond`):**
Completely unconditional (zero RH!), saving `1 / log N₁` automatically via `vonMangoldt` Gram
weighting + VK finite-rectangle bound (`rieszSum_vonMangoldt_vk_bound`):
`∑ t ∈ 𝒯, ‖∑ p ∈ S, a p * p^{-it}‖^2 ≤ C₁₁ * (N₂ / log N₁ + |𝒯| * N₂ * exp(-c_V' * log N₂ / (log(N₂ + T + 16))^{3/4}) * (log(N₂ + T + 16))^2 / log N₁) * ∑ p ∈ S, ‖a p‖^2`. -/
theorem halasz_primes_uncond :
    ∃ c_V C₁₁ : ℝ, 0 < c_V ∧ 0 < C₁₁ ∧
      ∀ (N₁ N₂ : ℕ), 2 ≤ N₁ → N₁ ≤ N₂ →
        ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → S ⊆ Finset.Icc N₁ N₂ →
          ∀ (a : ℕ → ℂ) (T : ℝ), 0 ≤ T →
            ∀ (𝒯 : Finset ℝ),
              (∀ t ∈ 𝒯, |t| ≤ T) →
              (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
              ∑ t ∈ 𝒯, ‖∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
                C₁₁ * ((N₂ : ℝ) / Real.log (N₁ : ℝ) +
                  (𝒯.card : ℝ) * (N₂ : ℝ) *
                    Real.exp (-c_V * Real.log (N₂ : ℝ) / (Real.log ((N₂ : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
                    (Real.log ((N₂ : ℝ) + T + 16)) ^ 2 / Real.log (N₁ : ℝ)) *
                  ∑ p ∈ S, ‖a p‖ ^ 2 := by
  obtain ⟨c_V0, C_V, hcV0, _, hCV, hriesz⟩ := rieszSum_vonMangoldt_vk_bound
  set c_V : ℝ := c_V0 / 2
  refine ⟨c_V, 160 * C_V, by positivity, by positivity, fun N₁ N₂ hN₁ hN₁₂ S hS_pr hS_sub a T hT 𝒯 h𝒯_bd h𝒯_sep => ?_⟩
  have hlogN1_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  let M : ℕ := 2 * N₂
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N₂)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  let w : ℕ → ℝ := fun n => 1 - (n : ℝ) / (M : ℝ)
  have hw_nn : ∀ n : ℕ, n ≤ M → 0 ≤ w n := fun n hn => by
    dsimp only [w]; linarith [(div_le_one hM_pos).mpr (by exact_mod_cast hn : (n : ℝ) ≤ (M : ℝ))]
  have hw_half : ∀ n : ℕ, n ≤ N₂ → (1 / 2 : ℝ) ≤ w n := fun n hn => by
    dsimp only [w, M]
    have h1 : (n : ℝ) / ((2 * N₂ : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith [show (n : ℝ) ≤ (N₂ : ℝ) by exact_mod_cast hn]
    linarith
  let E := EuclideanSpace ℂ (Fin (M + 1))
  let v : ℝ → E := fun t => WithLp.toLp 2 (fun i : Fin (M + 1) =>
    if i.1 = 0 then 0 else ((Real.sqrt (ArithmeticFunction.vonMangoldt i.1 * w i.1) : ℝ) : ℂ) * (i.1 : ℂ) ^ ((t : ℂ) * I))
  let x : E := WithLp.toLp 2 (fun i : Fin (M + 1) =>
    if i.1 ∈ S then a i.1 / ((Real.sqrt (Real.log (i.1 : ℝ) * w i.1) : ℝ) : ℂ) else 0)
  have hinner_x : ∀ t : ℝ, inner ℂ (v t) x = ∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I) := fun t => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [Pi.star_apply]
    have hrew : ∑ i : Fin (M + 1), x i * star (v t i) =
        ∑ i : Fin (M + 1), (if i.1 ∈ S then a i.1 * (i.1 : ℂ) ^ (-(t : ℂ) * I) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [v, x]
      by_cases hmem : i.1 ∈ S
      · have hpr : i.1.Prime := hS_pr i.1 hmem
        have hIcc := Finset.mem_Icc.mp (hS_sub hmem)
        have hΛ := ArithmeticFunction.vonMangoldt_apply_prime hpr
        have hsq_ne : ((Real.sqrt (Real.log (i.1 : ℝ) * w i.1) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (Real.log_pos (by exact_mod_cast hpr.one_lt))
            (lt_of_lt_of_le (by norm_num) (hw_half i.1 hIcc.2)))).ne'
        simp only [hmem, ↓reduceIte, hpr.ne_zero, hΛ, star_mul', RCLike.star_def, Complex.conj_ofReal,
          conj_natCast_cpow_mul_I_vk hpr.pos t]
        field_simp [hsq_ne]
      · simp [hmem]
    rw [hrew, sum_fin_succ_eq_sum_Ioc_vk (fun n => if n ∈ S then a n * (n : ℂ) ^ (-(t : ℂ) * I) else 0)
      (by have h0 : 0 ∉ S := fun h => (hS_pr 0 h).ne_zero rfl; simp [h0])]
    have hsub : S ⊆ Finset.Ioc 0 M := fun p hp => by
      have h := Finset.mem_Icc.mp (hS_sub hp); exact Finset.mem_Ioc.mpr ⟨by omega, by dsimp only [M]; omega⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => by simp [hp]
    · intro n _ hnot; simp [hnot]
  have hnorm_x : ‖x‖ ^ 2 ≤ (2 / Real.log (N₁ : ℝ)) * ∑ p ∈ S, ‖a p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrew : ∑ i : Fin (M + 1), ‖x i‖ ^ 2 = ∑ i : Fin (M + 1), (if i.1 ∈ S then ‖a i.1‖ ^ 2 / (Real.log (i.1 : ℝ) * w i.1) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [x]
      by_cases hmem : i.1 ∈ S
      · have hpr := hS_pr i.1 hmem
        have hIcc := Finset.mem_Icc.mp (hS_sub hmem)
        simp only [hmem, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt (mul_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ (i.1 : ℝ) by exact_mod_cast hpr.one_lt.le)) (le_trans (by norm_num) (hw_half i.1 hIcc.2)))]
      · simp [hmem]
    rw [hrew, Fin.sum_univ_eq_sum_range (fun n => if n ∈ S then ‖a n‖ ^ 2 / (Real.log (n : ℝ) * w n) else 0) (M + 1)]
    have hsub : S ⊆ Finset.range (M + 1) := fun p hp =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp (hS_sub hp)).2; dsimp only [M]; omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
      simp only [hp, ↓reduceIte]
      have hIcc := Finset.mem_Icc.mp (hS_sub hp)
      have hlogp : Real.log (N₁ : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log (by exact_mod_cast (by omega : 0 < N₁)) (by exact_mod_cast hIcc.1)
      have hden : Real.log (N₁ : ℝ) / 2 ≤ Real.log (p : ℝ) * w p := by nlinarith [hw_half p hIcc.2]
      calc ‖a p‖ ^ 2 / (Real.log (p : ℝ) * w p) ≤ ‖a p‖ ^ 2 / (Real.log (N₁ : ℝ) / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
        _ = 2 / Real.log (N₁ : ℝ) * ‖a p‖ ^ 2 := by field_simp [hlogN1_pos.ne']
    · intro n _ hnot; simp [hnot]
  have hgram : ∀ t₁ t₂ : ℝ, inner ℂ (v t₁) (v t₂) =
      rieszSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) (M : ℝ) := fun t₁ t₂ => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [Pi.star_apply]
    have hrew : ∑ i : Fin (M + 1), v t₂ i * star (v t₁ i) =
        ∑ i : Fin (M + 1), (if i.1 = 0 then 0 else ((ArithmeticFunction.vonMangoldt i.1 * w i.1 : ℝ) : ℂ) * (i.1 : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) := by
      refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [v]
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal,
          conj_natCast_cpow_mul_I_vk (Nat.pos_of_ne_zero hi0) t₁]
        have hsq : ((Real.sqrt (ArithmeticFunction.vonMangoldt i.1 * w i.1) : ℝ) : ℂ) *
              ((Real.sqrt (ArithmeticFunction.vonMangoldt i.1 * w i.1) : ℝ) : ℂ) =
            ((ArithmeticFunction.vonMangoldt i.1 * w i.1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hw_nn i.1 (Nat.lt_succ_iff.mp i.2)))]
        calc ((Real.sqrt _ : ℂ) * (i.1 : ℂ) ^ ((t₂ : ℂ) * I)) * ((Real.sqrt _ : ℂ) * (i.1 : ℂ) ^ (-(t₁ : ℂ) * I))
            = ((Real.sqrt _ : ℂ) * (Real.sqrt _ : ℂ)) * ((i.1 : ℂ) ^ (-(t₁ : ℂ) * I) * (i.1 : ℂ) ^ ((t₂ : ℂ) * I)) := by ring
          _ = ((ArithmeticFunction.vonMangoldt i.1 * w i.1 : ℝ) : ℂ) * (i.1 : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I) := by
                rw [hsq, natCast_cpow_neg_mul_pos_vk (Nat.pos_of_ne_zero hi0) t₁ t₂]
    rw [hrew, sum_fin_succ_eq_sum_Ioc_vk
      (fun n => if n = 0 then 0 else ((ArithmeticFunction.vonMangoldt n * w n : ℝ) : ℂ) * (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I))
      (by simp)]
    unfold rieszSum; rw [Nat.floor_natCast M]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    simp only [hn0, ↓reduceIte, w, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]; ring
  set L_arg : ℝ := Real.log ((N₂ : ℝ) + T + 16)
  have hL_ge2 : 2 ≤ L_arg := by
    have h16 : Real.exp 2 < 16 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    simpa [L_arg, Real.log_exp] using (Real.log_lt_log (Real.exp_pos 2) (by linarith [show (0 : ℝ) ≤ (N₂ : ℝ) by positivity])).le
  let B : ℝ := 80 * C_V * ((N₂ : ℝ) + (𝒯.card : ℝ) * (N₂ : ℝ) *
    Real.exp (-c_V * Real.log (N₂ : ℝ) / L_arg ^ (3 / 4 : ℝ)) * L_arg ^ 2)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hrows : ∀ t₁ ∈ 𝒯, (∑ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖) ≤ B := fun t₁ ht₁ => by
    have hpt : ∀ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖ ≤
        C_V * ((M : ℝ) / (1 + (t₂ - t₁) ^ 2) +
          (M : ℝ) * Real.exp (-c_V * Real.log (N₂ : ℝ) / L_arg ^ (3 / 4 : ℝ)) * (4 * L_arg ^ 2)) := fun t₂ ht₂ => by
      rw [hgram t₁ t₂]
      refine (hriesz (M : ℝ) hM_ge2 (t₁ - t₂)).trans ?_
      have hsq_eq : (t₁ - t₂) ^ 2 = (t₂ - t₁) ^ 2 := by ring
      have habs_le : |t₁ - t₂| ≤ 2 * T := (abs_sub t₁ t₂).trans (by linarith [h𝒯_bd t₁ ht₁, h𝒯_bd t₂ ht₂])
      have hlog_le2 : Real.log ((M : ℝ) + |t₁ - t₂| + 16) ≤ 2 * L_arg := by
        have h1 : (M : ℝ) + |t₁ - t₂| + 16 ≤ 2 * ((N₂ : ℝ) + T + 16) := by dsimp only [M]; push_cast; linarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) (by positivity)] at h2
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hlogM_pos : 0 < Real.log ((M : ℝ) + |t₁ - t₂| + 16) :=
        Real.log_pos (by linarith [abs_nonneg (t₁ - t₂), show (0 : ℝ) ≤ (M : ℝ) by positivity])
      have hexp_cmp : Real.exp (-c_V0 * Real.log (M : ℝ) / (Real.log ((M : ℝ) + |t₁ - t₂| + 16)) ^ (3 / 4 : ℝ)) ≤
          Real.exp (-c_V * Real.log (N₂ : ℝ) / L_arg ^ (3 / 4 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hpow_le : (Real.log ((M : ℝ) + |t₁ - t₂| + 16)) ^ (3 / 4 : ℝ) ≤ 2 * L_arg ^ (3 / 4 : ℝ) := by
          calc _ ≤ (2 * L_arg) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hlogM_pos.le hlog_le2 (by norm_num)
            _ = (2 : ℝ) ^ (3 / 4 : ℝ) * L_arg ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
            _ ≤ 2 * L_arg ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 2).le) (by positivity)
        have hlogM_ge : Real.log (N₂ : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < N₂)) (by dsimp only [M]; exact_mod_cast (by omega : N₂ ≤ 2 * N₂))
        have h1 : c_V * Real.log (N₂ : ℝ) / L_arg ^ (3 / 4 : ℝ) ≤ c_V0 * Real.log (M : ℝ) / (Real.log ((M : ℝ) + |t₁ - t₂| + 16)) ^ (3 / 4 : ℝ) := by
          calc c_V * Real.log (N₂ : ℝ) / L_arg ^ (3 / 4 : ℝ)
              = c_V0 * Real.log (N₂ : ℝ) / (2 * L_arg ^ (3 / 4 : ℝ)) := by dsimp only [c_V]; ring
            _ ≤ c_V0 * Real.log (M : ℝ) / (Real.log ((M : ℝ) + |t₁ - t₂| + 16)) ^ (3 / 4 : ℝ) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogM_ge hcV0.le) (Real.rpow_pos_of_pos hlogM_pos _) hpow_le
        rw [neg_mul, neg_div, neg_mul, neg_div]; linarith
      have hsq_log : (Real.log ((M : ℝ) + |t₁ - t₂| + 16)) ^ 2 ≤ 4 * L_arg ^ 2 := by
        have h := pow_le_pow_left₀ hlogM_pos.le hlog_le2 2; rw [mul_pow] at h; norm_num at h; exact h
      rw [hsq_eq]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hexp_cmp hM_pos.le) hsq_log (sq_nonneg _) (by positivity))) hCV.le
    calc ∑ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖
        ≤ C_V * ((M : ℝ) * (∑ t₂ ∈ 𝒯, (1 : ℝ) / (1 + (t₂ - t₁) ^ 2)) +
            (𝒯.card : ℝ) * ((M : ℝ) * Real.exp (-c_V * Real.log (N₂ : ℝ) / L_arg ^ (3 / 4 : ℝ)) * (4 * L_arg ^ 2))) := by
          refine (Finset.sum_le_sum hpt).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; congr 1; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C_V * ((M : ℝ) * 10 + (𝒯.card : ℝ) * ((M : ℝ) * Real.exp (-c_V * Real.log (N₂ : ℝ) / L_arg ^ (3 / 4 : ℝ)) * (4 * L_arg ^ 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (sum_inv_one_add_sq_well_spaced 𝒯 t₁ h𝒯_sep) hM_pos.le) le_rfl) hCV.le
      _ ≤ B := by
          have hMc : (M : ℝ) = 2 * (N₂ : ℝ) := by dsimp only [M]; push_cast; rfl
          dsimp only [B]; rw [hMc]
          have h1 : 0 ≤ (N₂ : ℝ) := Nat.cast_nonneg N₂
          have h2 : 0 ≤ (𝒯.card : ℝ) * (N₂ : ℝ) * Real.exp (-c_V * Real.log (N₂ : ℝ) / L_arg ^ (3 / 4 : ℝ)) * L_arg ^ 2 := by positivity
          nlinarith [hCV]
  have hgs := gram_large_sieve 𝒯 v hB_nn hrows x
  simp_rw [hinner_x] at hgs
  calc ∑ t ∈ 𝒯, ‖∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
      ≤ B * ‖x‖ ^ 2 := hgs
    _ ≤ B * ((2 / Real.log (N₁ : ℝ)) * ∑ p ∈ S, ‖a p‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_x hB_nn
    _ = 160 * C_V * ((N₂ : ℝ) / Real.log (N₁ : ℝ) +
          (𝒯.card : ℝ) * (N₂ : ℝ) * Real.exp (-c_V * Real.log (N₂ : ℝ) / L_arg ^ (3 / 4 : ℝ)) * L_arg ^ 2 / Real.log (N₁ : ℝ)) *
        ∑ p ∈ S, ‖a p‖ ^ 2 := by dsimp only [B]; ring

/-- Concrete non-vacuity witness for `LargeValuesPrimes`. -/
example :
    ∃ c_V C₁₁ : ℝ, 0 < c_V ∧ 0 < C₁₁ ∧
      ∑ t ∈ ({(0 : ℝ)} : Finset ℝ), ‖∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℂ) * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        C₁₁ * ((3 : ℝ) / Real.log (2 : ℝ) +
          (({(0 : ℝ)} : Finset ℝ).card : ℝ) * (3 : ℝ) *
            Real.exp (-c_V * Real.log (3 : ℝ) / (Real.log ((3 : ℝ) + (0 : ℝ) + 16)) ^ (3 / 4 : ℝ)) *
            (Real.log ((3 : ℝ) + (0 : ℝ) + 16)) ^ 2 / Real.log (2 : ℝ)) *
          ∑ _p ∈ ({2, 3} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2 := by
  obtain ⟨c_V, C₁₁, hcV, hC, hmain⟩ := halasz_primes_uncond
  exact ⟨c_V, C₁₁, hcV, hC, hmain 2 3 le_rfl (by omega) {2, 3}
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)
    (by intro p hp; simp at hp ⊢; omega) (fun _ => 1) 0 le_rfl {0} (by simp) (by simp)⟩

end BallotBessel.ShortExpSum
