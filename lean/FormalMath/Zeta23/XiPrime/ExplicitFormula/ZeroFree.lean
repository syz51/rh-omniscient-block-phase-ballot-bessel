/-
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`zeta23/Zeta23/XiPrime/ExplicitFormula/ZeroFree.lean`).
SPDX-License-Identifier: Apache-2.0
Local modifications: split under `FormalMath.Zeta23.XiPrime.ExplicitFormula.ZeroFree` to stay under 700 lines for Lean `v4.36.0`.
-/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ExplicitFormula/ZeroFree.lean — (F2): every zero of ξ′ lies in the open critical strip.

TARGETS (interface: Zeta23/XiPrime/ExplicitFormula.lean §2):
  re_logDeriv_xi_pos            : 1 ≤ Re s → 0 < Re ξ′/ξ(s)
  xiDeriv_ne_zero_of_one_le_re  : 1 ≤ Re s → ξ′(s) ≠ 0
  xiDeriv_ne_zero_of_re_nonpos  : Re s ≤ 0 → ξ′(s) ≠ 0
  xiDerivZerosInStrip_holds     : XiDerivZerosInStrip
all four in namespace Zeta23.XiPrime; every auxiliary statement lives in Zeta23.XiPrime.ZeroFree.

ROUTE (Hadamard-free; no product formula for ξ is used).  Fix s with ξ(s) ≠ 0, put s′ := reflect s
= 1 − s̄ and the weight  wt s w := 1/(s − w) − 1/(s′ − w)  (two simple poles, O(|w|⁻²) at ∞).
(1) Weighted argument principle with a MEROMORPHIC weight (generic, on top of
    Zeta23.Analytic.residueTheorem_finset): (1/2πi)∮ g·f′/f = Σ_{zeros ρ} ord_ρ(f) g(ρ) + Σ_{poles q of g} r_q f′/f(q).
(2) Applied to f = ξ (entire; zeros = nontrivial zeros of ζ with the same order) and g = wt s on the
    SQUARE [1 − R, R] × [−R, R] at a good height R = R_j of Zeta23.WeilEF.good_heights:
      (1/2πi)∮ = Σ_{|γ_ρ|<R} m_ρ wt s ρ − ξ′/ξ(s) + ξ′/ξ(s′).
(3) The whole border integral → 0 as j → ∞: on the border |wt s| ≤ 4|s − s′|/R² while
    |ξ′/ξ| ≤ C(log²(j+10) + log(2+R)) (good heights + Γℝ′/Γℝ growth in the strip; Stirling for ψ and
    |ζ′/ζ| bounded to the right of 3/2; the functional equation ξ′/ξ(1−w) = −ξ′/ξ(w) to the left),
    and the perimeter is 8R − 2: total O(log²j / j).  [Growing the square kills the vertical sides
    directly, so no full-line integrals are needed, as opposed to sending R → ∞ at fixed width and
    then the width → ∞.]
    The finite zero sums → the tsum over Zeta23.zetaZeroConfig (|wt s ρ| ≤ C_s/(1+|γ_ρ|²) and
    Zeta23.WeilEF.zero_sum_inv_sq).  Hence  ξ′/ξ(s) − ξ′/ξ(s′) = Σ'_ρ m_ρ wt s ρ.
(4) Symmetry: ξ′/ξ(s′) = −conj ξ′/ξ(s), so the left side is 2 Re ξ′/ξ(s); and
    Re wt s ρ = Re 1/(s−ρ) + Re 1/(s − reflect ρ), so reindexing by the involution ρ ↦ reflect ρ of the
    zero set gives  Re ξ′/ξ(s) = Σ'_ρ m_ρ (σ − β)/|s − ρ|²  (re_logDeriv_xi_eq_tsum).
(5) For σ ≥ 1 every term is > 0 (β < 1) and a zero exists (Riemann–von Mangoldt), so Re ξ′/ξ(s) > 0 and
    ξ′(s) = ξ(s)·ξ′/ξ(s) ≠ 0; σ ≤ 0 follows from ξ′(1−s) = −ξ′(s) (Seam.xiDeriv_one_sub).
-/
import FormalMath.Zeta23.XiPrime.ExplicitFormula.ZeroFreePart2

open scoped BigOperators ComplexConjugate
open Complex MeasureTheory Set Filter Topology Asymptotics

noncomputable section

namespace Zeta23
namespace XiPrime
namespace ZeroFree

/-- a point off the zero set is at distance ≫_s (1 + |γ_ρ|²)^{1/2} from every zero ρ. -/
theorem exists_normSq_sub_ge {s : ℂ} (hxi : xi s ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ,
    IsNontrivialZero ρ → c * (1 + Complex.normSq (gammaOf ρ)) ≤ Complex.normSq (s - ρ) := by
  classical
  set t : ℝ := s.im with ht
  have hfin := zetaSeam.finite_window (t - 1) (t + 1)
  set F : Finset ℂ := hfin.toFinset with hF
  have hmemF : ∀ ρ : ℂ, ρ ∈ F ↔ IsNontrivialZero ρ ∧ t - 1 < ρ.im ∧ ρ.im ≤ t + 1 := by
    intro ρ; rw [hF, Set.Finite.mem_toFinset]; rfl
  -- a positive lower bound d for normSq (s − ρ) over the finitely many zeros at height within 1 of t
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ ρ ∈ F, d ≤ Complex.normSq (s - ρ) := by
    by_cases hne : F.Nonempty
    · refine ⟨F.inf' hne (fun ρ => Complex.normSq (s - ρ)), ?_, fun ρ hρ => Finset.inf'_le _ hρ⟩
      obtain ⟨ρ₀, hρ₀, heq⟩ := Finset.exists_mem_eq_inf' hne (fun ρ => Complex.normSq (s - ρ))
      rw [heq]
      refine Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun h => hxi ?_))
      rw [h]
      exact (xi_eq_zero_iff ρ₀).mpr ((hmemF ρ₀).mp hρ₀).1
    · exact ⟨1, one_pos, fun ρ hρ => (hne ⟨ρ, hρ⟩).elim⟩
  refine ⟨min (d / (5 / 4 + (|t| + 1) ^ 2)) (1 / (13 / 4 + 2 * t ^ 2)), lt_min (by positivity)
    (by positivity), fun ρ hρ => ?_⟩
  have hN : Complex.normSq (gammaOf ρ) = ρ.im ^ 2 + (1 / 2 - ρ.re) ^ 2 := by
    rw [Complex.normSq_apply, Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im]; ring
  have hβ1 := hρ.2.1
  have hβ2 := hρ.2.2
  have hNle : Complex.normSq (gammaOf ρ) ≤ ρ.im ^ 2 + 1 / 4 := by
    rw [hN]; nlinarith
  have hns : Complex.normSq (s - ρ) = (s.re - ρ.re) ^ 2 + (t - ρ.im) ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ht]; ring
  by_cases hwin : t - 1 < ρ.im ∧ ρ.im ≤ t + 1
  · -- a nearby zero: use d
    have hρF : ρ ∈ F := (hmemF ρ).mpr ⟨hρ, hwin⟩
    have h1 : 1 + Complex.normSq (gammaOf ρ) ≤ 5 / 4 + (|t| + 1) ^ 2 := by
      have : ρ.im ^ 2 ≤ (|t| + 1) ^ 2 := by
        have h : |ρ.im| ≤ |t| + 1 :=
          abs_le.mpr ⟨by linarith [hwin.1, neg_abs_le t], by linarith [hwin.2, le_abs_self t]⟩
        calc ρ.im ^ 2 = |ρ.im| ^ 2 := (sq_abs _).symm
          _ ≤ (|t| + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      linarith
    calc min (d / (5 / 4 + (|t| + 1) ^ 2)) (1 / (13 / 4 + 2 * t ^ 2)) * (1 + Complex.normSq (gammaOf ρ))
        ≤ (d / (5 / 4 + (|t| + 1) ^ 2)) * (5 / 4 + (|t| + 1) ^ 2) := by
          apply mul_le_mul (min_le_left _ _) h1
            (by linarith [Complex.normSq_nonneg (gammaOf ρ)]) (by positivity)
      _ = d := by field_simp
      _ ≤ Complex.normSq (s - ρ) := hd ρ hρF
  · -- a far zero: |t − Im ρ| ≥ 1
    have hfar : 1 ≤ (t - ρ.im) ^ 2 := by
      rcases not_and_or.mp hwin with h | h
      · push Not at h; nlinarith
      · push Not at h; nlinarith
    have h1 : 1 + Complex.normSq (gammaOf ρ) ≤ (13 / 4 + 2 * t ^ 2) * (t - ρ.im) ^ 2 := by
      have : ρ.im ^ 2 ≤ 2 * (ρ.im - t) ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (ρ.im - 2 * t)]
      nlinarith
    calc min (d / (5 / 4 + (|t| + 1) ^ 2)) (1 / (13 / 4 + 2 * t ^ 2)) * (1 + Complex.normSq (gammaOf ρ))
        ≤ (1 / (13 / 4 + 2 * t ^ 2)) * ((13 / 4 + 2 * t ^ 2) * (t - ρ.im) ^ 2) := by
          apply mul_le_mul (min_le_right _ _) h1
            (by linarith [Complex.normSq_nonneg (gammaOf ρ)]) (by positivity)
      _ = (t - ρ.im) ^ 2 := by field_simp
      _ ≤ Complex.normSq (s - ρ) := by rw [hns]; nlinarith

/-- |wt s ρ| ≤ C_s/(1 + |γ_ρ|²) on the zero set. -/
theorem norm_wt_le_zero {s : ℂ} (hxi : xi s ≠ 0) : ∃ C : ℝ, ∀ ρ : ℂ, IsNontrivialZero ρ →
    ‖wt s ρ‖ ≤ C / (1 + Complex.normSq (gammaOf ρ)) := by
  have hxi' : xi (reflect s) ≠ 0 := by
    rw [xi_reflect]; exact (map_ne_zero _).mpr hxi
  obtain ⟨c, hc, h⟩ := exists_normSq_sub_ge hxi
  obtain ⟨c', hc', h'⟩ := exists_normSq_sub_ge hxi'
  refine ⟨‖reflect s - s‖ / 2 * (1 / c + 1 / c'), fun ρ hρ => ?_⟩
  have hz : xi ρ = 0 := (xi_eq_zero_iff ρ).mpr hρ
  have h1 : s - ρ ≠ 0 := sub_ne_zero.mpr (fun e => hxi (e ▸ hz))
  have h2 : reflect s - ρ ≠ 0 := sub_ne_zero.mpr (fun e => hxi' (e ▸ hz))
  set N : ℝ := 1 + Complex.normSq (gammaOf ρ) with hNdef
  have hN : 0 < N := by rw [hNdef]; linarith [Complex.normSq_nonneg (gammaOf ρ)]
  have ha : c * N ≤ ‖s - ρ‖ ^ 2 := by rw [Complex.sq_norm]; exact h ρ hρ
  have hb : c' * N ≤ ‖reflect s - ρ‖ ^ 2 := by rw [Complex.sq_norm]; exact h' ρ hρ
  have ha0 : 0 < ‖s - ρ‖ := norm_pos_iff.mpr h1
  have hb0 : 0 < ‖reflect s - ρ‖ := norm_pos_iff.mpr h2
  rw [wt_eq s ρ h1 h2, norm_div, norm_mul]
  -- 1/(ab) ≤ (1/a² + 1/b²)/2 ≤ (1/(cN) + 1/(c′N))/2
  have key : 1 / (‖s - ρ‖ * ‖reflect s - ρ‖) ≤ (1 / (c * N) + 1 / (c' * N)) / 2 := by
    have hab : 1 / (‖s - ρ‖ * ‖reflect s - ρ‖) ≤ (1 / ‖s - ρ‖ ^ 2 + 1 / ‖reflect s - ρ‖ ^ 2) / 2 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (‖s - ρ‖ - ‖reflect s - ρ‖), mul_pos ha0 hb0]
    have h3 : 1 / ‖s - ρ‖ ^ 2 ≤ 1 / (c * N) :=
      one_div_le_one_div_of_le (by positivity) ha
    have h4 : 1 / ‖reflect s - ρ‖ ^ 2 ≤ 1 / (c' * N) :=
      one_div_le_one_div_of_le (by positivity) hb
    linarith
  calc ‖reflect s - s‖ / (‖s - ρ‖ * ‖reflect s - ρ‖)
      = ‖reflect s - s‖ * (1 / (‖s - ρ‖ * ‖reflect s - ρ‖)) := by ring
    _ ≤ ‖reflect s - s‖ * ((1 / (c * N) + 1 / (c' * N)) / 2) :=
        mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = ‖reflect s - s‖ / 2 * (1 / c + 1 / c') / N := by
        field_simp

/-- Σ_ρ m_ρ φ(ρ) converges absolutely whenever |φ(ρ)| ≤ C/(1 + |γ_ρ|²) on the zeros. -/
theorem summable_mult_mul {φ : ℂ → ℂ} {C : ℝ}
    (hφ : ∀ ρ : ℂ, IsNontrivialZero ρ → ‖φ ρ‖ ≤ C / (1 + Complex.normSq (gammaOf ρ))) :
    Summable (fun ρ : zetaZeroConfig.carrier => (zeroMult ρ : ℂ) * φ ρ) := by
  have hS := (Zeta23.WeilEF.zero_sum_inv_sq zetaSeam).mul_left C
  refine Summable.of_norm_bounded hS (fun ρ => ?_)
  have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
  rw [norm_mul, Complex.norm_natCast]
  have hN : 0 < 1 + Complex.normSq (gammaOf (ρ : ℂ)) := by
    linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))]
  calc (zeroMult (ρ : ℂ) : ℝ) * ‖φ ρ‖
      ≤ (zeroMult (ρ : ℂ) : ℝ) * (C / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) :=
        mul_le_mul_of_nonneg_left (hφ ρ hρ) (Nat.cast_nonneg _)
    _ = C * ((zeroMult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) := by
        field_simp

/-- the finite zero sums over {|Im ρ| < R_j} converge to the tsum (generic form of
Zeta23.WeilEF.zero_sum_limit). -/
theorem zero_sum_limit_gen {φ : ℂ → ℂ}
    (hφ : Summable (fun ρ : zetaZeroConfig.carrier => (zeroMult ρ : ℂ) * φ ρ))
    {R : ℕ → ℝ} (hR : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8) {Z : ℕ → Finset ℂ}
    (hZ : ∀ j : ℕ, ((Z j : Set ℂ) = {ρ : ℂ | IsNontrivialZero ρ ∧ -R j < ρ.im ∧ ρ.im < R j})) :
    Tendsto (fun j : ℕ => ∑ ρ ∈ Z j, (zeroMult ρ : ℂ) * φ ρ) atTop
      (𝓝 (∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℂ) * φ ρ)) := by
  classical
  set g : zetaZeroConfig.carrier → ℂ := fun ρ => (zeroMult ρ : ℂ) * φ ρ with hg
  have hsum : Summable g := hφ
  have hmemZ : ∀ j ρ, ρ ∈ Z j ↔ IsNontrivialZero ρ ∧ -R j < ρ.im ∧ ρ.im < R j := by
    intro j ρ
    rw [← Finset.mem_coe, hZ j]
    rfl
  set sF : ℕ → Finset zetaZeroConfig.carrier :=
    fun j => (Z j).subtype (· ∈ zetaZeroConfig.carrier) with hsdef
  have hsum_eq : ∀ j, ∑ x ∈ sF j, g x = ∑ ρ ∈ Z j, (zeroMult ρ : ℂ) * φ ρ := by
    intro j
    have h1 := Finset.sum_subtype_eq_sum_filter (s := Z j)
      (p := (· ∈ zetaZeroConfig.carrier)) (fun ρ : ℂ => (zeroMult ρ : ℂ) * φ ρ)
    have h2 : (Z j).filter (· ∈ zetaZeroConfig.carrier) = Z j := by
      apply Finset.filter_true_of_mem
      intro ρ hρ
      exact ((hmemZ j ρ).mp hρ).1
    rw [h2] at h1
    rw [← h1]
  have hRmono : ∀ i j : ℕ, i ≤ j → R i ≤ R j := by
    intro i j hij
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [(hR i).2, (hR j).1]
  have hmono : Monotone sF := by
    intro i j hij x hx
    rw [Finset.mem_subtype, hmemZ] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    have := hRmono i j hij
    exact ⟨h1, by linarith, by linarith⟩
  have hexh : ∀ b : Finset zetaZeroConfig.carrier, ∃ j, b ≤ sF j := by
    intro b
    set M : ℝ := ∑ x ∈ b, |((x : ℂ)).im| with hM
    have hMle : ∀ x ∈ b, |((x : ℂ)).im| ≤ M := fun x hx =>
      Finset.single_le_sum (f := fun x : zetaZeroConfig.carrier => |((x : ℂ)).im|)
        (fun _ _ => abs_nonneg _) hx
    obtain ⟨j, hj⟩ := exists_nat_gt M
    refine ⟨j, fun x hx => ?_⟩
    rw [Finset.mem_subtype, hmemZ]
    have hx0 : IsNontrivialZero (x : ℂ) := x.2
    have habs := abs_le.mp (hMle x hx)
    have hRj := (hR j).1
    exact ⟨hx0, by linarith [habs.1], by linarith [habs.2]⟩
  have hs_tend : Tendsto sF atTop atTop := tendsto_atTop_atTop_of_monotone hmono hexh
  have hT : Tendsto (fun S : Finset zetaZeroConfig.carrier => ∑ x ∈ S, g x) atTop
      (𝓝 (∑' x, g x)) := by
    have hHas := hsum.hasSum
    simp only [HasSum, SummationFilter.unconditional_filter] at hHas
    exact hHas
  have := hT.comp hs_tend
  refine this.congr (fun j => ?_)
  simp only [Function.comp_apply, hsum_eq]

theorem summable_wt {s : ℂ} (hxi : xi s ≠ 0) :
    Summable (fun ρ : zetaZeroConfig.carrier => (zeroMult ρ : ℂ) * wt s ρ) := by
  obtain ⟨C, hC⟩ := norm_wt_le_zero hxi
  exact summable_mult_mul hC

/-- **ξ′/ξ(s) − ξ′/ξ(1 − s̄) = Σ'_ρ m_ρ [1/(s−ρ) − 1/(1 − s̄ − ρ)]**  (ξ(s) ≠ 0; the tsum converges
absolutely by summable_wt hxi). -/
theorem logDeriv_xi_sub_reflect {s : ℂ} (hxi : xi s ≠ 0) :
    logDeriv xi s - logDeriv xi (reflect s)
      = ∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℂ) * wt s ρ := by
  by_cases hs : s.re = 1 / 2
  · -- s = reflect s and the weight vanishes identically
    have hsr : reflect s = s := by
      apply Complex.ext <;> norm_num [reflect, hs]
    have hwt : ∀ w, wt s w = 0 := fun w => by simp [wt, hsr]
    simp [hsr, hwt]
  obtain ⟨Cg, hCg, R, hR⟩ := Zeta23.WeilEF.good_heights
  have hRb : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8 := fun j => ⟨(hR j).1, (hR j).2.1⟩
  have hgood : ∀ j : ℕ, ∀ p : ℂ, (p.im = R j ∨ p.im = -R j) → 1 / 2 ≤ p.re → p.re ≤ 2 →
      riemannZeta p ≠ 0 ∧ ‖logDeriv riemannZeta p‖ ≤ Cg * (Real.log ((j : ℝ) + 10)) ^ 2 :=
    fun j => (hR j).2.2
  have hZex : ∀ j : ℕ, ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZero ρ ∧ -R j < ρ.im ∧ ρ.im < R j}) := by
    intro j
    have hfin : {ρ : ℂ | IsNontrivialZero ρ ∧ -R j < ρ.im ∧ ρ.im < R j}.Finite :=
      (zetaSeam.finite_window (-R j) (R j)).subset (fun ρ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.le⟩)
    exact ⟨hfin.toFinset, hfin.coe_toFinset⟩
  choose Z hZ using hZex
  have hlim := zero_sum_limit_gen (summable_wt hxi) hRb hZ
  have hI := tendsto_rectangleIntegral s hCg hRb hgood
  have hev : ∀ᶠ j : ℕ in atTop,
      RectangleIntegral' (fun p => wt s p * logDeriv xi p) (zc (R j)) (wc (R j))
        = (∑ ρ ∈ Z j, (zeroMult ρ : ℂ) * wt s ρ) - logDeriv xi s + logDeriv xi (reflect s) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖s‖)] with j hj
    have hRj : ‖s‖ + 2 ≤ R j := by
      have h1 := (hRb j).1
      have h2 : (⌈‖s‖⌉₊ : ℝ) ≤ j := by exact_mod_cast hj
      linarith [Nat.le_ceil ‖s‖]
    obtain ⟨Z', hZ', hid⟩ := square_identity hxi hs hRj (fun p hp h1 h2 => (hgood j p hp h1 h2).1)
    have : Z' = Z j := Finset.coe_injective (hZ'.trans (hZ j).symm)
    rw [← this]
    exact hid
  have h2 : Tendsto (fun j => (∑ ρ ∈ Z j, (zeroMult ρ : ℂ) * wt s ρ) - logDeriv xi s
      + logDeriv xi (reflect s)) atTop (𝓝 0) := hI.congr' hev
  have h3 : Tendsto (fun j => (∑ ρ ∈ Z j, (zeroMult ρ : ℂ) * wt s ρ) - logDeriv xi s
      + logDeriv xi (reflect s)) atTop
      (𝓝 ((∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℂ) * wt s ρ) - logDeriv xi s
        + logDeriv xi (reflect s))) :=
    (hlim.sub_const _).add_const _
  have := tendsto_nhds_unique h2 h3
  linear_combination this

/-! ## §F. Real parts: the partial-fraction formula for Re ξ′/ξ, and positivity -/

theorem re_one_div (s ρ : ℂ) : ((1 : ℂ) / (s - ρ)).re = (s.re - ρ.re) / Complex.normSq (s - ρ) := by
  rw [one_div, Complex.inv_re, Complex.sub_re]

theorem re_wt (s ρ : ℂ) :
    (wt s ρ).re = ((1 : ℂ) / (s - ρ)).re + ((1 : ℂ) / (s - reflect ρ)).re := by
  have h : reflect s - ρ = -conj (s - reflect ρ) := by
    simp only [reflect, map_sub, map_one, Complex.conj_conj]; ring
  unfold wt
  rw [Complex.sub_re, h, one_div, one_div, one_div, Complex.inv_re, Complex.inv_re, Complex.inv_re,
    Complex.normSq_neg, Complex.normSq_conj, Complex.neg_re, Complex.conj_re]
  ring

theorem summable_re_one_div {s : ℂ} (hxi : xi s ≠ 0) :
    Summable (fun ρ : zetaZeroConfig.carrier =>
      (zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ))) := by
  obtain ⟨c, hc, h⟩ := exists_normSq_sub_ge hxi
  have hS := (Zeta23.WeilEF.zero_sum_inv_sq zetaSeam).mul_left ((|s.re| + 1) / c)
  refine Summable.of_norm_bounded hS (fun ρ => ?_)
  have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
  set N : ℝ := 1 + Complex.normSq (gammaOf (ρ : ℂ)) with hNdef
  have hN : 0 < N := by rw [hNdef]; linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))]
  have hcN : c * N ≤ Complex.normSq (s - ρ) := h ρ hρ
  have hpos : 0 < Complex.normSq (s - ρ) := lt_of_lt_of_le (by positivity) hcN
  have hnum : |s.re - (ρ : ℂ).re| ≤ |s.re| + 1 := by
    have := hρ.2.1; have := hρ.2.2
    calc |s.re - (ρ : ℂ).re| ≤ |s.re| + |(ρ : ℂ).re| := abs_sub _ _
      _ ≤ |s.re| + 1 := by rw [abs_of_pos (a := (ρ : ℂ).re) (by assumption)]; linarith
  rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_div, abs_of_pos hpos]
  calc (zeroMult (ρ : ℂ) : ℝ) * (|s.re - (ρ : ℂ).re| / Complex.normSq (s - ρ))
      ≤ (zeroMult (ρ : ℂ) : ℝ) * ((|s.re| + 1) / (c * N)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact div_le_div₀ (by positivity) hnum (by positivity) hcN
    _ = (|s.re| + 1) / c * ((zeroMult (ρ : ℂ) : ℝ) / N) := by
        field_simp

/-- the involution ρ ↦ 1 − ρ̄ of the zero set. -/
def reflectEquiv : zetaZeroConfig.carrier ≃ zetaZeroConfig.carrier where
  toFun ρ := ⟨reflect ρ, zetaZeroConfig.reflect_mem ρ ρ.2⟩
  invFun ρ := ⟨reflect ρ, zetaZeroConfig.reflect_mem ρ ρ.2⟩
  left_inv ρ := by ext; simp [reflect]
  right_inv ρ := by ext; simp [reflect]

theorem tsum_re_one_div_reflect (s : ℂ) :
    ∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - reflect ρ)).re
      = ∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re := by
  rw [← Equiv.tsum_eq reflectEquiv
    (fun ρ : zetaZeroConfig.carrier => (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re)]
  refine tsum_congr (fun ρ => ?_)
  have hm : zeroMult (reflect (ρ : ℂ)) = zeroMult ρ := zetaZeroConfig.mult_reflect ρ ρ.2
  simp only [reflectEquiv, Equiv.coe_fn_mk, hm]

/-- **Re ξ′/ξ(s) = Σ'_ρ m_ρ (σ − β)/|s − ρ|²** over the distinct nontrivial zeros ρ = β + iγ of ζ
weighted by their multiplicity, for every s with ξ(s) ≠ 0 — inside the strip too.  The tsum is a
genuine sum, not Lean's junk value 0: summable_re_one_div hxi proves absolute convergence. -/
theorem re_logDeriv_xi_eq_tsum {s : ℂ} (hxi : xi s ≠ 0) :
    (logDeriv xi s).re = ∑' ρ : zetaZeroConfig.carrier,
      (zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) := by
  have hmain := congrArg Complex.re (logDeriv_xi_sub_reflect hxi)
  rw [logDeriv_xi_reflect, Complex.sub_re, Complex.neg_re, Complex.conj_re, sub_neg_eq_add,
    Complex.re_tsum (summable_wt hxi)] at hmain
  have hterm : ∀ ρ : zetaZeroConfig.carrier, ((zeroMult ρ : ℂ) * wt s ρ).re
      = (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re
        + (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - reflect ρ)).re := by
    intro ρ
    rw [show (zeroMult (ρ : ℂ) : ℂ) = ((zeroMult (ρ : ℂ) : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul, re_wt]
    ring
  simp_rw [hterm] at hmain
  have hS1 : Summable fun ρ : zetaZeroConfig.carrier =>
      (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re :=
    (summable_re_one_div hxi).congr (fun ρ => by rw [re_one_div])
  have hS2 : Summable fun ρ : zetaZeroConfig.carrier =>
      (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - reflect ρ)).re := by
    have := (Equiv.summable_iff reflectEquiv (f := fun ρ : zetaZeroConfig.carrier =>
      (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re)).mpr hS1
    refine this.congr (fun ρ => ?_)
    have hm : zeroMult (reflect (ρ : ℂ)) = zeroMult ρ := zetaZeroConfig.mult_reflect ρ ρ.2
    simp only [Function.comp_apply, reflectEquiv, Equiv.coe_fn_mk, hm]
  rw [hS1.tsum_add hS2, tsum_re_one_div_reflect, ← two_mul] at hmain
  have : (logDeriv xi s).re
      = ∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re := by
    linarith
  rw [this]
  exact tsum_congr (fun ρ => by rw [re_one_div])

/-- ζ has a nontrivial zero (Riemann–von Mangoldt: N(T,2T) ≫ T log T). -/
theorem exists_isNontrivialZero : ∃ ρ : ℂ, IsNontrivialZero ρ := by
  have hRvM := Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts
  have h1 := Zeta23.Assembly.eventually_N_ge zetaZeroConfig hRvM
  have h2 : ∀ᶠ T : ℝ in atTop, 4 * Real.pi < T * l T :=
    Zeta23.Assembly.tendsto_Tl_atTop.eventually_gt_atTop _
  obtain ⟨T, hT1, hT2⟩ := (h1.and h2).exists
  have hpos : (0 : ℝ) < (zetaZeroConfig.N T (2 * T) : ℝ) := by
    refine lt_of_lt_of_le ?_ hT1
    rw [lt_div_iff₀ (by positivity), zero_mul]
    linarith [Real.pi_pos]
  have hne : (zetaZeroConfig.window T (2 * T)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [ZeroConfig.N, h] at hpos
  obtain ⟨ρ, hρ, _⟩ := hne
  exact ⟨ρ, hρ⟩

theorem xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  rw [Ne, xi_eq_zero_iff]
  rintro ⟨_, _, h⟩
  linarith

end ZeroFree

open ZeroFree in
/-- **Re ξ′/ξ(s) > 0 for Re s ≥ 1.** -/
theorem re_logDeriv_xi_pos {s : ℂ} (hs : 1 ≤ s.re) : 0 < (logDeriv xi s).re := by
  have hxi := xi_ne_zero_of_one_le_re hs
  rw [re_logDeriv_xi_eq_tsum hxi]
  have hsum := summable_re_one_div hxi
  have hpos : ∀ ρ : zetaZeroConfig.carrier,
      0 < (zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) := by
    intro ρ
    have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
    have hm : (1 : ℝ) ≤ zeroMult (ρ : ℂ) := by exact_mod_cast zetaSeam.one_le_mult ρ hρ
    have h1 : 0 < s.re - (ρ : ℂ).re := by linarith [hρ.2.2]
    have h2 : 0 < Complex.normSq (s - ρ) :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun h => by rw [h] at hs; linarith [hρ.2.2]))
    exact mul_pos (by linarith) (div_pos h1 h2)
  obtain ⟨ρ₀, hρ₀⟩ := exists_isNontrivialZero
  exact hsum.tsum_pos (fun ρ => (hpos ρ).le) ⟨ρ₀, hρ₀⟩ (hpos _)

theorem xiDeriv_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xiDeriv s ≠ 0 := by
  have h := re_logDeriv_xi_pos hs
  intro h0
  have : logDeriv xi s = 0 := by
    rw [logDeriv_apply, show deriv xi s = xiDeriv s from rfl, h0, zero_div]
  rw [this] at h
  simp at h

theorem xiDeriv_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) : xiDeriv s ≠ 0 := by
  have h1 : 1 ≤ (1 - s).re := by simp; linarith
  have := xiDeriv_ne_zero_of_one_le_re h1
  rw [xiDeriv_one_sub] at this
  exact neg_ne_zero.mp this

/-- **(F2), unconditionally**: every zero of ξ′ lies in the open critical strip. -/
theorem xiDerivZerosInStrip_holds : XiDerivZerosInStrip := by
  intro ρ hρ
  by_contra h
  rcases not_and_or.mp h with h1 | h1
  · exact xiDeriv_ne_zero_of_re_nonpos (not_lt.mp h1) hρ
  · exact xiDeriv_ne_zero_of_one_le_re (not_lt.mp h1) hρ

end XiPrime
end Zeta23

/-- Module export witness: `Zeta23.XiPrime.xiDerivZerosInStrip_holds` is well-typed in the ported environment. -/
example := @Zeta23.XiPrime.xiDerivZerosInStrip_holds
