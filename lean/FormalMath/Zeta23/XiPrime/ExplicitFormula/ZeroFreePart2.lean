/-
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`zeta23/Zeta23/XiPrime/ExplicitFormula/ZeroFree.lean`).
SPDX-License-Identifier: Apache-2.0
Local modifications: split under `FormalMath.Zeta23.XiPrime.ExplicitFormula.ZeroFreePart2` to stay under 700 lines for Lean `v4.36.0`.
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
import FormalMath.Zeta23.XiPrime.ExplicitFormula.ZeroFreePart1

open scoped BigOperators ComplexConjugate
open Complex MeasureTheory Set Filter Topology Asymptotics

noncomputable section

namespace Zeta23
namespace XiPrime
namespace ZeroFree

/-- ‖ξ′/ξ(w)‖ ≤ C log(2 + |w|) for Re w ≥ 3/2  (ξ′/ξ = Γℝ′/Γℝ + 1/w + 1/(w−1) + ζ′/ζ). -/
theorem norm_logDeriv_xi_le_far : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 3 / 2 ≤ w.re →
    ‖logDeriv xi w‖ ≤ C * Real.log (2 + ‖w‖) := by
  obtain ⟨C, hC, hΓ⟩ := norm_logDeriv_Gammaℝ_le_far
  obtain ⟨M, hM0, hζ⟩ := norm_logDeriv_zeta_le_far
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C + (3 + M) / Real.log 2, by positivity, fun w hw => ?_⟩
  have hL : Real.log 2 ≤ Real.log (2 + ‖w‖) :=
    Real.log_le_log two_pos (by linarith [norm_nonneg w])
  have hw0 : 0 < w.re := by linarith
  have hw1 : w ≠ 1 := fun h => by rw [h, Complex.one_re] at hw; norm_num at hw
  have hζne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
  rw [logDeriv_xi_eq hw0 hw1 hζne, Lfn]
  have hn1 : ‖1 / w‖ ≤ 1 := by
    rw [norm_div, norm_one, div_le_one (by
      linarith [le_trans (le_abs_self _) (Complex.abs_re_le_norm w)])]
    linarith [le_trans (le_abs_self _) (Complex.abs_re_le_norm w)]
  have hn2 : ‖1 / (w - 1)‖ ≤ 2 := by
    have : 1 / 2 ≤ ‖w - 1‖ := by
      calc (1 / 2 : ℝ) ≤ |(w - 1).re| := by
            rw [Complex.sub_re, Complex.one_re, abs_of_pos (by linarith)]; linarith
        _ ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  calc ‖logDeriv Gammaℝ w + 1 / w + 1 / (w - 1) + logDeriv riemannZeta w‖
      ≤ ‖logDeriv Gammaℝ w‖ + ‖1 / w‖ + ‖1 / (w - 1)‖ + ‖logDeriv riemannZeta w‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ C * Real.log (2 + ‖w‖) + 1 + 2 + M := by
        linarith [hΓ w (by linarith), hζ w hw]
    _ = C * Real.log (2 + ‖w‖) + ((3 + M) / Real.log 2) * Real.log 2 := by field_simp; ring
    _ ≤ C * Real.log (2 + ‖w‖) + ((3 + M) / Real.log 2) * Real.log (2 + ‖w‖) := by
        have : 0 ≤ (3 + M) / Real.log 2 := by positivity
        nlinarith
    _ = (C + (3 + M) / Real.log 2) * Real.log (2 + ‖w‖) := by ring

/-- On the horizontal segments Im w = ±R, −1/2 ≤ Re w ≤ 3/2 of a good height R (ζ ≠ 0 and
‖ζ′/ζ‖ ≤ L on Im = ±R, 1/2 ≤ Re ≤ 2): ‖ξ′/ξ(w)‖ ≤ C (L + log(2 + R)). -/
theorem norm_logDeriv_xi_le_goodHeight : ∃ C : ℝ, 0 < C ∧ ∀ (L R : ℝ), 1 ≤ L → 1 ≤ R →
    (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 →
      riemannZeta p ≠ 0 ∧ ‖logDeriv riemannZeta p‖ ≤ L) →
    ∀ w : ℂ, (w.im = R ∨ w.im = -R) → -1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ‖logDeriv xi w‖ ≤ C * (L + Real.log (2 + R)) := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := Zeta23.WeilEF.norm_logDeriv_Gammaℝ_le
  refine ⟨CΓ + 3, by positivity, fun L R hL hR hgood => ?_⟩
  -- the right half 1/2 ≤ Re w ≤ 3/2 first
  have aux : ∀ w : ℂ, (w.im = R ∨ w.im = -R) → 1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ‖logDeriv xi w‖ ≤ (CΓ + 3) * (L + Real.log (2 + R)) := by
    intro w him h1 h2
    have habs : |w.im| = R := by
      rcases him with h | h
      · rw [h, abs_of_pos (by linarith)]
      · rw [h, abs_neg, abs_of_pos (by linarith)]
    have hw0 : 0 < w.re := by linarith
    have hw1 : w ≠ 1 := fun h => by
      rw [h, Complex.one_im] at habs; rw [← habs] at hR; simp at hR; linarith
    obtain ⟨hζne, hζb⟩ := hgood w him h1 (by linarith)
    rw [logDeriv_xi_eq hw0 hw1 hζne, Lfn]
    have hnorm : R ≤ ‖w‖ := habs ▸ Complex.abs_im_le_norm w
    have hn1 : ‖1 / w‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (by linarith)]; linarith
    have hn2 : ‖1 / (w - 1)‖ ≤ 1 := by
      have : R ≤ ‖w - 1‖ := by
        have := Complex.abs_im_le_norm (w - 1)
        rwa [Complex.sub_im, Complex.one_im, sub_zero, habs] at this
      rw [norm_div, norm_one, div_le_one (by linarith)]; linarith
    have hG : ‖logDeriv Gammaℝ w‖ ≤ CΓ * Real.log (2 + R) := by
      have := hΓ w.re w.im h1 h2
      rwa [Complex.re_add_im, habs] at this
    have hlog0 : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
    calc ‖logDeriv Gammaℝ w + 1 / w + 1 / (w - 1) + logDeriv riemannZeta w‖
        ≤ ‖logDeriv Gammaℝ w‖ + ‖1 / w‖ + ‖1 / (w - 1)‖ + ‖logDeriv riemannZeta w‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ CΓ * Real.log (2 + R) + 1 + 1 + L := by linarith
      _ ≤ (CΓ + 3) * (L + Real.log (2 + R)) := by nlinarith
  intro w him h1 h2
  rcases le_or_gt (1 / 2 : ℝ) w.re with hre | hre
  · exact aux w him hre h2
  · -- reflect: ξ′/ξ(w) = −ξ′/ξ(1 − w)
    have e : logDeriv xi w = -logDeriv xi (1 - w) := by
      rw [← logDeriv_xi_one_sub (1 - w), sub_sub_cancel]
    rw [e, norm_neg]
    apply aux (1 - w)
    · rcases him with h | h
      · right; simp [h]
      · left; simp [h]
    · simp; linarith
    · simp; linarith

/-- lower-left corner of the square contour [1 − R, R] × [−R, R]. -/
def zc (R : ℝ) : ℂ := ((1 - R : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I

/-- upper-right corner of the square contour [1 − R, R] × [−R, R]. -/
def wc (R : ℝ) : ℂ := ((R : ℝ) : ℂ) + ((R : ℝ) : ℂ) * I

@[simp] theorem zc_re (R : ℝ) : (zc R).re = 1 - R := by simp [zc]
@[simp] theorem zc_im (R : ℝ) : (zc R).im = -R := by simp [zc]
@[simp] theorem wc_re (R : ℝ) : (wc R).re = R := by simp [wc]
@[simp] theorem wc_im (R : ℝ) : (wc R).im = R := by simp [wc]

/-- ‖ξ′/ξ‖ ≤ C (L + log(2 + R)) on the whole border of the square at a good height R ≥ 2. -/
theorem norm_logDeriv_xi_le_border : ∃ C : ℝ, 0 < C ∧ ∀ (L R : ℝ), 1 ≤ L → 2 ≤ R →
    (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 →
      riemannZeta p ≠ 0 ∧ ‖logDeriv riemannZeta p‖ ≤ L) →
    ∀ p ∈ RectangleBorder (zc R) (wc R), ‖logDeriv xi p‖ ≤ C * (L + Real.log (2 + R)) := by
  obtain ⟨C₁, hC₁, hmid⟩ := norm_logDeriv_xi_le_goodHeight
  obtain ⟨C₂, hC₂, hfar⟩ := norm_logDeriv_xi_le_far
  refine ⟨C₁ + 2 * C₂, by positivity, fun L R hL hR hgood p hp => ?_⟩
  have hlog0 : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  have hLl : Real.log (2 + R) ≤ L + Real.log (2 + R) := by linarith
  -- size of border points
  have hpR : p ∈ Rectangle (zc R) (wc R) := rectangleBorder_subset_rectangle _ _ hp
  have hmem : (1 - R ≤ p.re ∧ p.re ≤ R) ∧ (-R ≤ p.im ∧ p.im ≤ R) := by
    simpa only [Rectangle, Complex.mem_reProdIm, zc_re, zc_im, wc_re, wc_im,
      Set.uIcc_of_le (show (1 - R : ℝ) ≤ R by linarith),
      Set.uIcc_of_le (show (-R : ℝ) ≤ R by linarith), Set.mem_Icc] using hpR
  have hpn : ‖p‖ ≤ 2 * R := by
    calc ‖p‖ ≤ |p.re| + |p.im| := Complex.norm_le_abs_re_add_abs_im p
      _ ≤ R + R := add_le_add (abs_le.mpr ⟨by linarith [hmem.1.1], hmem.1.2⟩)
          (abs_le.mpr ⟨hmem.2.1, hmem.2.2⟩)
      _ = 2 * R := by ring
  -- log(2 + |q|) ≤ 2 log(2 + R) whenever |q| ≤ 2R + 2
  have hlogq : ∀ q : ℂ, ‖q‖ ≤ 2 * R + 2 → Real.log (2 + ‖q‖) ≤ 2 * Real.log (2 + R) := by
    intro q hq
    have e : 2 * Real.log (2 + R) = Real.log ((2 + R) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [e]
    apply Real.log_le_log (by positivity)
    nlinarith [norm_nonneg q]
  -- far right, far left (by reflection), middle
  have hR' : ∀ q : ℂ, ‖q‖ ≤ 2 * R + 2 → 3 / 2 ≤ q.re →
      ‖logDeriv xi q‖ ≤ 2 * C₂ * Real.log (2 + R) := by
    intro q hq hre
    calc ‖logDeriv xi q‖ ≤ C₂ * Real.log (2 + ‖q‖) := hfar q hre
      _ ≤ C₂ * (2 * Real.log (2 + R)) := mul_le_mul_of_nonneg_left (hlogq q hq) hC₂.le
      _ = 2 * C₂ * Real.log (2 + R) := by ring
  have hL' : ∀ q : ℂ, ‖q‖ ≤ 2 * R + 1 → q.re ≤ -1 / 2 →
      ‖logDeriv xi q‖ ≤ 2 * C₂ * Real.log (2 + R) := by
    intro q hq hre
    have e : logDeriv xi q = -logDeriv xi (1 - q) := by
      rw [← logDeriv_xi_one_sub (1 - q), sub_sub_cancel]
    rw [e, norm_neg]
    apply hR' (1 - q)
    · calc ‖1 - q‖ ≤ ‖(1 : ℂ)‖ + ‖q‖ := norm_sub_le _ _
        _ ≤ 2 * R + 2 := by rw [norm_one]; linarith
    · simp; linarith
  have htot : ‖logDeriv xi p‖ ≤ 2 * C₂ * Real.log (2 + R) ∨
      ‖logDeriv xi p‖ ≤ C₁ * (L + Real.log (2 + R)) := by
    rcases le_or_gt (3 / 2 : ℝ) p.re with h1 | h1
    · exact Or.inl (hR' p (by linarith) h1)
    rcases le_or_gt p.re (-1 / 2 : ℝ) with h2 | h2
    · exact Or.inl (hL' p (by linarith) h2)
    -- middle: p must be on a horizontal side
    right
    have him : p.im = R ∨ p.im = -R := by
      simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
        zc_re, zc_im, wc_re, wc_im] at hp
      rcases hp with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩
      · exact Or.inr h'
      · exfalso; linarith
      · exact Or.inl h'
      · exfalso; linarith
    exact hmid L R hL (by linarith) hgood p him (by linarith) (by linarith)
  rcases htot with h | h
  · calc ‖logDeriv xi p‖ ≤ 2 * C₂ * Real.log (2 + R) := h
      _ ≤ 2 * C₂ * (L + Real.log (2 + R)) := mul_le_mul_of_nonneg_left hLl (by positivity)
      _ ≤ (C₁ + 2 * C₂) * (L + Real.log (2 + R)) := by nlinarith
  · calc ‖logDeriv xi p‖ ≤ C₁ * (L + Real.log (2 + R)) := h
      _ ≤ (C₁ + 2 * C₂) * (L + Real.log (2 + R)) := by nlinarith

/-- the weight: wt s w = 1/(s − w) − 1/(s′ − w), s′ = reflect s = 1 − s̄. -/
def wt (s w : ℂ) : ℂ := 1 / (s - w) - 1 / (reflect s - w)

theorem wt_eq (s w : ℂ) (h1 : s - w ≠ 0) (h2 : reflect s - w ≠ 0) :
    wt s w = (reflect s - s) / ((s - w) * (reflect s - w)) := by
  unfold wt
  field_simp
  ring

/-- on the border of the square, |wt s| ≤ 4|s − s′|/R² once R ≥ 2|s| + 4. -/
theorem norm_wt_le_border {s : ℂ} {R : ℝ} (hR : 2 * ‖s‖ + 4 ≤ R) :
    ∀ p ∈ RectangleBorder (zc R) (wc R), ‖wt s p‖ ≤ 4 * ‖s - reflect s‖ / R ^ 2 := by
  have hR0 : 0 < R := by linarith [norm_nonneg s]
  -- every point a with 2|a| + 2 ≤ R is at distance ≥ R/2 from the border
  have hdist : ∀ a : ℂ, 2 * ‖a‖ + 2 ≤ R → ∀ p ∈ RectangleBorder (zc R) (wc R), R / 2 ≤ ‖a - p‖ := by
    intro a ha p hp
    have hare : |a.re| ≤ ‖a‖ := Complex.abs_re_le_norm a
    have haim : |a.im| ≤ ‖a‖ := Complex.abs_im_le_norm a
    have h1 : |(a - p).re| ≤ ‖a - p‖ := Complex.abs_re_le_norm _
    have h2 : |(a - p).im| ≤ ‖a - p‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    have hare' := abs_le.mp hare
    have haim' := abs_le.mp haim
    simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
      zc_re, zc_im, wc_re, wc_im] at hp
    rcases hp with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩
    · -- bottom: p.im = −R
      have : R / 2 ≤ |a.im - p.im| := by rw [h']; rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    · -- left: p.re = 1 − R
      have : R / 2 ≤ |a.re - p.re| := by rw [h']; rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    · -- top: p.im = R
      have : R / 2 ≤ |a.im - p.im| := by rw [h']; rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    · -- right: p.re = R
      have : R / 2 ≤ |a.re - p.re| := by rw [h']; rw [abs_of_nonpos (by linarith)]; linarith
      linarith
  intro p hp
  have hrs : ‖reflect s‖ ≤ 1 + ‖s‖ := by
    calc ‖reflect s‖ = ‖1 - conj s‖ := rfl
      _ ≤ ‖(1 : ℂ)‖ + ‖conj s‖ := norm_sub_le _ _
      _ = 1 + ‖s‖ := by rw [norm_one, Complex.norm_conj]
  have d1 := hdist s (by linarith) p hp
  have d2 := hdist (reflect s) (by linarith) p hp
  have h1 : s - p ≠ 0 := norm_pos_iff.mp (by linarith)
  have h2 : reflect s - p ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [wt_eq s p h1 h2, norm_div, norm_mul, norm_sub_rev (reflect s) s]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul d1 d2 (by positivity) (norm_nonneg _)
  nlinarith [norm_nonneg (s - reflect s)]

/-! ## §D. The square identity at a good height -/

/-- **Square identity.**  ξ(s) ≠ 0, Re s ≠ 1/2, R ≥ |s| + 2 with ζ ≠ 0 on Im = ±R, 1/2 ≤ Re ≤ 2:
(1/2πi)∮_{∂([1−R,R]×[−R,R])} wt s · ξ′/ξ = Σ_{|Im ρ| < R} m_ρ wt s ρ − ξ′/ξ(s) + ξ′/ξ(reflect s).
(ζ ≠ 0 on Re ∈ [1/2, 2] of the lines Im = ±R keeps ALL zeros of ξ off those lines: a zero ρ with
Re ρ < 1/2 would give the zero 1 − ρ with Re ∈ (1/2, 1) on the mirrored line —
Zeta23.WeilEF.completedZeta_ne_zero_on_horizontals.) -/
theorem square_identity {s : ℂ} (hxi : xi s ≠ 0) (hs : s.re ≠ 1 / 2) {R : ℝ} (hR : ‖s‖ + 2 ≤ R)
    (hζ : ∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 → riemannZeta p ≠ 0) :
    ∃ Z : Finset ℂ, ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZero ρ ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral' (fun p => wt s p * logDeriv xi p) (zc R) (wc R)
        = (∑ ρ ∈ Z, (zeroMult ρ : ℂ) * wt s ρ) - logDeriv xi s + logDeriv xi (reflect s) := by
  classical
  have hσ := abs_le.mp (Complex.abs_re_le_norm s)
  have ht := abs_le.mp (Complex.abs_im_le_norm s)
  have hR1 : 2 ≤ R := by linarith [norm_nonneg s]
  have hre : (zc R).re ≤ (wc R).re := by simp; linarith
  have him : (zc R).im ≤ (wc R).im := by simp; linarith
  have hmem : ∀ p : ℂ, p ∈ Rectangle (zc R) (wc R) ↔
      (1 - R ≤ p.re ∧ p.re ≤ R) ∧ (-R ≤ p.im ∧ p.im ≤ R) := by
    intro p
    simp only [Rectangle, Complex.mem_reProdIm, zc_re, zc_im, wc_re, wc_im,
      Set.uIcc_of_le (show (1 - R : ℝ) ≤ R by linarith),
      Set.uIcc_of_le (show (-R : ℝ) ≤ R by linarith), Set.mem_Icc]
  have hint : ∀ p : ℂ, Rectangle (zc R) (wc R) ∈ 𝓝 p ↔
      (1 - R < p.re ∧ p.re < R) ∧ (-R < p.im ∧ p.im < R) := by
    intro p
    rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, Set.uIoo_of_le hre, Set.uIoo_of_le him,
      zc_re, zc_im, wc_re, wc_im, Set.mem_Ioo, Set.mem_Ioo]
  -- no zero of ξ on the lines Im = ±R
  have hΛ := Zeta23.WeilEF.completedZeta_ne_zero_on_horizontals (c := 3 / 2) (R := R)
    (by norm_num) le_rfl hζ
  have hnoZ : ∀ p : ℂ, (p.im = R ∨ p.im = -R) → xi p ≠ 0 := by
    intro p hp h0
    have hnz := (xi_eq_zero_iff p).mp h0
    exact hΛ p hp (by linarith [hnz.2.1]) (by linarith [hnz.2.2])
      (Zeta23.RvM.completedRiemannZeta_eq_zero_iff.mpr hnz)
  -- the zero finset
  have hfin : {ρ : ℂ | IsNontrivialZero ρ ∧ -R < ρ.im ∧ ρ.im < R}.Finite :=
    (zetaSeam.finite_window (-R) R).subset (fun ρ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.le⟩)
  set Z : Finset ℂ := hfin.toFinset with hZdef
  have hZmem : ∀ ρ, ρ ∈ Z ↔ IsNontrivialZero ρ ∧ -R < ρ.im ∧ ρ.im < R := by
    intro ρ; rw [hZdef, Set.Finite.mem_toFinset]; rfl
  refine ⟨Z, hfin.coe_toFinset, ?_⟩
  -- the two poles of the weight
  have hsr : s ≠ reflect s := by
    intro h; apply hs
    have := congrArg Complex.re h
    simp [reflect] at this; linarith
  have hxi' : xi (reflect s) ≠ 0 := by rw [xi_reflect]; exact (map_ne_zero _).mpr hxi
  set Q : Finset ℂ := {s, reflect s} with hQdef
  have hZQ : Disjoint Z Q := by
    rw [Finset.disjoint_right]
    intro q hq hqZ
    have hz := (xi_eq_zero_iff q).mpr ((hZmem q).mp hqZ).1
    simp only [hQdef, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    exacts [hxi hz, hxi' hz]
  have hsint : Rectangle (zc R) (wc R) ∈ 𝓝 s := by
    rw [hint]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hs'int : Rectangle (zc R) (wc R) ∈ 𝓝 (reflect s) := by
    rw [hint]
    have e1 : (reflect s).re = 1 - s.re := by simp [reflect]
    have e2 : (reflect s).im = s.im := by simp [reflect]
    rw [e1, e2]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hQint : ∀ q ∈ Q, Rectangle (zc R) (wc R) ∈ 𝓝 q := by
    intro q hq
    simp only [hQdef, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    exacts [hsint, hs'int]
  have hf : AnalyticOnNhd ℂ xi (Rectangle (zc R) (wc R)) := fun p _ => xi_differentiable.analyticAt p
  have hg : ∀ p ∈ Rectangle (zc R) (wc R) \ (Q : Set ℂ), AnalyticAt ℂ (wt s) p := by
    rintro p ⟨_, hpQ⟩
    simp only [hQdef, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hpQ
    have hopen : IsOpen (({s, reflect s} : Set ℂ)ᶜ) := (Set.toFinite _).isClosed.isOpen_compl
    apply DifferentiableOn.analyticAt (s := (({s, reflect s} : Set ℂ)ᶜ))
    · intro w hw
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
      have h1 : s - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw.1)
      have h2 : reflect s - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw.2)
      apply DifferentiableAt.differentiableWithinAt
      show DifferentiableAt ℂ (fun w => 1 / (s - w) - 1 / (reflect s - w)) w
      fun_prop (disch := assumption)
    · exact hopen.mem_nhds (by simp [hpQ.1, hpQ.2])
  have hborder : ∀ p ∈ RectangleBorder (zc R) (wc R), xi p ≠ 0 := by
    intro p hp h0
    have hnz := (xi_eq_zero_iff p).mp h0
    simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
      zc_re, zc_im, wc_re, wc_im] at hp
    rcases hp with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩
    · exact hnoZ p (Or.inr h') h0
    · linarith [hnz.2.1]
    · exact hnoZ p (Or.inl h') h0
    · linarith [hnz.2.2]
  have hZchar : ∀ p ∈ Rectangle (zc R) (wc R), xi p = 0 ↔ p ∈ Z := by
    intro p hp
    rw [hZmem, xi_eq_zero_iff]
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem p).mp hp
    constructor
    · intro hnz
      refine ⟨hnz, lt_of_le_of_ne hi1 (fun h => ?_), lt_of_le_of_ne hi2 (fun h => ?_)⟩
      · exact hnoZ p (Or.inr h.symm) ((xi_eq_zero_iff p).mpr hnz)
      · exact hnoZ p (Or.inl h) ((xi_eq_zero_iff p).mpr hnz)
    · exact fun h => h.1
  have hZsub : (Z : Set ℂ) ⊆ Rectangle (zc R) (wc R) := by
    intro ρ hρ
    rw [Finset.mem_coe, hZmem] at hρ
    obtain ⟨h1, h2, h3⟩ := hρ
    exact (hmem ρ).mpr ⟨⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩, h2.le, h3.le⟩
  -- principal parts of the weight: −1/(w − s) at s, +1/(w − s′) at s′
  set r : ℂ → ℂ := fun q => if q = s then -1 else 1 with hrdef
  have hr1 : r s = -1 := by simp [hrdef]
  have hr2 : r (reflect s) = 1 := by simp [hrdef, hsr.symm]
  have hnear : ∀ q ∈ Q, (wt s - fun w => r q / (w - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
    intro q hq
    simp only [hQdef, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h
    · subst h
      have hne : reflect q - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hsr)
      have hc : ContinuousAt (fun w => -(1 / (reflect q - w))) q := by
        have h1 : ContinuousAt (fun w : ℂ => reflect q - w) q := by fun_prop
        exact (continuousAt_const.div h1 hne).neg
      have hO : (fun w => -(1 / (reflect q - w))) =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
        (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
      refine hO.congr' ?_ EventuallyEq.rfl
      have hev : ∀ᶠ w in 𝓝 q, reflect q - w ≠ 0 :=
        (continuous_const.sub continuous_id).continuousAt.eventually_ne hne
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hev] with w hw hw2
      have hwq : w - q ≠ 0 := sub_ne_zero.mpr hw
      have hqw : q - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
      simp only [Pi.sub_apply, wt, hr1]
      field_simp
      ring
    · subst h
      have hne : s - reflect s ≠ 0 := sub_ne_zero.mpr hsr
      have hc : ContinuousAt (fun w => 1 / (s - w)) (reflect s) := by
        have h1 : ContinuousAt (fun w : ℂ => s - w) (reflect s) := by fun_prop
        exact ContinuousAt.div (f := fun _ : ℂ => (1 : ℂ)) (g := fun w : ℂ => s - w)
          continuousAt_const h1 hne
      have hO : (fun w => 1 / (s - w)) =O[𝓝[≠] (reflect s)] (1 : ℂ → ℂ) :=
        (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
      refine hO.congr' ?_ EventuallyEq.rfl
      have hev : ∀ᶠ w in 𝓝 (reflect s), s - w ≠ 0 :=
        (continuous_const.sub continuous_id).continuousAt.eventually_ne hne
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hev] with w hw hw2
      have hwq : w - reflect s ≠ 0 := sub_ne_zero.mpr hw
      have hqw : reflect s - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
      simp only [Pi.sub_apply, wt, hr2]
      field_simp
      ring
  have key := rectangleIntegral'_mul_logDeriv_weightPoles hre him Z Q hZQ hQint hf hg hborder
    hZchar hZsub r hnear
  rw [key]
  have hZsum : ∑ ρ ∈ Z, (analyticOrderNatAt xi ρ : ℂ) * wt s ρ = ∑ ρ ∈ Z, (zeroMult ρ : ℂ) * wt s ρ :=
    Finset.sum_congr rfl (fun ρ hρ => by rw [analyticOrderNatAt_xi ((hZmem ρ).mp hρ).1])
  have hQsum : ∑ q ∈ Q, r q * logDeriv xi q = -logDeriv xi s + logDeriv xi (reflect s) := by
    rw [hQdef, Finset.sum_insert (by simpa using hsr), Finset.sum_singleton, hr1, hr2]
    ring
  rw [hZsum, hQsum]
  ring

/-! ## §E. Limits along the good heights -/

/-- the border integral tends to 0 along the good heights. -/
theorem tendsto_rectangleIntegral (s : ℂ) {Cg : ℝ} (hCg : 0 < Cg) {R : ℕ → ℝ}
    (hR : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8)
    (hgood : ∀ j : ℕ, ∀ p : ℂ, (p.im = R j ∨ p.im = -R j) → 1 / 2 ≤ p.re → p.re ≤ 2 →
      riemannZeta p ≠ 0 ∧ ‖logDeriv riemannZeta p‖ ≤ Cg * (Real.log ((j : ℝ) + 10)) ^ 2) :
    Tendsto (fun j : ℕ => RectangleIntegral' (fun p => wt s p * logDeriv xi p) (zc (R j)) (wc (R j)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := norm_logDeriv_xi_le_border
  set K : ℝ := 32 * ‖s - reflect s‖ * C * (Cg + 2) with hK
  -- the comparison sequence K log²(j+10)/(j+7) → 0
  have hlim : Tendsto (fun j : ℕ => K * (Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7)))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-3) 2 one_ne_zero
    have h2 : Tendsto (fun j : ℕ => (j : ℝ) + 10) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h3 := (h1.comp h2).const_mul K
    rw [mul_zero] at h3
    refine h3.congr (fun j => ?_)
    simp only [Function.comp_apply]
    ring_nf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun j => norm_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 * ‖s‖))] with j hj
  have hRj := hR j
  have hj' : 2 * ‖s‖ ≤ j := le_trans (Nat.le_ceil _) (by exact_mod_cast hj)
  have hR4 : 2 * ‖s‖ + 4 ≤ R j := by linarith
  have hR2 : 2 ≤ R j := by linarith [norm_nonneg s]
  have hR0 : 0 < R j := by linarith
  set L : ℝ := Cg * Real.log ((j : ℝ) + 10) ^ 2 + 1 with hL
  have hlog10 : 1 ≤ Real.log ((j : ℝ) + 10) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hlogsq : Real.log ((j : ℝ) + 10) ≤ Real.log ((j : ℝ) + 10) ^ 2 := by nlinarith
  have hL1 : 1 ≤ L := by
    have : 0 ≤ Cg * Real.log ((j : ℝ) + 10) ^ 2 := by positivity
    rw [hL]; linarith
  have hgoodL : ∀ p : ℂ, (p.im = R j ∨ p.im = -R j) → 1 / 2 ≤ p.re → p.re ≤ 2 →
      riemannZeta p ≠ 0 ∧ ‖logDeriv riemannZeta p‖ ≤ L :=
    fun p hp h1 h2 => ⟨(hgood j p hp h1 h2).1, by rw [hL]; linarith [(hgood j p hp h1 h2).2]⟩
  have hM : ∀ p ∈ RectangleBorder (zc (R j)) (wc (R j)),
      ‖wt s p * logDeriv xi p‖ ≤ (4 * ‖s - reflect s‖ / R j ^ 2) * (C * (L + Real.log (2 + R j))) := by
    intro p hp
    rw [norm_mul]
    exact mul_le_mul (norm_wt_le_border hR4 p hp) (hb L (R j) hL1 hR2 hgoodL p hp)
      (norm_nonneg _) (by positivity)
  have hI := norm_rectangleIntegral_le (f := fun p => wt s p * logDeriv xi p)
    (by simp; linarith) (by simp; linarith) hM
  simp only [zc_re, wc_re, zc_im, wc_im] at hI
  -- numerator: L + log(2 + R) ≤ (Cg + 2) log²(j+10)
  have hA : L + Real.log (2 + R j) ≤ (Cg + 2) * Real.log ((j : ℝ) + 10) ^ 2 := by
    have h1 : Real.log (2 + R j) ≤ Real.log ((j : ℝ) + 10) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [hL]; nlinarith
  have hB : (4 * ‖s - reflect s‖ / R j ^ 2) * (C * (L + Real.log (2 + R j)))
      * (2 * (R j - (1 - R j)) + 2 * (R j - -R j))
      ≤ K * (Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7)) := by
    calc (4 * ‖s - reflect s‖ / R j ^ 2) * (C * (L + Real.log (2 + R j)))
          * (2 * (R j - (1 - R j)) + 2 * (R j - -R j))
        ≤ (4 * ‖s - reflect s‖ / R j ^ 2) * (C * ((Cg + 2) * Real.log ((j : ℝ) + 10) ^ 2))
          * (8 * R j) := by
          apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hC.le) (by positivity)
      _ = K * Real.log ((j : ℝ) + 10) ^ 2 / R j := by
          rw [hK]; field_simp; ring
      _ ≤ K * Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hRj.1
      _ = K * (Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7)) := by ring
  -- ‖(1/2πi) • ∮‖ ≤ ‖∮‖
  have h2π : ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  calc ‖RectangleIntegral' (fun p => wt s p * logDeriv xi p) (zc (R j)) (wc (R j))‖
      = ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ)‖
        * ‖RectangleIntegral (fun p => wt s p * logDeriv xi p) (zc (R j)) (wc (R j))‖ := by
        rw [RectangleIntegral', norm_smul]
    _ ≤ 1 * ‖RectangleIntegral (fun p => wt s p * logDeriv xi p) (zc (R j)) (wc (R j))‖ :=
        mul_le_mul_of_nonneg_right h2π (norm_nonneg _)
    _ ≤ K * (Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7)) := by rw [one_mul]; exact hI.trans hB


end ZeroFree
end XiPrime
end Zeta23

/-- Module export witness: `Zeta23.XiPrime.ZeroFree.tendsto_rectangleIntegral` is well-typed in the ported environment. -/
example := @Zeta23.XiPrime.ZeroFree.tendsto_rectangleIntegral
