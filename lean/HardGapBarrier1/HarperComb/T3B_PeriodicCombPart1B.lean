/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PeriodicCombPart1A
import HardGapBarrier1.HarperComb.T3B_PrimeMoments

/-!
# Track 3B — Single-Window Comb Moment & Resonant-Ratio Condition (`T3B_PeriodicCombPart1B`)

Defines `HasCombResonantBound` and proves the single Gaussian-window comb-weighted Dirichlet
polynomial moment bound `gaussWin_comb_moment_le`:
- `HasCombResonantBound X a D`: symmetric coprime resonant-ratio condition
  `∑_{d ≤ X} ‖a(d u)‖ ‖a(d v)‖ / (d √(u v)) ≤ (u / v)^{1/4} D`.
- `comb_sum_exp_decay`: `∑_{|r| < K} exp(-|r| ξ / 4) ≤ 1 + 8 / ξ`.
- `gaussWin_comb_moment_le`: for `T₀ ≥ combMinT0`, `K, X ≤ T₀^{3/20}`, and
  `HasCombResonantBound X a D`,
  `∫_ℝ gaussWin √T₀ t₀ t * Φ_K(ξ, t) * ‖D_X(1/2 + i t)‖² dt ≤ √T₀ * (3 + 16 / ξ) * D`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1 HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Resonant-Ratio Condition `HasCombResonantBound` -/

/-- Symmetric coprime resonant-ratio bound for Dirichlet polynomial coefficients `a` of length `X`:
controls both the diagonal (`≤ D`) and every shifted coprime correlation `(u, v)` with decay
`(u / v)^{1/4} D` (and by `(u, v) ↔ (v, u)` symmetry, also `(v / u)^{1/4} D`). -/
def HasCombResonantBound (X : ℕ) (a : ℕ → ℂ) (D : ℝ) : Prop :=
  0 ≤ D ∧
    dirichletPolyDiag X a ≤ D ∧
    ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → Nat.Coprime u v →
      ∑ d ∈ Finset.Icc 1 X,
        ‖a (d * u)‖ * ‖a (d * v)‖ / ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ)) ≤
          ((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ) * D

lemma HasCombResonantBound.mono {X : ℕ} {a : ℕ → ℂ} {D₁ D₂ : ℝ}
    (h : HasCombResonantBound X a D₁) (hD : D₁ ≤ D₂) :
    HasCombResonantBound X a D₂ :=
  ⟨h.1.trans hD, h.2.1.trans hD, fun u v hu hv hcop =>
    (h.2.2 u v hu hv hcop).trans (mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg (by positivity) _))⟩

/-! ## 2. Geometric Decay Sum over Comb Frequencies -/

/-- Geometric decay sum `∑_{|r| < K} exp(-|r| ξ / 4) ≤ 1 + 8 / ξ` for `ξ > 0`. -/
lemma comb_sum_exp_decay {ξ : ℝ} (hξ : 0 < ξ) (K : ℕ) :
    ∑ r ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
      Real.exp (-((r.natAbs : ℝ) * ξ / 4)) ≤ 1 + 8 / ξ := by
  by_cases hK : K = 0
  · subst hK; simp; positivity
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
  set q := Real.exp (-(ξ / 4))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : ∀ k : ℕ, Real.exp (-((k : ℝ) * ξ / 4)) = q ^ k := fun k => by
    simp only [q, ← Real.exp_nat_mul]; congr 1; ring
  have hsplit :
      ∑ r ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), Real.exp (-((r.natAbs : ℝ) * ξ / 4)) =
        1 + 2 * ∑ k ∈ Finset.Ico 1 K, q ^ k := by
    have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ) :=
      Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0val : Real.exp (-(((0 : ℤ).natAbs : ℝ) * ξ / 4)) = 1 := by simp
    rw [h0val]; congr 1
    have hpos_neg :
        (Finset.Ioo (-(K : ℤ)) (K : ℤ)).erase 0 =
          ((Finset.Ico 1 K).image (fun k : ℕ => (k : ℤ))) ∪
          ((Finset.Ico 1 K).image (fun k : ℕ => -(k : ℤ))) := by
      ext r
      simp only [Finset.mem_erase, Finset.mem_Ioo, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨hne, hlo, hhi⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right; exact ⟨r.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · left; exact ⟨r.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨k, ⟨hk1, hkK⟩, rfl⟩ | ⟨k, ⟨hk1, hkK⟩, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.Ico 1 K).image (fun k : ℕ => (k : ℤ)))
        ((Finset.Ico 1 K).image (fun k : ℕ => -(k : ℤ))) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hr1
      obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hr2
      have := (Finset.mem_Ico.mp hk₁).1; have := (Finset.mem_Ico.mp hk₂).1; omega
    rw [hpos_neg, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega)]
    have h1 : ∑ k ∈ Finset.Ico 1 K, Real.exp (-((((k : ℤ)).natAbs : ℝ) * ξ / 4)) =
        ∑ k ∈ Finset.Ico 1 K, q ^ k :=
      Finset.sum_congr rfl fun k _ => by simp only [Int.natAbs_natCast, hpow]
    have h2 : ∑ k ∈ Finset.Ico 1 K, Real.exp (-(((-(k : ℤ)).natAbs : ℝ) * ξ / 4)) =
        ∑ k ∈ Finset.Ico 1 K, q ^ k :=
      Finset.sum_congr rfl fun k _ => by simp only [Int.natAbs_neg, Int.natAbs_natCast, hpow]
    rw [h1, h2]; ring
  rw [hsplit]
  have hgeom : ∑ k ∈ Finset.Ico 1 K, q ^ k ≤ 4 / ξ := by
    have hsub : ∑ k ∈ Finset.Ico 1 K, q ^ k ≤ ∑ k ∈ Finset.range K, q ^ (k + 1) := by
      have hbi : ∑ k ∈ Finset.Ico 1 K, q ^ k = ∑ k ∈ Finset.range (K - 1), q ^ (k + 1) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega)
        · intro a ha b hb h; have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega
        · intro k hk; exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
        · intro k hk; congr 1; have := (Finset.mem_Ico.mp hk).1; omega
      rw [hbi]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le K 1))
        fun _ _ _ => pow_nonneg hq0.le _
    have hsum_eq : ∑ k ∈ Finset.range K, q ^ (k + 1) = q * ((1 - q ^ K) / (1 - q)) := by
      have h1 : ∑ k ∈ Finset.range K, q ^ (k + 1) = q * ∑ k ∈ Finset.range K, q ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
      rw [h1, geom_sum_eq hq1.ne]
      have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
      have hne' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
      field_simp [hne, hne']; ring
    have hle1 : q * ((1 - q ^ K) / (1 - q)) ≤ q / (1 - q) := by
      have h1mq : 0 < 1 - q := sub_pos.mpr hq1
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hq0.le (by linarith [pow_nonneg hq0.le K])) h1mq.le
    have hinv : q / (1 - q) ≤ 4 / ξ := by
      have h1mq : 0 < 1 - q := sub_pos.mpr hq1
      have hqinv : q / (1 - q) = 1 / (Real.exp (ξ / 4) - 1) := by
        simp only [q, Real.exp_neg]
        have hepos : 0 < Real.exp (ξ / 4) := Real.exp_pos _
        have hegt : 0 < Real.exp (ξ / 4) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
        field_simp [hepos.ne', hegt.ne', h1mq.ne']
      rw [hqinv]
      have hexp : ξ / 4 ≤ Real.exp (ξ / 4) - 1 := by linarith [Real.add_one_le_exp (ξ / 4)]
      calc 1 / (Real.exp (ξ / 4) - 1) ≤ 1 / (ξ / 4) := one_div_le_one_div_of_le (by linarith) hexp
        _ = 4 / ξ := by ring
    exact hsub.trans (hsum_eq.le.trans (hle1.trans hinv))
  calc 1 + 2 * ∑ k ∈ Finset.Ico 1 K, q ^ k ≤ 1 + 2 * (4 / ξ) := by linarith
    _ = 1 + 8 / ξ := by ring

/-! ## 3. Single Gaussian Window Comb Moment Bound -/

/-- Expanding `‖dirichletPolyAt X a (1/2 + i t)‖²` as a finite exponential sum. -/
private lemma norm_sq_dirichletPolyAt_eq_sum (X : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ((‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X,
        (a n * starRingEnd ℂ (a m) / ((Real.sqrt ((n * m : ℕ) : ℝ) : ℝ) : ℂ)) *
          Complex.exp ((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) * Complex.I) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  unfold dirichletPolyAt
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 0 < n)
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : 0 < m)
  have hpow : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) →
      ((k : ℂ) ^ (-((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) =
        ((1 / Real.sqrt (k : ℝ) : ℝ) : ℂ) * Complex.exp ((-(Real.log (k : ℝ) * t) : ℝ) * Complex.I) := by
    intro k hkp
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hkp.ne'), ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hkp.le]
    have hsqrt : ((1 / Real.sqrt (k : ℝ) : ℝ) : ℂ) = Complex.exp ((-(Real.log (k : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]; congr 1
      rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hkp, ← one_div]
      congr 1; congr 1; ring
    rw [hsqrt, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hpow n hnp, hpow m hmp, map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hsqrt_mul : Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ) = Real.sqrt ((n * m : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul hnp.le]; push_cast; rfl
  have hexp_mul :
      Complex.exp ((-(Real.log (n : ℝ) * t) : ℝ) * Complex.I) *
        Complex.exp (((Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, Real.log_div hmp.ne' hnp.ne']; congr 1; push_cast; ring
  have hsqn : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hnp).ne'
  have hsqm : (Real.sqrt (m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hmp).ne'
  rw [← hsqrt_mul, Complex.ofReal_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hclean : Complex.exp (-((-(Real.log (m : ℝ) * t) : ℝ) * Complex.I)) =
      Complex.exp (((Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [mul_neg, hclean]
  calc a n * (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * Complex.exp ((-(Real.log (n : ℝ) * t) : ℝ) * Complex.I)) *
        (starRingEnd ℂ (a m) * (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
          Complex.exp (((Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I)))
      = (a n * starRingEnd ℂ (a m) * (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ))) *
          (Complex.exp ((-(Real.log (n : ℝ) * t) : ℝ) * Complex.I) *
            Complex.exp (((Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by ring
    _ = (a n * starRingEnd ℂ (a m) / ((Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (m : ℝ) : ℂ))) *
          Complex.exp ((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) * Complex.I) := by
        rw [hexp_mul]; congr 1; push_cast; field_simp [hsqn, hsqm]

/-- Cauchy-Schwarz bound on the unweighted `ℓ¹` Dirichlet norm:
`(∑_{n=1}^X ‖a n‖ / √n)² ≤ X * dirichletPolyDiag X a`. -/
private lemma sq_sum_norm_div_sqrt_le (X : ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 X, ‖a n‖ / Real.sqrt (n : ℝ)) ^ 2 ≤ (X : ℝ) * dirichletPolyDiag X a := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 X)
    (fun _ => (1 : ℝ)) (fun n => ‖a n‖ / Real.sqrt (n : ℝ))
  have hcard : ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) ^ 2 = (X : ℝ) := by simp [Nat.card_Icc]
  have hsq : ∑ n ∈ Finset.Icc 1 X, (‖a n‖ / Real.sqrt (n : ℝ)) ^ 2 = dirichletPolyDiag X a := by
    unfold dirichletPolyDiag
    refine Finset.sum_congr rfl fun n _ => by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simpa [hcard, hsq] using hcs

/-- Single Gaussian window bound for the comb-weighted Dirichlet polynomial integral. -/
theorem gaussWin_comb_moment_le {T₀ ξ D : ℝ} {K X : ℕ} {a : ℕ → ℂ} (t₀ : ℝ)
    (hT : combMinT0 ≤ T₀) (hξ : 0 < ξ) (hK1 : 1 ≤ K) (hK : (K : ℝ) ≤ T₀ ^ (3 / 20 : ℝ))
    (hX : (X : ℝ) ≤ T₀ ^ (3 / 20 : ℝ)) (hres : HasCombResonantBound X a D) :
    ∫ t : ℝ, gaussWin (Real.sqrt T₀) t₀ t * fejerComb K ξ t *
        ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.sqrt T₀ * (3 + 16 / ξ) * D := by
  set H := Real.sqrt T₀
  have hTpos : 0 < T₀ := lt_of_lt_of_le (by unfold combMinT0; positivity) hT
  have hHpos : 0 < H := Real.sqrt_pos.mpr hTpos
  have hHsq : H ^ 2 = T₀ := Real.sq_sqrt hTpos.le
  set Rset := Finset.Ioo (-(K : ℤ)) (K : ℤ)
  set Sset := Finset.Icc 1 X
  let w : ℤ → ℝ := fun r => 1 - (r.natAbs : ℝ) / (K : ℝ)
  let c : ℤ → ℕ → ℕ → ℂ := fun r n m =>
    ((w r : ℝ) : ℂ) * (a n * starRingEnd ℂ (a m) / ((Real.sqrt ((n * m : ℕ) : ℝ) : ℝ) : ℂ))
  let ω : ℤ → ℕ → ℕ → ℝ := fun r n m => (r : ℝ) * ξ + Real.log ((m : ℝ) / (n : ℝ))
  have hpt : ∀ t : ℝ,
      (((gaussWin H t₀ t * fejerComb K ξ t *
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset,
          c r n m * (((gaussWin H t₀ t : ℝ) : ℂ) * Complex.exp ((ω r n m * t : ℝ) * Complex.I)) := by
    intro t
    rw [Complex.ofReal_mul, Complex.ofReal_mul, fejerComb_eq_sum hK1 ξ t,
      norm_sq_dirichletPolyAt_eq_sum X a t, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [c, ω]
    have hexp : Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I) *
        Complex.exp ((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) * Complex.I) =
        Complex.exp ((((r : ℝ) * ξ + Real.log ((m : ℝ) / (n : ℝ))) * t : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((gaussWin H t₀ t : ℝ) : ℂ) *
          ((((w r : ℝ) : ℂ) * Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I)) *
            ((a n * starRingEnd ℂ (a m) / ((Real.sqrt ((n * m : ℕ) : ℝ) : ℝ) : ℂ)) *
              Complex.exp ((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) * Complex.I)))
        = (((w r : ℝ) : ℂ) * (a n * starRingEnd ℂ (a m) / ((Real.sqrt ((n * m : ℕ) : ℝ) : ℝ) : ℂ))) *
            (((gaussWin H t₀ t : ℝ) : ℂ) *
              (Complex.exp (((r : ℝ) * ξ * t : ℝ) * Complex.I) *
                Complex.exp ((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) * Complex.I))) := by ring
      _ = _ := by rw [hexp]
  have hint_eq :
      ((∫ t : ℝ, gaussWin H t₀ t * fejerComb K ξ t *
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset,
          c r n m * ((H : ℂ) * Complex.exp ((ω r n m * t₀ : ℝ) * Complex.I) *
            ((Real.exp (-(H ^ 2 * (ω r n m) ^ 2 / (4 * Real.pi))) : ℝ) : ℂ)) := by
    have hcoe : ((∫ t : ℝ, gaussWin H t₀ t * fejerComb K ξ t *
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        ∫ t : ℝ, (((gaussWin H t₀ t * fejerComb K ξ t *
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hcoe]
    simp_rw [hpt]
    rw [integral_finsetSum Rset (fun r _ =>
      integrable_finsetSum Sset (fun n _ =>
        integrable_finsetSum Sset (fun m _ =>
          (integrable_gaussWin_mul_cexp hHpos t₀ (ω r n m)).const_mul _)))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum Sset (fun n _ =>
      integrable_finsetSum Sset (fun m _ =>
        (integrable_gaussWin_mul_cexp hHpos t₀ (ω r n m)).const_mul _))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum Sset (fun m _ =>
      (integrable_gaussWin_mul_cexp hHpos t₀ (ω r n m)).const_mul _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MeasureTheory.integral_const_mul, gaussWin_fourier hHpos t₀ (ω r n m)]
  have hreal_nn : 0 ≤ ∫ t : ℝ, gaussWin H t₀ t * fejerComb K ξ t *
      ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
    MeasureTheory.integral_nonneg fun t =>
      mul_nonneg (mul_nonneg (gaussWin_nonneg H t₀ t) (fejerComb_nonneg K ξ t)) (sq_nonneg _)
  have hnorm_le :
      ∫ t : ℝ, gaussWin H t₀ t * fejerComb K ξ t *
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        H * ∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset,
          (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
            Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))) := by
    have h0 :
        ∫ t : ℝ, gaussWin H t₀ t * fejerComb K ξ t *
            ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
          ‖((∫ t : ℝ, gaussWin H t₀ t * fejerComb K ξ t *
              ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hreal_nn]
    rw [h0, hint_eq]
    calc ‖∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset, _‖
        ≤ ∑ r ∈ Rset, ‖∑ n ∈ Sset, ∑ m ∈ Sset, _‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Rset, ∑ n ∈ Sset, ‖∑ m ∈ Sset, _‖ :=
          Finset.sum_le_sum fun r _ => norm_sum_le _ _
      _ ≤ ∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset,
            ‖c r n m * ((H : ℂ) * Complex.exp ((ω r n m * t₀ : ℝ) * Complex.I) *
              ((Real.exp (-(H ^ 2 * (ω r n m) ^ 2 / (4 * Real.pi))) : ℝ) : ℂ))‖ :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun n _ => norm_sum_le _ _
      _ ≤ ∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset,
            H * ((‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
              Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi)))) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
          have hwr0 : 0 ≤ w r := by
            have hrlt : r.natAbs ≤ K := by have := Finset.mem_Ioo.mp hr; omega
            have h1 : (r.natAbs : ℝ) / (K : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast hrlt) (Nat.cast_nonneg K)
            simp only [w]; linarith
          have hwr1 : w r ≤ 1 := by
            simp only [w]
            linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) r.natAbs) (Nat.cast_nonneg (α := ℝ) K)]
          simp only [c, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hwr0,
            Real.norm_of_nonneg hHpos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I,
            RCLike.norm_conj, mul_one, hHsq]
          calc w r * (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
                (H * Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))))
              ≤ 1 * (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
                (H * Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi)))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hwr1 (by positivity)) (by positivity)
            _ = H * ((‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
                Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi)))) := by ring
      _ = H * ∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset, _ := by simp_rw [← Finset.mul_sum]
  let isRes : ℤ → ℕ → ℕ → Prop := fun r n m => |ω r n m| < T₀ ^ (-(2 / 5 : ℝ))
  have hsplit_sum :
      ∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset,
          (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
            Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))) =
        (∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset,
          if isRes r n m then (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
            Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))) else 0) +
        (∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset,
          if ¬isRes r n m then (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
            Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun m _ => by by_cases h : isRes r n m <;> simp [h]
  -- Bound 1: Resonant sum ≤ 2 * (1 + 8 / ξ) * D
  have hres_sum :
      (∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset,
        if isRes r n m then (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
          Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))) else 0) ≤
        2 * (1 + 8 / ξ) * D := by
    have hper_r : ∀ r ∈ Rset,
        (∑ n ∈ Sset, ∑ m ∈ Sset,
          if isRes r n m then (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
            Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))) else 0) ≤
          2 * Real.exp (-((r.natAbs : ℝ) * ξ / 4)) * D := by
      intro r _
      by_cases hex : ∃ n₀ ∈ Sset, ∃ m₀ ∈ Sset, isRes r n₀ m₀
      · obtain ⟨n₀, hn₀, m₀, hm₀, hres₀⟩ := hex
        set g := Nat.gcd m₀ n₀
        have hn₀1 : 1 ≤ n₀ := (Finset.mem_Icc.mp hn₀).1
        have hm₀1 : 1 ≤ m₀ := (Finset.mem_Icc.mp hm₀).1
        have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (by intro h; have := Nat.gcd_eq_zero_iff.mp h; omega)
        set u := m₀ / g
        set v := n₀ / g
        have hu_mul : g * u = m₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left m₀ n₀)
        have hv_mul : g * v = n₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₀ n₀)
        have hu1 : 1 ≤ u := by nlinarith
        have hv1 : 1 ≤ v := by nlinarith
        have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg1
        have huniq : ∀ n ∈ Sset, ∀ m ∈ Sset, isRes r n m →
            ∃ d ∈ Sset, m = d * u ∧ n = d * v := by
          intro n hn m hm hres_nm
          have hcross : m * n₀ = m₀ * n :=
            comb_resonant_unique_ratio hT hX hm hn hm₀ hn₀ hres_nm hres₀
          have hcross_uv : m * v = u * n := by
            have h1 : g * (m * v) = g * (u * n) := by
              calc g * (m * v) = m * (g * v) := by ring
                _ = m * n₀ := by rw [hv_mul]
                _ = m₀ * n := hcross
                _ = (g * u) * n := by rw [hu_mul]
                _ = g * (u * n) := by ring
            exact Nat.eq_of_mul_eq_mul_left hg1 h1
          obtain ⟨d, hd⟩ := hcop.dvd_of_dvd_mul_right ⟨n, hcross_uv⟩
          have hmv : n = d * v :=
            Nat.eq_of_mul_eq_mul_left hu1 (by rw [← hcross_uv, hd]; ring)
          have hd1 : 1 ≤ d := by
            have hm1 := (Finset.mem_Icc.mp hm).1
            by_contra h0; have : d = 0 := by omega
            subst this; simp at hd; omega
          have hdX : d ≤ X := by
            have hmX := (Finset.mem_Icc.mp hm).2
            have : d ≤ u * d := Nat.le_mul_of_pos_left d hu1
            omega
          exact ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdX⟩, by rw [hd, mul_comm], hmv⟩
        have hsum_le :
            (∑ n ∈ Sset, ∑ m ∈ Sset,
              if isRes r n m then (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
                Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))) else 0) ≤
              ∑ d ∈ Sset, ‖a (d * u)‖ * ‖a (d * v)‖ / ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ)) := by
          rw [← Finset.sum_product']
          set P := (Sset ×ˢ Sset).filter (fun p => isRes r p.1 p.2)
          rw [← Finset.sum_filter]
          have hstep1 : ∑ p ∈ P, (‖a p.1‖ * ‖a p.2‖ / Real.sqrt ((p.1 * p.2 : ℕ) : ℝ)) *
              Real.exp (-(T₀ * (ω r p.1 p.2) ^ 2 / (4 * Real.pi))) ≤
              ∑ p ∈ P, ‖a p.1‖ * ‖a p.2‖ / Real.sqrt ((p.1 * p.2 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
          refine hstep1.trans ?_
          have himg : P ⊆ Sset.image (fun d => (d * v, d * u)) := by
            intro p hp
            have h1 := Finset.mem_filter.mp hp
            have h2 := Finset.mem_product.mp h1.1
            obtain ⟨d, hd, hm, hn⟩ := huniq p.1 h2.1 p.2 h2.2 h1.2
            exact Finset.mem_image.mpr ⟨d, hd, Prod.ext hn.symm hm.symm⟩
          calc ∑ p ∈ P, ‖a p.1‖ * ‖a p.2‖ / Real.sqrt ((p.1 * p.2 : ℕ) : ℝ)
              ≤ ∑ p ∈ Sset.image (fun d => (d * v, d * u)),
                  ‖a p.1‖ * ‖a p.2‖ / Real.sqrt ((p.1 * p.2 : ℕ) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
            _ = ∑ d ∈ Sset, ‖a (d * v)‖ * ‖a (d * u)‖ / Real.sqrt (((d * v) * (d * u) : ℕ) : ℝ) :=
                Finset.sum_image fun d₁ _ d₂ _ h => Nat.eq_of_mul_eq_mul_right hv1 (Prod.mk.inj h).1
            _ = ∑ d ∈ Sset, ‖a (d * u)‖ * ‖a (d * v)‖ / ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ)) := by
                refine Finset.sum_congr rfl fun d _ => ?_
                have hsq : Real.sqrt (((d * v) * (d * u) : ℕ) : ℝ) =
                    (d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ) := by
                  have hmul : (((d * v) * (d * u) : ℕ) : ℝ) = (d : ℝ) ^ 2 * ((u * v : ℕ) : ℝ) := by
                    push_cast; ring
                  rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg d)]
                rw [hsq, mul_comm ‖a (d * v)‖ ‖a (d * u)‖]
        have hT1 : 1 ≤ T₀ := by
          have hc1 : (1 : ℝ) ≤ combMinT0 := by unfold combMinT0; norm_num
          linarith
        have hgap1 : T₀ ^ (-(2 / 5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
        have hratio : Real.log ((m₀ : ℝ) / (n₀ : ℝ)) = Real.log ((u : ℝ) / (v : ℝ)) := by
          congr 1
          have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
          have hm0' : (m₀ : ℝ) = (g : ℝ) * (u : ℝ) := by exact_mod_cast hu_mul.symm
          have hn0' : (n₀ : ℝ) = (g : ℝ) * (v : ℝ) := by exact_mod_cast hv_mul.symm
          rw [hm0', hn0']; field_simp [hgne]
        have hres_uv : |(r : ℝ) * ξ + Real.log ((u : ℝ) / (v : ℝ))| < 1 := by
          rw [← hratio]; exact lt_of_lt_of_le hres₀ hgap1
        have he14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
          by_contra hlt; push Not at hlt
          have h4 : (2 : ℝ) ^ 4 < (Real.exp (1 / 4 : ℝ)) ^ 4 :=
            pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul] at h4; norm_num at h4
          linarith [Real.exp_one_lt_d9]
        by_cases hr0 : 0 ≤ r
        · have hrabs : (r.natAbs : ℝ) = (r : ℝ) := by
            rw [← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg hr0]
          have huv_le : (u : ℝ) / (v : ℝ) ≤ Real.exp (1 - (r.natAbs : ℝ) * ξ) := by
            rw [← Real.log_le_iff_le_exp (by positivity), hrabs]; linarith [(abs_lt.mp hres_uv).2]
          have hrpow : ((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * Real.exp (-((r.natAbs : ℝ) * ξ / 4)) := by
            calc ((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ)
                ≤ (Real.exp (1 - (r.natAbs : ℝ) * ξ)) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) huv_le (by norm_num)
              _ = Real.exp (1 / 4 : ℝ) * Real.exp (-((r.natAbs : ℝ) * ξ / 4)) := by
                  rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
              _ ≤ 2 * Real.exp (-((r.natAbs : ℝ) * ξ / 4)) :=
                  mul_le_mul_of_nonneg_right he14 (Real.exp_pos _).le
          exact hsum_le.trans ((hres.2.2 u v hu1 hv1 hcop).trans
            (mul_le_mul_of_nonneg_right hrpow hres.1))
        · push Not at hr0
          have hrabs : (r.natAbs : ℝ) = -(r : ℝ) := by
            rw [← Int.cast_natCast (R := ℝ), Int.ofNat_natAbs_of_nonpos hr0.le, Int.cast_neg]
          have hvu_le : (v : ℝ) / (u : ℝ) ≤ Real.exp (1 - (r.natAbs : ℝ) * ξ) := by
            rw [← Real.log_le_iff_le_exp (by positivity)]
            have hinv : Real.log ((v : ℝ) / (u : ℝ)) = -Real.log ((u : ℝ) / (v : ℝ)) := by
              rw [← Real.log_inv, inv_div]
            rw [hinv, hrabs]; linarith [(abs_lt.mp hres_uv).1]
          have hrpow : ((v : ℝ) / (u : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * Real.exp (-((r.natAbs : ℝ) * ξ / 4)) := by
            calc ((v : ℝ) / (u : ℝ)) ^ (1 / 4 : ℝ)
                ≤ (Real.exp (1 - (r.natAbs : ℝ) * ξ)) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) hvu_le (by norm_num)
              _ = Real.exp (1 / 4 : ℝ) * Real.exp (-((r.natAbs : ℝ) * ξ / 4)) := by
                  rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
              _ ≤ 2 * Real.exp (-((r.natAbs : ℝ) * ξ / 4)) :=
                  mul_le_mul_of_nonneg_right he14 (Real.exp_pos _).le
          have hsym :
              ∑ d ∈ Sset, ‖a (d * u)‖ * ‖a (d * v)‖ / ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ)) =
                ∑ d ∈ Sset, ‖a (d * v)‖ * ‖a (d * u)‖ / ((d : ℝ) * Real.sqrt ((v * u : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun d _ => by rw [mul_comm ‖a (d * u)‖, mul_comm u v]
          rw [hsym] at hsum_le
          exact hsum_le.trans ((hres.2.2 v u hv1 hu1 hcop.symm).trans
            (mul_le_mul_of_nonneg_right hrpow hres.1))
      · push Not at hex
        have hzero :
            (∑ n ∈ Sset, ∑ m ∈ Sset,
              if isRes r n m then (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
                Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))) else 0) = 0 :=
          Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun m hm => by simp [hex n hn m hm]
        rw [hzero]; exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hres.1
    calc ∑ r ∈ Rset, _ ≤ ∑ r ∈ Rset, 2 * Real.exp (-((r.natAbs : ℝ) * ξ / 4)) * D :=
          Finset.sum_le_sum hper_r
      _ = 2 * (∑ r ∈ Rset, Real.exp (-((r.natAbs : ℝ) * ξ / 4))) * D := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 2 * (1 + 8 / ξ) * D :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (comb_sum_exp_decay hξ K) (by norm_num)) hres.1
  -- Bound 2: Non-resonant sum ≤ D
  have hnonres_sum :
      (∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset,
        if ¬isRes r n m then (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
          Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))) else 0) ≤ D := by
    by_cases hX0 : X = 0
    · subst hX0; simp [Sset]; exact hres.1
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hX0)
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hterm : ∀ r ∈ Rset, ∀ n ∈ Sset, ∀ m ∈ Sset,
        (if ¬isRes r n m then (‖a n‖ * ‖a m‖ / Real.sqrt ((n * m : ℕ) : ℝ)) *
          Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))) else 0) ≤
          (1 / (2 * (K : ℝ) * (X : ℝ))) * (‖a n‖ / Real.sqrt (n : ℝ)) * (‖a m‖ / Real.sqrt (m : ℝ)) := by
      intro r _ n _ m _
      by_cases hnr : ¬isRes r n m
      · simp only [hnr]
        have hexp_le : Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi))) ≤ 1 / (2 * (K : ℝ) * (X : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [comb_nonresonant_decay hT hK hX (le_of_not_gt hnr)]
        have hsq : Real.sqrt ((n * m : ℕ) : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ) := by
          rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg n)]
        rw [hsq]
        have hfac : ‖a n‖ * ‖a m‖ / (Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ)) =
            (‖a n‖ / Real.sqrt (n : ℝ)) * (‖a m‖ / Real.sqrt (m : ℝ)) := by ring
        rw [hfac]
        calc (‖a n‖ / Real.sqrt (n : ℝ)) * (‖a m‖ / Real.sqrt (m : ℝ)) *
              Real.exp (-(T₀ * (ω r n m) ^ 2 / (4 * Real.pi)))
            ≤ (‖a n‖ / Real.sqrt (n : ℝ)) * (‖a m‖ / Real.sqrt (m : ℝ)) *
              (1 / (2 * (K : ℝ) * (X : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = _ := by ring
      · simp only [hnr]; positivity
    have hcard_R : (Rset.card : ℝ) ≤ 2 * (K : ℝ) := by
      have hsub : Rset.card = 2 * K - 1 := by simp only [Rset, Int.card_Ioo]; omega
      exact_mod_cast (show Rset.card ≤ 2 * K by omega)
    calc ∑ r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset, _
        ≤ ∑ _r ∈ Rset, ∑ n ∈ Sset, ∑ m ∈ Sset,
            (1 / (2 * (K : ℝ) * (X : ℝ))) * (‖a n‖ / Real.sqrt (n : ℝ)) * (‖a m‖ / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun n hn =>
            Finset.sum_le_sum fun m hm => hterm r hr n hn m hm
      _ = (Rset.card : ℝ) * ((1 / (2 * (K : ℝ) * (X : ℝ))) *
            (∑ n ∈ Sset, ‖a n‖ / Real.sqrt (n : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; congr 1
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (2 * (K : ℝ)) * ((1 / (2 * (K : ℝ) * (X : ℝ))) * ((X : ℝ) * dirichletPolyDiag X a)) := by
          refine mul_le_mul hcard_R
            (mul_le_mul_of_nonneg_left (sq_sum_norm_div_sqrt_le X a) (by positivity))
            (by positivity) (by positivity)
      _ = dirichletPolyDiag X a := by field_simp [hKpos.ne', hXpos.ne']
      _ ≤ D := hres.2.1
  calc ∫ t : ℝ, gaussWin H t₀ t * fejerComb K ξ t *
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ H * ((2 * (1 + 8 / ξ) * D) + D) :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left (by rw [hsplit_sum]; linarith) hHpos.le)
    _ = H * (3 + 16 / ξ) * D := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `HasCombResonantBound 1 (fun _ => 0) 0` and `comb_sum_exp_decay` at `ξ = 1`. -/
example : HasCombResonantBound 1 (fun _ => 0) 0 ∧
    ∑ r ∈ Finset.Ioo (-(1 : ℤ)) (1 : ℤ), Real.exp (-((r.natAbs : ℝ) * 1 / 4)) ≤ 1 + 8 / 1 :=
  ⟨⟨le_rfl, by simp [dirichletPolyDiag], fun _ _ _ _ _ => by simp⟩,
    comb_sum_exp_decay one_pos 1⟩

end HardGapBarrier1.HarperComb
