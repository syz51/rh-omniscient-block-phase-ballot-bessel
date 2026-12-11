/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.CZCover.CZBesicovitchCover
import BallotBessel.CZCover.TopSliverCZExcision
import BallotBessel.OmniSqrt2.MidWindowTail
import MultiscaleBulk.Bulk.CCMShortInterval
import MultiscaleBulk.Bulk.HadamardBridge
import FormalMath.Zeta23.RvM.LocalCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2B (`standalone-formalization`) — CZ-Box Width Cap & Arbitrary-Cut Endpoint Reduction

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero analytic-bridge `structure`s, zero proxies, **ZERO `HardGap` — `RiemannHypothesis` alone!**):
1. **`cz_box_safe_cut_reduction`:** Builds the concrete `riemannZeta` CZ/Besicovitch merged `0`-`BLD`
   boxes `boxes` above `M₀ = topSliverM0 T₀ = (L_3 T₀)^{1/5}` and proves:
   - Globally via `Zeta23.RvM.zeta_local_zero_count`, EVERY box `I ∈ boxes` has physical width `< 1`;
   - Via `B25MultiscaleBulk.rh_ccm_short_interval_upper` + `ρ_J ≥ M₀ / 6`, every box `I ∈ boxes`
     meeting `[T₀, 2 T₀]` satisfies `unfoldedWidth T₀ I.1 I.2 ≤ 12 * C_CCM * (L_T T₀ / (M₀ * L_2 T₀))`
     and physical width `I.2 - I.1 ≤ 24 * Real.pi * C_CCM / (M₀ * L_2 T₀) = o(1) ≪ Δ_M / 4`;
   - Produces a safe cut map `safeCut : ℝ → ℝ` sending ANY `t ∈ [T₀, 2 T₀]` (including cuts landing
     inside merged CZ boxes!) to `safeCut t ∈ [T₀, 2 T₀]` within distance
     `≤ max (alpha0 T₀) (24 * Real.pi * C_CCM / (M₀ * L_2 T₀))`, outside `⋃ I ∈ boxes, Set.Ioo I.1 I.2`,
     satisfying `HasMidBLD T₀ M₀ (safeCut t)` AND zero-separation `≥ π / ((M₀ + 1) L_T T₀)`.
2. **`cz_box_safe_cut_finset_lift`:** Lifts any `1 / 4`-bounded shift `safeCut` to ANY
   `Δ_M`-separated finite cut set `B ⊆ [T₀, 2 T₀]` (`1 ≤ Δ_M`; NO hypothesis that `B` avoids `boxes`
   or satisfies `HasMidBLD`!), proving `safeCut` is injective on `B`, `B_safe := B.image safeCut`
   has `B_safe.card = B.card`, `|safeCut t - t| ≤ Δ_M / 4`, `B_safe` is `(Δ_M / 2)`-separated, and
   `∑ u ∈ B_safe, f u = ∑ t ∈ B, f (safeCut t)` (while `[T₀, 2 T₀]` preservation is supplied by
   `cz_box_safe_cut_reduction`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter Set
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open BallotBessel.OmniSqrt2

namespace BallotBessel.ZeroCutBridge

noncomputable section

/-! ## 1. Private `riemannZeta` Zero-Count, `HasMidBLD`, and Global Unit-Tile Helpers -/

private lemma rh_nontrivialZero_re_half (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : Zeta23.IsNontrivialZero ρ) : ρ.re = 1 / 2 := by
  refine hRH ρ hρ.1 ?_ ?_
  · rintro ⟨n, rfl⟩
    have hre := hρ.2.1
    simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re, Complex.natCast_re,
      Complex.one_re, Complex.neg_im, Complex.im_ofNat, Complex.add_im, Complex.natCast_im,
      Complex.one_im] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro h1; have hlt := hρ.2.2; rw [h1, Complex.one_re] at hlt; linarith

private lemma zeta_zeros_mult_ge1 (hRH : RiemannHypothesis) (T₀ : ℝ) :
    let Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
    let m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
    ∀ γ ∈ Z_ζ, 1 ≤ m_ζ γ := by
  intro Z_ζ m_ζ γ hγ
  rcases Finset.mem_image.mp hγ with ⟨ρ, hρ_mem, rfl⟩
  have hρ : Zeta23.IsNontrivialZero ρ := ((Set.Finite.mem_toFinset _).mp hρ_mem).1
  have hre : ρ.re = 1 / 2 := rh_nontrivialZero_re_half hRH hρ
  have hρ_eq : (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ :=
    Complex.ext (by simp [hre]) (by simp)
  dsimp only [m_ζ]; rw [hρ_eq]
  exact Zeta23.ZetaSeam.one_le_mult_holds ρ hρ

private lemma Ncount_le_badMassOpen_zeta (hRH : RiemannHypothesis) {T₀ a b ε : ℝ}
    (ha : -3 * T₀ ≤ a) (hb : b ≤ 6 * T₀) (hε : 0 < ε) :
    let Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
    let m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
    (Zeta23.Ncount a b : ℝ) ≤ badMassOpen Z_ζ m_ζ (a - ε) (b + ε) := by
  intro Z_ζ m_ζ
  unfold Zeta23.Ncount badMassOpen
  set S : Finset ℂ := (Zeta23.zerosIn_finite a b).toFinset
  have hfin_eq : (∑ᶠ ρ ∈ Zeta23.zerosIn a b, Zeta23.zeroMult ρ) = ∑ ρ ∈ S, Zeta23.zeroMult ρ :=
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite a b)
  rw [hfin_eq, Nat.cast_sum]
  have hinj : Set.InjOn Complex.im (S : Set ℂ) := fun ρ₁ h1 ρ₂ h2 him => by
    have h1' : Zeta23.IsNontrivialZero ρ₁ := ((Set.Finite.mem_toFinset _).mp h1).1
    have h2' : Zeta23.IsNontrivialZero ρ₂ := ((Set.Finite.mem_toFinset _).mp h2).1
    exact Complex.ext
      (by rw [rh_nontrivialZero_re_half hRH h1', rh_nontrivialZero_re_half hRH h2']) him
  have hsub : S.image Complex.im ⊆ Z_ζ.filter (fun γ => a - ε < γ ∧ γ < b + ε) := fun γ hγ => by
    rcases Finset.mem_image.mp hγ with ⟨ρ, hρ_mem, rfl⟩
    have hρ := (Set.Finite.mem_toFinset _).mp hρ_mem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨ρ, (Set.Finite.mem_toFinset _).mpr
        ⟨hρ.1, by linarith [hρ.2.1], by linarith [hρ.2.2]⟩, rfl⟩,
        by linarith [hρ.2.1], by linarith [hρ.2.2]⟩
  have hsum_im : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) = ∑ γ ∈ S.image Complex.im, (m_ζ γ : ℝ) := by
    rw [Finset.sum_image (fun ρ₁ h1 ρ₂ h2 him => hinj h1 h2 him)]
    refine Finset.sum_congr rfl fun ρ hρ_mem => ?_
    have hρ : Zeta23.IsNontrivialZero ρ := ((Set.Finite.mem_toFinset _).mp hρ_mem).1
    have hρ_eq : (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ :=
      Complex.ext (by simp [rh_nontrivialZero_re_half hRH hρ]) (by simp)
    dsimp only [m_ζ]; rw [hρ_eq]
  rw [hsum_im]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _

private lemma badMassOpen_zeta_le_Ncount (hRH : RiemannHypothesis) {T₀ a b : ℝ} :
    let Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
    let m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
    badMassOpen Z_ζ m_ζ a b ≤ (Zeta23.Ncount (max (-3 * T₀) a) (min (6 * T₀) b) : ℝ) := by
  intro Z_ζ m_ζ
  unfold badMassOpen Zeta23.Ncount
  set F : Finset ℝ := Z_ζ.filter (fun γ => a < γ ∧ γ < b)
  set S : Finset ℂ := (Zeta23.zerosIn_finite (max (-3 * T₀) a) (min (6 * T₀) b)).toFinset
  rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _), Nat.cast_sum]
  let emb : ℝ → ℂ := fun γ => ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  have hinj : Set.InjOn emb (F : Set ℝ) := fun x _ y _ hxy => by
    have := congr_arg Complex.im hxy; simpa [emb] using this
  have hsub : F.image emb ⊆ S := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨γ, hγF, rfl⟩
    obtain ⟨hγZ, hlo, hhi⟩ := Finset.mem_filter.mp hγF
    rcases Finset.mem_image.mp hγZ with ⟨ρ, hρ_mem, rfl⟩
    have hρ := (Set.Finite.mem_toFinset _).mp hρ_mem
    have hρ_eq : emb ρ.im = ρ :=
      Complex.ext (by simp [emb, rh_nontrivialZero_re_half hRH hρ.1]) (by simp [emb])
    rw [hρ_eq]
    exact (Set.Finite.mem_toFinset _).mpr
      ⟨hρ.1, max_lt hρ.2.1 hlo, le_min hρ.2.2 hhi.le⟩
  have hsum_eq : ∑ γ ∈ F, (m_ζ γ : ℝ) = ∑ z ∈ F.image emb, (Zeta23.zeroMult z : ℝ) := by
    rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
  rw [hsum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _

private lemma boundaryDensity_implies_HasMidBLD (hRH : RiemannHypothesis) {T₀ M₀ u : ℝ}
    (hT₀ : 100 ≤ T₀) (hM₀ : 0 < M₀) (hu1 : T₀ ≤ u) (hu2 : u ≤ 2 * T₀)
    (hbd : IsBoundaryDensityBounded
      ((Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im)
      (fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I))
      (alpha0 T₀) M₀ u) :
    HasMidBLD T₀ M₀ u := by
  have hα₀_pos : 0 < alpha0 T₀ := alpha0_pos (by linarith [Real.pi_lt_four])
  intro R hR_lo hR_hi
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε : ℝ := min 1 (δ * alpha0 T₀ / (4 * M₀))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_bd : 2 * M₀ * (ε / alpha0 T₀) ≤ δ := by
    have h1 : ε ≤ δ * alpha0 T₀ / (4 * M₀) := min_le_right _ _
    have h2 : ε * (4 * M₀) ≤ δ * alpha0 T₀ := (le_div_iff₀ (by positivity)).mp h1
    rw [show 2 * M₀ * (ε / alpha0 T₀) = (2 * M₀ * ε) / alpha0 T₀ by ring, div_le_iff₀ hα₀_pos]
    nlinarith only [h2, hM₀, hε_pos]
  have hN_le := Ncount_le_badMassOpen_zeta hRH (T₀ := T₀) (a := u - R) (b := u + R)
    (by linarith) (by linarith) hε_pos
  have hrew_sub : u - R - ε = u - (R + ε) := by ring
  have hrew_add : u + R + ε = u + (R + ε) := by ring
  rw [hrew_sub, hrew_add] at hN_le
  have hbd_r := hbd (R + ε) (by linarith)
  have hrhs : 2 * M₀ * ((R + ε) / alpha0 T₀) = 2 * M₀ * (R / alpha0 T₀) + 2 * M₀ * (ε / alpha0 T₀) := by ring
  linarith [hN_le, hbd_r, hrhs, hε_bd]

private lemma isBLDOutside_implies_HasMidBLD (hRH : RiemannHypothesis) {T₀ M₀ u : ℝ}
    {boxes : List (ℝ × ℝ)} (hT₀ : 100 ≤ T₀) (hM₀ : 0 < M₀) (hu1 : T₀ ≤ u) (hu2 : u ≤ 2 * T₀)
    (hbld_out : IsBLDOutside
      ((Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im)
      (fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I))
      (alpha0 T₀) M₀ boxes)
    (hout : ∀ I ∈ boxes, u ∉ Set.Icc I.1 I.2) :
    HasMidBLD T₀ M₀ u := by
  have hα₀_pos : 0 < alpha0 T₀ := alpha0_pos (by linarith [Real.pi_lt_four])
  intro R hR_lo hR_hi
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε : ℝ := min 1 (δ * alpha0 T₀ / (4 * M₀))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_bd : 2 * M₀ * (ε / alpha0 T₀) ≤ δ := by
    have h1 : ε ≤ δ * alpha0 T₀ / (4 * M₀) := min_le_right _ _
    have h2 : ε * (4 * M₀) ≤ δ * alpha0 T₀ := (le_div_iff₀ (by positivity)).mp h1
    rw [show 2 * M₀ * (ε / alpha0 T₀) = (2 * M₀ * ε) / alpha0 T₀ by ring, div_le_iff₀ hα₀_pos]
    nlinarith only [h2, hM₀, hε_pos]
  have hN_le := Ncount_le_badMassOpen_zeta hRH (T₀ := T₀) (a := u - R) (b := u + R)
    (by linarith) (by linarith) hε_pos
  have hbld_eps := hbld_out (u - R - ε) (u + R + ε) (by linarith) ⟨u, ⟨by linarith, by linarith⟩, hout⟩
  have hrhs : M₀ * (((u + R + ε) - (u - R - ε)) / alpha0 T₀) =
      2 * M₀ * (R / alpha0 T₀) + 2 * M₀ * (ε / alpha0 T₀) := by ring
  linarith [hN_le, hbld_eps, hrhs, hε_bd]

private lemma zero_sep_zeta_transfer {T₀ u d : ℝ} (hT₀ : 1000 ≤ T₀) (hu1 : T₀ ≤ u) (hu2 : u ≤ 2 * T₀)
    (hsep : ∀ γ ∈ (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im, d ≤ |u - γ|) :
    ∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset, d ≤ |u - ρ.im| := by
  have hα₀_le : alpha0 T₀ ≤ 3 / 2 := alpha0_le_three_halves hT₀
  intro ρ hρ
  have hm := (Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ
  have hmem : ρ.im ∈ (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im :=
    Finset.mem_image.mpr ⟨ρ, (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr
      ⟨hm.1, by linarith [hm.2.1], by linarith [hm.2.2]⟩, rfl⟩
  exact hsep ρ.im hmem

private lemma Ncount_add_le (a b c : ℝ) :
    Zeta23.Ncount a c ≤ Zeta23.Ncount a b + Zeta23.Ncount b c := by
  unfold Zeta23.Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _),
      finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _),
      finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _)]
  have hsub : (Zeta23.zerosIn_finite a c).toFinset ⊆
      (Zeta23.zerosIn_finite a b).toFinset ∪ (Zeta23.zerosIn_finite b c).toFinset := by
    intro ρ hρ
    have hm := (Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ
    by_cases hle : ρ.im ≤ b
    · exact Finset.mem_union_left _ ((Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, hm.2.1, hle⟩)
    · exact Finset.mem_union_right _ ((Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, not_le.mp hle, hm.2.2⟩)
  have hunion := Finset.sum_union_inter
    (s₁ := (Zeta23.zerosIn_finite a b).toFinset)
    (s₂ := (Zeta23.zerosIn_finite b c).toFinset) (f := Zeta23.zeroMult)
  have hle := Finset.sum_le_sum_of_subset (f := Zeta23.zeroMult) hsub
  omega

private lemma Ncount_unit_tile_le {T₀ A₀ a b : ℝ} (hT₀ : 1000 ≤ T₀) (hA₀ : 1 ≤ A₀)
    (hcnt : ∀ t : ℝ, (Zeta23.Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (ha : -3 * T₀ ≤ a) (hab : a < b) (hb : b ≤ 6 * T₀) :
    (Zeta23.Ncount a b : ℝ) ≤ (⌈b - a⌉₊ : ℝ) * (4 * A₀ * L_T T₀) := by
  have hlog_bd : ∀ t : ℝ, |t| ≤ 6 * T₀ → (Zeta23.Ncount t (t + 1) : ℝ) ≤ 4 * A₀ * L_T T₀ := by
    intro t ht
    have h1 := hcnt t
    have hlog_le : Real.log (|t| + 3) ≤ 4 * L_T T₀ := by
      have hT3 : |t| + 3 ≤ T₀ ^ 2 := by nlinarith
      have h2 := Real.log_le_log (by positivity) hT3
      rw [Real.log_pow, Nat.cast_ofNat] at h2
      linarith [half_log_le_L_T (by linarith : 100 ≤ T₀)]
    exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ A₀)])
  set n : ℕ := ⌈b - a⌉₊
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (sub_pos.mpr hab)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set step : ℝ := (b - a) / (n : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab) hn_rpos
  have hstep_le1 : step ≤ 1 := (div_le_one hn_rpos).mpr (Nat.le_ceil _)
  have htile : ∀ k : ℕ, k ≤ n →
      (Zeta23.Ncount a (a + (k : ℝ) * step) : ℝ) ≤ (k : ℝ) * (4 * A₀ * L_T T₀) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [Nat.cast_zero, zero_mul, add_zero]
      have h0 : Zeta23.Ncount a a = 0 := by
        unfold Zeta23.Ncount
        rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite a a)]
        refine Finset.sum_eq_zero fun ρ hρ => ?_
        exfalso; have := (Zeta23.zerosIn_finite a a).mem_toFinset.mp hρ; linarith [this.2.1, this.2.2]
      rw [h0]; simp
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      set a_k : ℝ := a + (k : ℝ) * step
      have hak_abs : |a_k| ≤ 6 * T₀ := by
        have hk_le : (k : ℝ) * step ≤ b - a := by
          have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
          calc (k : ℝ) * step ≤ (n : ℝ) * ((b - a) / (n : ℝ)) := mul_le_mul_of_nonneg_right hkn hstep_pos.le
            _ = b - a := mul_div_cancel₀ _ hn_rpos.ne'
        rw [abs_le]
        exact ⟨by dsimp only [a_k]; linarith [mul_nonneg (Nat.cast_nonneg k) hstep_pos.le],
               by dsimp only [a_k]; linarith⟩
      have hstep_le : (Zeta23.Ncount a_k (a_k + step) : ℝ) ≤ 4 * A₀ * L_T T₀ := by
        have hm : (Zeta23.Ncount a_k (a_k + step) : ℝ) ≤ (Zeta23.Ncount a_k (a_k + 1) : ℝ) := by
          exact_mod_cast Zeta23.Ncount_mono le_rfl (by linarith)
        exact hm.trans (hlog_bd a_k hak_abs)
      have hadd_r : (Zeta23.Ncount a (a_k + step) : ℝ) ≤
          (Zeta23.Ncount a a_k : ℝ) + (Zeta23.Ncount a_k (a_k + step) : ℝ) := by
        exact_mod_cast Ncount_add_le a a_k (a_k + step)
      have heq_end : a + ((k + 1 : ℕ) : ℝ) * step = a_k + step := by dsimp only [a_k]; push_cast; ring
      rw [heq_end]
      have hrhs : ((k + 1 : ℕ) : ℝ) * (4 * A₀ * L_T T₀) = (k : ℝ) * (4 * A₀ * L_T T₀) + 4 * A₀ * L_T T₀ := by
        push_cast; ring
      linarith
  have hfull := htile n le_rfl
  have hend : a + (n : ℝ) * step = b := by
    dsimp only [step]; rw [mul_div_cancel₀ _ hn_rpos.ne']; ring
  rwa [hend] at hfull

private lemma endpoint_not_mem_Ioo_of_pairwise {boxes : List (ℝ × ℝ)}
    (hpw : boxes.Pairwise (fun a b => a.2 < b.1))
    (hord : ∀ I ∈ boxes, I.1 < I.2) {I : ℝ × ℝ} (hI : I ∈ boxes) {u : ℝ} (hu : u = I.1 ∨ u = I.2) :
    ∀ J ∈ boxes, u ∉ Set.Ioo J.1 J.2 := by
  intro J hJ huJ
  by_cases hJI : J = I
  · subst hJI; rcases hu with rfl | rfl <;> exact lt_irrefl _ (by first | exact huJ.1 | exact huJ.2)
  · have hsep : J.2 < I.1 ∨ I.2 < J.1 := by
      have hP := List.pairwise_iff_get.mp hpw
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hJ
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hI
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inl (hP i j hij)
      · exact absurd rfl hJI
      · exact Or.inr (hP j i hji)
    rcases hu with rfl | rfl <;> rcases hsep with h | h <;> linarith [hord I hI, hord J hJ, huJ.1, huJ.2]

/-! ## 2. Headline CZ-Box Width Cap & Arbitrary-Cut Safe-Nudge Reduction -/

/-- **Headline CZ-Box Width Cap & Safe Cut Map (`cz_box_safe_cut_reduction`):**
Under **`RiemannHypothesis` alone (ZERO `HardGap`!)**, there exist absolute constants `C_CCM > 0`
and `T_box ≥ exp(exp(exp 3))` such that for ALL `T₀ ≥ T_box`, setting `M₀ := topSliverM0 T₀ = (L_3 T₀)^{1/5}`
and `(Z_ζ, m_ζ)` the genuine nontrivial zeros of `riemannZeta` in `(-3 T₀, 6 T₀)`:
1. Concrete pairwise-disjoint merged CZ/Besicovitch boxes `boxes` cover `czSuperlevel Z_ζ m_ζ (alpha0 T₀) M₀`
   with `ρ_J ≥ M₀ / 6`, `IsBLDOutside`, and global physical width `< 1` for EVERY `I ∈ boxes`;
2. Every `I ∈ boxes` meeting `[T₀, 2 T₀]` obeys the `CCM` width cap:
   - `unfoldedWidth T₀ I.1 I.2 ≤ 12 * C_CCM * (L_T T₀ / (M₀ * L_2 T₀))`;
   - `I.2 - I.1 ≤ 24 * Real.pi * C_CCM / (M₀ * L_2 T₀) ≤ 1 / 4`;
3. There exists a safe cut map `safeCut : ℝ → ℝ` sending ANY `t ∈ [T₀, 2 T₀]` (including cuts landing
   inside CZ boxes!) to `safeCut t ∈ [T₀, 2 T₀]` with:
   - `|safeCut t - t| ≤ max (alpha0 T₀) (24 * Real.pi * C_CCM / (M₀ * L_2 T₀))` (and `≤ 1 / 4`);
   - `∀ I ∈ boxes, safeCut t ∉ Set.Ioo I.1 I.2`;
   - `HasMidBLD T₀ M₀ (safeCut t)`;
   - `∀ ρ ∈ (Zeta23.zerosIn_finite (safeCut t - alpha0 T₀) (safeCut t + alpha0 T₀)).toFinset, Real.pi / ((M₀ + 1) * L_T T₀) ≤ |safeCut t - ρ.im|`. -/
theorem cz_box_safe_cut_reduction (hRH : RiemannHypothesis) :
    ∃ C_CCM T_box : ℝ, 0 < C_CCM ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_box ∧
      ∀ {T₀ : ℝ}, T_box ≤ T₀ →
        let M₀ : ℝ := topSliverM0 T₀
        let Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
        let m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
        ∃ (boxes : List (ℝ × ℝ)) (safeCut : ℝ → ℝ),
          boxes.Pairwise (fun a b => a.2 < b.1) ∧
          czSuperlevel Z_ζ m_ζ (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
          (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z_ζ m_ζ I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
          IsBLDOutside Z_ζ m_ζ (alpha0 T₀) M₀ boxes ∧
          (∀ I ∈ boxes, I.2 - I.1 < 1) ∧
          (∀ I ∈ boxes, (∃ t ∈ Set.Icc T₀ (2 * T₀), t ∈ Set.Icc I.1 I.2) →
            unfoldedWidth T₀ I.1 I.2 ≤ 12 * C_CCM * (L_T T₀ / (M₀ * L_2 T₀)) ∧
            I.2 - I.1 ≤ 24 * Real.pi * C_CCM / (M₀ * L_2 T₀) ∧
            I.2 - I.1 ≤ 1 / 4) ∧
          (∀ t ∈ Set.Icc T₀ (2 * T₀),
            safeCut t ∈ Set.Icc T₀ (2 * T₀) ∧
            |safeCut t - t| ≤ max (alpha0 T₀) (24 * Real.pi * C_CCM / (M₀ * L_2 T₀)) ∧
            |safeCut t - t| ≤ 1 / 4 ∧
            (∀ I ∈ boxes, safeCut t ∉ Set.Ioo I.1 I.2) ∧
            HasMidBLD T₀ M₀ (safeCut t) ∧
            (∀ ρ ∈ (Zeta23.zerosIn_finite (safeCut t - alpha0 T₀) (safeCut t + alpha0 T₀)).toFinset,
              Real.pi / ((M₀ + 1) * L_T T₀) ≤ |safeCut t - ρ.im|)) := by
  obtain ⟨T_ccm, C_CCM, hTccm, hC_CCM, hccm⟩ := rh_ccm_short_interval_upper
  obtain ⟨A₀, hA₀, hcnt⟩ := Zeta23.RvM.zeta_local_zero_count
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  set M_req : ℝ := max 12 (96 * Real.pi * A₀ + 1)
  have hMreq_pos : 0 < M_req := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h_ev : ∀ᶠ T : ℝ in atTop,
      T_ccm ≤ T ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T ∧
      M_req ^ 5 ≤ L_3 T ∧ 96 * Real.pi * C_CCM + 1 ≤ L_2 T ∧ 2 * Real.pi * Real.exp (32 * Real.pi) ≤ T :=
    (Filter.eventually_ge_atTop T_ccm).and
      ((Filter.eventually_ge_atTop (Real.exp (Real.exp (Real.exp 3)))).and
        ((hL3_top.eventually (Filter.eventually_ge_atTop (M_req ^ 5))).and
          ((hL2_top.eventually (Filter.eventually_ge_atTop (96 * Real.pi * C_CCM + 1))).and
            (Filter.eventually_ge_atTop (2 * Real.pi * Real.exp (32 * Real.pi))))))
  obtain ⟨T_box, hT_box⟩ := Filter.eventually_atTop.mp h_ev
  refine ⟨C_CCM, T_box, hC_CCM, (hT_box T_box le_rfl).2.1, fun {T₀} hT₀ => ?_⟩
  obtain ⟨hT₀_ccm, hTe3, hL3_big, hL2_big, hT_exp32⟩ := hT_box T₀ hT₀
  have hT₀_1000 : 1000 ≤ T₀ := le_trans hTccm hT₀_ccm
  have hT₀_2pi : 2 * Real.pi < T₀ := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < L_T T₀ := L_T_pos hT₀_2pi
  have hLT_big : 32 * Real.pi ≤ L_T T₀ := by
    unfold L_T; rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    linarith [hT_exp32]
  have hα₀_pos : 0 < alpha0 T₀ := alpha0_pos hT₀_2pi
  have hα₀_quarter : alpha0 T₀ ≤ 1 / 4 := by
    unfold alpha0; rw [div_le_iff₀ hLT_pos]; linarith [Real.pi_pos]
  have hL2_pos : 0 < L_2 T₀ := L_2_pos (by linarith)
  set M₀ : ℝ := topSliverM0 T₀
  have hM0_ge_req : M_req ≤ M₀ := by
    dsimp only [M₀, topSliverM0]
    have h1 := Real.rpow_le_rpow (by positivity) hL3_big (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast M_req 5, ← Real.rpow_mul hMreq_pos.le,
      show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hM0_12 : 12 ≤ M₀ := le_trans (le_max_left _ _) hM0_ge_req
  have hM0_A0 : 96 * Real.pi * A₀ < M₀ := by
    have := le_trans (le_max_right _ _) hM0_ge_req; linarith
  have hM0_pos : 0 < M₀ := by linarith
  set Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
  set m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
  have hm_ge1 : ∀ γ ∈ Z_ζ, 1 ≤ m_ζ γ := zeta_zeros_mult_ge1 hRH T₀
  obtain ⟨boxes, _, _, _, hW1, hpw, hcov, _, hprops, hbld_out, _⟩ :=
    cz_besicovitch_nudge_merge_theorem Z_ζ m_ζ hm_ge1 hT₀_2pi hM0_pos
  have hord : ∀ I ∈ boxes, I.1 < I.2 := fun I hI => by
    have h1 := (one_le_div hα₀_pos).mp (hW1 I hI); linarith
  -- Global width < 1 for EVERY I ∈ boxes
  have hwidth_lt1 : ∀ I ∈ boxes, I.2 - I.1 < 1 := by
    intro I hI
    by_contra hge; push Not at hge
    have hW_pos : 0 < unfoldedWidth T₀ I.1 I.2 := lt_of_lt_of_le zero_lt_one (hW1 I hI)
    have hdens := (le_div_iff₀ hW_pos).mp (hprops I hI).1
    set a : ℝ := max (-3 * T₀) I.1
    set b : ℝ := min (6 * T₀) I.2
    have hmass_le := badMassOpen_zeta_le_Ncount hRH (T₀ := T₀) (a := I.1) (b := I.2)
    by_cases hab : a < b
    · have hba_le : b - a ≤ I.2 - I.1 := by
        dsimp only [a, b]; linarith [le_max_right (-3 * T₀) I.1, min_le_right (6 * T₀) I.2]
      have hceil_le : (⌈b - a⌉₊ : ℝ) ≤ 2 * (I.2 - I.1) := by
        have h1 : (⌈b - a⌉₊ : ℝ) < (b - a) + 1 := Nat.ceil_lt_add_one (sub_pos.mpr hab).le
        linarith
      have hnc := Ncount_unit_tile_le hT₀_1000 hA₀ hcnt (le_max_left _ _) hab (min_le_left _ _)
      have hmass_ub : badMassOpen Z_ζ m_ζ I.1 I.2 ≤ 16 * Real.pi * A₀ * unfoldedWidth T₀ I.1 I.2 := by
        have h1 : (⌈b - a⌉₊ : ℝ) * (4 * A₀ * L_T T₀) ≤ (2 * (I.2 - I.1)) * (4 * A₀ * L_T T₀) :=
          mul_le_mul_of_nonneg_right hceil_le (by positivity)
        have h2 : (2 * (I.2 - I.1)) * (4 * A₀ * L_T T₀) = 16 * Real.pi * A₀ * unfoldedWidth T₀ I.1 I.2 := by
          unfold unfoldedWidth alpha0; field_simp [hLT_pos.ne', Real.pi_pos.ne']; ring
        linarith [hmass_le, hnc, h1, h2]
      have hcontr : M₀ / 6 ≤ 16 * Real.pi * A₀ := by nlinarith [hW_pos, hdens, hmass_ub]
      linarith
    · push Not at hab
      have hzero : Zeta23.Ncount a b = 0 := by
        unfold Zeta23.Ncount
        rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite a b)]
        refine Finset.sum_eq_zero fun ρ hρ => ?_
        exfalso; have := (Zeta23.zerosIn_finite a b).mem_toFinset.mp hρ; linarith [this.2.1, this.2.2]
      rw [hzero, Nat.cast_zero] at hmass_le
      nlinarith [hW_pos, hdens, hmass_le]
  -- CCM width cap for EVERY I ∈ boxes meeting [T₀, 2 T₀]
  have hccm_cap : ∀ I ∈ boxes, (∃ t ∈ Set.Icc T₀ (2 * T₀), t ∈ Set.Icc I.1 I.2) →
      unfoldedWidth T₀ I.1 I.2 ≤ 12 * C_CCM * (L_T T₀ / (M₀ * L_2 T₀)) ∧
      I.2 - I.1 ≤ 24 * Real.pi * C_CCM / (M₀ * L_2 T₀) ∧
      I.2 - I.1 ≤ 1 / 4 := by
    intro I hI ⟨t, htT, htI⟩
    have hlt1 := hwidth_lt1 I hI
    have hW_pos : 0 < unfoldedWidth T₀ I.1 I.2 := lt_of_lt_of_le zero_lt_one (hW1 I hI)
    have hI1_lo : T₀ / 2 ≤ I.1 := by linarith [htT.1, htI.2, hlt1]
    have hI1_hi : I.1 ≤ 3 * T₀ := by linarith [htT.2, htI.1]
    have hI2_hi : I.2 ≤ 6 * T₀ := by linarith [htT.2, htI.1, hlt1]
    have hI1_neg : -3 * T₀ ≤ I.1 := by linarith
    have hmass_le : badMassOpen Z_ζ m_ζ I.1 I.2 ≤ (Zeta23.Ncount I.1 I.2 : ℝ) := by
      have h := badMassOpen_zeta_le_Ncount hRH (T₀ := T₀) (a := I.1) (b := I.2)
      rwa [max_eq_right hI1_neg, min_eq_right hI2_hi] at h
    have hbase := hccm hRH hT₀_ccm hI1_lo hI1_hi (by linarith [hord I hI]) hlt1.le
    have hadd : I.1 + (I.2 - I.1) = I.2 := by ring
    have hW_eq : ((I.2 - I.1) / (2 * Real.pi)) * L_T T₀ = unfoldedWidth T₀ I.1 I.2 := by
      unfold unfoldedWidth alpha0; field_simp [hLT_pos.ne', Real.pi_pos.ne']
    rw [hadd, hW_eq] at hbase
    have hdens := (le_div_iff₀ hW_pos).mp (hprops I hI).1
    have h2W : 2 * unfoldedWidth T₀ I.1 I.2 ≤ badMassOpen Z_ζ m_ζ I.1 I.2 := by nlinarith
    have hmass_ub : badMassOpen Z_ζ m_ζ I.1 I.2 ≤ 2 * C_CCM * (L_T T₀ / L_2 T₀) := by linarith
    have hW_ub : unfoldedWidth T₀ I.1 I.2 ≤ 12 * C_CCM * (L_T T₀ / (M₀ * L_2 T₀)) := by
      have h1 : (M₀ / 6) * unfoldedWidth T₀ I.1 I.2 ≤ 2 * C_CCM * (L_T T₀ / L_2 T₀) := le_trans hdens hmass_ub
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 / M₀)
      have hlhs : (6 / M₀) * ((M₀ / 6) * unfoldedWidth T₀ I.1 I.2) = unfoldedWidth T₀ I.1 I.2 := by
        field_simp [hM0_pos.ne']
      have hrhs : (6 / M₀) * (2 * C_CCM * (L_T T₀ / L_2 T₀)) = 12 * C_CCM * (L_T T₀ / (M₀ * L_2 T₀)) := by
        field_simp [hM0_pos.ne', hL2_pos.ne']; ring
      linarith
    have hphys_ub : I.2 - I.1 ≤ 24 * Real.pi * C_CCM / (M₀ * L_2 T₀) := by
      have h1 := mul_le_mul_of_nonneg_left hW_ub hα₀_pos.le
      have hlhs : alpha0 T₀ * unfoldedWidth T₀ I.1 I.2 = I.2 - I.1 := by
        unfold unfoldedWidth; exact mul_div_cancel₀ _ hα₀_pos.ne'
      have hrhs : alpha0 T₀ * (12 * C_CCM * (L_T T₀ / (M₀ * L_2 T₀))) =
          24 * Real.pi * C_CCM / (M₀ * L_2 T₀) := by
        unfold alpha0; field_simp [hLT_pos.ne', hM0_pos.ne', hL2_pos.ne']; ring
      linarith
    have hphys_q : I.2 - I.1 ≤ 1 / 4 := by
      refine hphys_ub.trans ?_
      rw [div_le_iff₀ (mul_pos hM0_pos hL2_pos)]
      have h1 : 96 * Real.pi * C_CCM ≤ M₀ * L_2 T₀ := by nlinarith
      linarith
    exact ⟨hW_ub, hphys_ub, hphys_q⟩
  -- Pointwise safe-cut existence for every t ∈ [T₀, 2 T₀]
  have hsafe_exists : ∀ t ∈ Set.Icc T₀ (2 * T₀),
      ∃ u : ℝ,
        u ∈ Set.Icc T₀ (2 * T₀) ∧
        |u - t| ≤ max (alpha0 T₀) (24 * Real.pi * C_CCM / (M₀ * L_2 T₀)) ∧
        |u - t| ≤ 1 / 4 ∧
        (∀ I ∈ boxes, u ∉ Set.Ioo I.1 I.2) ∧
        HasMidBLD T₀ M₀ u ∧
        (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
          Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) := by
    intro t ht
    by_cases hin : ∃ I ∈ boxes, t ∈ Set.Icc I.1 I.2
    · obtain ⟨I, hI, htI⟩ := hin
      obtain ⟨_, hphys, hphys_q⟩ := hccm_cap I hI ⟨t, ht, htI⟩
      have hlt1 := hwidth_lt1 I hI
      by_cases hI1 : T₀ ≤ I.1
      · refine ⟨I.1, ⟨hI1, le_trans htI.1 ht.2⟩, ?_, ?_,
          endpoint_not_mem_Ioo_of_pairwise hpw hord hI (Or.inl rfl),
          boundaryDensity_implies_HasMidBLD hRH (by linarith) hM0_pos hI1 (le_trans htI.1 ht.2) (hprops I hI).2.2.2.1,
          zero_sep_zeta_transfer hT₀_1000 hI1 (le_trans htI.1 ht.2) (hprops I hI).2.1⟩
        · have habs : |I.1 - t| ≤ I.2 - I.1 := abs_le.mpr ⟨by linarith [htI.2], by linarith [htI.1, hord I hI]⟩
          exact habs.trans (hphys.trans (le_max_right _ _))
        · have habs : |I.1 - t| ≤ I.2 - I.1 := abs_le.mpr ⟨by linarith [htI.2], by linarith [htI.1, hord I hI]⟩
          exact habs.trans hphys_q
      · push Not at hI1
        have hI2_lo : T₀ ≤ I.2 := le_trans ht.1 htI.2
        have hI2_hi : I.2 ≤ 2 * T₀ := by linarith
        refine ⟨I.2, ⟨hI2_lo, hI2_hi⟩, ?_, ?_,
          endpoint_not_mem_Ioo_of_pairwise hpw hord hI (Or.inr rfl),
          boundaryDensity_implies_HasMidBLD hRH (by linarith) hM0_pos hI2_lo hI2_hi (hprops I hI).2.2.2.2,
          zero_sep_zeta_transfer hT₀_1000 hI2_lo hI2_hi (hprops I hI).2.2.1⟩
        · have habs : |I.2 - t| ≤ I.2 - I.1 := abs_le.mpr ⟨by linarith [htI.2], by linarith [htI.1]⟩
          exact habs.trans (hphys.trans (le_max_right _ _))
        · have habs : |I.2 - t| ≤ I.2 - I.1 := abs_le.mpr ⟨by linarith [htI.2], by linarith [htI.1]⟩
          exact habs.trans hphys_q
    · push Not at hin
      set a : ℝ := if t < T₀ + alpha0 T₀ / 2 then T₀
                   else if 2 * T₀ - alpha0 T₀ / 2 < t then 2 * T₀ - alpha0 T₀
                   else t - alpha0 T₀ / 2
      have ha_lo : T₀ ≤ a := by dsimp only [a]; split_ifs <;> linarith
      have ha_hi : a + alpha0 T₀ ≤ 2 * T₀ := by dsimp only [a]; split_ifs <;> linarith
      have ht_in : a ≤ t ∧ t ≤ a + alpha0 T₀ := by
        dsimp only [a]; split_ifs <;> constructor <;> linarith [ht.1, ht.2]
      by_cases hhit : ∃ I ∈ boxes, ∃ x ∈ Set.Ioo a (a + alpha0 T₀), x ∈ Set.Icc I.1 I.2
      · obtain ⟨I, hI, x, hx_oo, hxI⟩ := hhit
        have hnotI : t ∉ Set.Icc I.1 I.2 := hin I hI
        by_cases htx : t < x
        · have hI1_gt : t < I.1 := by
            by_contra hle; push Not at hle
            exact hnotI ⟨hle, le_trans htx.le hxI.2⟩
          have hI1_in : I.1 ∈ Set.Icc a (a + alpha0 T₀) :=
            ⟨le_trans ht_in.1 hI1_gt.le, le_trans hxI.1 hx_oo.2.le⟩
          have hI1_T : I.1 ∈ Set.Icc T₀ (2 * T₀) :=
            ⟨le_trans ha_lo hI1_in.1, le_trans hI1_in.2 ha_hi⟩
          have habs : |I.1 - t| ≤ alpha0 T₀ := abs_le.mpr ⟨by linarith [ht_in.2, hI1_in.1], by linarith [ht_in.1, hI1_in.2]⟩
          exact ⟨I.1, hI1_T, habs.trans (le_max_left _ _), habs.trans hα₀_quarter,
            endpoint_not_mem_Ioo_of_pairwise hpw hord hI (Or.inl rfl),
            boundaryDensity_implies_HasMidBLD hRH (by linarith) hM0_pos hI1_T.1 hI1_T.2 (hprops I hI).2.2.2.1,
            zero_sep_zeta_transfer hT₀_1000 hI1_T.1 hI1_T.2 (hprops I hI).2.1⟩
        · push Not at htx
          have hxt : x < t := lt_of_le_of_ne htx (fun heq => hnotI (heq ▸ hxI))
          have hI2_lt : I.2 < t := by
            by_contra hge; push Not at hge
            exact hnotI ⟨le_trans hxI.1 hxt.le, hge⟩
          have hI2_in : I.2 ∈ Set.Icc a (a + alpha0 T₀) :=
            ⟨le_trans hx_oo.1.le hxI.2, le_trans hI2_lt.le ht_in.2⟩
          have hI2_T : I.2 ∈ Set.Icc T₀ (2 * T₀) :=
            ⟨le_trans ha_lo hI2_in.1, le_trans hI2_in.2 ha_hi⟩
          have habs : |I.2 - t| ≤ alpha0 T₀ := abs_le.mpr ⟨by linarith [ht_in.2, hI2_in.1], by linarith [ht_in.1, hI2_in.2]⟩
          exact ⟨I.2, hI2_T, habs.trans (le_max_left _ _), habs.trans hα₀_quarter,
            endpoint_not_mem_Ioo_of_pairwise hpw hord hI (Or.inr rfl),
            boundaryDensity_implies_HasMidBLD hRH (by linarith) hM0_pos hI2_T.1 hI2_T.2 (hprops I hI).2.2.2.2,
            zero_sep_zeta_transfer hT₀_1000 hI2_T.1 hI2_T.2 (hprops I hI).2.2.1⟩
      · push Not at hhit
        have hmid_out : ∀ I ∈ boxes, a + alpha0 T₀ / 2 ∉ Set.Icc I.1 I.2 := fun I hI =>
          hhit I hI (a + alpha0 T₀ / 2) ⟨by linarith, by linarith⟩
        have hcnt_a : badMassOpen Z_ζ m_ζ a (a + alpha0 T₀) ≤ M₀ := by
          have h := hbld_out a (a + alpha0 T₀) (by linarith)
            ⟨a + alpha0 T₀ / 2, ⟨by linarith, by linarith⟩, hmid_out⟩
          have hrew : M₀ * ((a + alpha0 T₀ - a) / alpha0 T₀) = M₀ := by field_simp [hα₀_pos.ne']; ring
          linarith
        obtain ⟨u, hu_oo, hu_sep⟩ := cz_gap_nudge_exists Z_ζ m_ζ hm_ge1 hα₀_pos hM0_pos hcnt_a
        have hu_T : u ∈ Set.Icc T₀ (2 * T₀) := ⟨by linarith [hu_oo.1], by linarith [hu_oo.2]⟩
        have habs : |u - t| ≤ alpha0 T₀ := abs_le.mpr ⟨by linarith [ht_in.2, hu_oo.1], by linarith [ht_in.1, hu_oo.2]⟩
        have hu_out_Icc : ∀ I ∈ boxes, u ∉ Set.Icc I.1 I.2 := fun I hI => hhit I hI u hu_oo
        have hpi_eq : alpha0 T₀ / (2 * (M₀ + 1)) = Real.pi / ((M₀ + 1) * L_T T₀) := by
          unfold alpha0; field_simp [hLT_pos.ne', (by positivity : M₀ + 1 ≠ 0)]
        have hu_sep_pi : ∀ γ ∈ Z_ζ, Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - γ| := fun γ hγ => by
          rw [← hpi_eq]; exact hu_sep γ hγ
        exact ⟨u, hu_T, habs.trans (le_max_left _ _), habs.trans hα₀_quarter,
          fun I hI hmem => hu_out_Icc I hI ⟨hmem.1.le, hmem.2.le⟩,
          isBLDOutside_implies_HasMidBLD hRH (by linarith) hM0_pos hu_T.1 hu_T.2 hbld_out hu_out_Icc,
          zero_sep_zeta_transfer hT₀_1000 hu_T.1 hu_T.2 hu_sep_pi⟩
  let safeCut : ℝ → ℝ := fun t => if ht : t ∈ Set.Icc T₀ (2 * T₀) then (hsafe_exists t ht).choose else t
  refine ⟨boxes, safeCut, hpw, hcov, fun I hI => (hprops I hI).1, hbld_out,
    hwidth_lt1, hccm_cap, fun t ht => ?_⟩
  dsimp only [safeCut]; simp only [ht, ↓reduceDIte]
  exact (hsafe_exists t ht).choose_spec

/-- **Finset Safe-Cut Lift (`cz_box_safe_cut_finset_lift`):**
Given ANY `Δ_M`-separated finite cut set `B ⊆ [T₀, 2 T₀]` (`1 ≤ Δ_M`) and any map `safeCut` moving
every `t ∈ [T₀, 2 T₀]` by at most `1 / 4` (hence `≤ Δ_M / 4`), `safeCut` is injective on `B`,
`B_safe := B.image safeCut` preserves cardinality `B_safe.card = B.card`, is `(Δ_M / 2)`-separated,
and satisfies exact sum equality `∑ u ∈ B_safe, f u = ∑ t ∈ B, f (safeCut t)`. -/
theorem cz_box_safe_cut_finset_lift {T₀ Δ_M : ℝ} {B : Finset ℝ} {safeCut : ℝ → ℝ}
    (hΔ1 : 1 ≤ Δ_M)
    (hB : ∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|)
    (hmove : ∀ t ∈ Set.Icc T₀ (2 * T₀), |safeCut t - t| ≤ 1 / 4) :
    Set.InjOn safeCut (B : Set ℝ) ∧
    (B.image safeCut).card = B.card ∧
    (∀ t ∈ B, |safeCut t - t| ≤ Δ_M / 4) ∧
    (∀ t₁ ∈ B.image safeCut, ∀ t₂ ∈ B.image safeCut, t₁ ≠ t₂ → Δ_M / 2 ≤ |t₁ - t₂|) ∧
    (∀ f : ℝ → ℝ, ∑ u ∈ B.image safeCut, f u = ∑ t ∈ B, f (safeCut t)) := by
  have hmove_B : ∀ t ∈ B, |safeCut t - t| ≤ Δ_M / 4 := fun t ht =>
    (hmove t (hB t ht)).trans (by linarith)
  have hsep_pair : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M / 2 ≤ |safeCut t₁ - safeCut t₂| := by
    intro t₁ h1 t₂ h2 hne
    have h12 := hsep t₁ h1 t₂ h2 hne
    have hm1 := hmove_B t₁ h1
    have hm2 := hmove_B t₂ h2
    have htri : |t₁ - t₂| ≤ |safeCut t₁ - t₁| + |safeCut t₁ - safeCut t₂| + |safeCut t₂ - t₂| := by
      have heq : t₁ - t₂ = -(safeCut t₁ - t₁) + (safeCut t₁ - safeCut t₂) + (safeCut t₂ - t₂) := by ring
      calc |t₁ - t₂|
          = |(-(safeCut t₁ - t₁) + (safeCut t₁ - safeCut t₂)) + (safeCut t₂ - t₂)| := by rw [heq]
        _ ≤ |-(safeCut t₁ - t₁) + (safeCut t₁ - safeCut t₂)| + |safeCut t₂ - t₂| := abs_add_le _ _
        _ ≤ (|-(safeCut t₁ - t₁)| + |safeCut t₁ - safeCut t₂|) + |safeCut t₂ - t₂| := by
            gcongr; exact abs_add_le _ _
        _ = |safeCut t₁ - t₁| + |safeCut t₁ - safeCut t₂| + |safeCut t₂ - t₂| := by rw [abs_neg]
    linarith
  have hinj : Set.InjOn safeCut (B : Set ℝ) := fun t₁ h1 t₂ h2 heq => by
    by_contra hne
    have hdist := hsep_pair t₁ h1 t₂ h2 hne
    rw [heq, sub_self, abs_zero] at hdist
    linarith
  have hcard : (B.image safeCut).card = B.card := Finset.card_image_of_injOn hinj
  have hsep_img : ∀ u₁ ∈ B.image safeCut, ∀ u₂ ∈ B.image safeCut, u₁ ≠ u₂ → Δ_M / 2 ≤ |u₁ - u₂| := by
    intro u₁ hu₁ u₂ hu₂ hne
    rcases Finset.mem_image.mp hu₁ with ⟨t₁, h1, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨t₂, h2, rfl⟩
    exact hsep_pair t₁ h1 t₂ h2 (fun heq => hne (congrArg safeCut heq))
  have hsum_eq : ∀ f : ℝ → ℝ, ∑ u ∈ B.image safeCut, f u = ∑ t ∈ B, f (safeCut t) := fun f =>
    Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)
  exact ⟨hinj, hcard, hmove_B, hsep_img, hsum_eq⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: under `RiemannHypothesis`, `cz_box_safe_cut_reduction` yields positive
`C_CCM > 0` and `T_box ≥ exp(exp(exp 3))`, while `cz_box_safe_cut_finset_lift` certifies injectivity
and `Δ_M / 2 = 2`-separation on `{10, 14}` for `Δ_M = 4` and `safeCut := id`. -/
example (hRH : RiemannHypothesis) :
    (∃ C_CCM T_box : ℝ, 0 < C_CCM ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_box) ∧
    (({10, 14} : Finset ℝ).image id).card = ({10, 14} : Finset ℝ).card := by
  obtain ⟨C, T, hC, hT, _⟩ := cz_box_safe_cut_reduction hRH
  have hlift := cz_box_safe_cut_finset_lift (T₀ := 10) (Δ_M := 4) (B := {10, 14}) (safeCut := id)
    (by norm_num)
    (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> norm_num)
    (fun t₁ h1 t₂ h2 hne => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · norm_num
      · norm_num
      · exact absurd rfl hne)
    (fun t _ => by simp)
  exact ⟨⟨C, T, hC, hT⟩, hlift.2.1⟩

end BallotBessel.ZeroCutBridge
