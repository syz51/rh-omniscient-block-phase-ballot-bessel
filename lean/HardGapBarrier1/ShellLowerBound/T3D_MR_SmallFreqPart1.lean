/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import FormalMath.Zeta23.FromPNTPlus.ResidueCalcPart1

set_option autoImplicit false

/-!
# Track 3D — Small-Frequency `μ · χ` Analytic Setup (`T3D_MR_SmallFreqPart1`)

Pure-Mathlib holomorphic continuation of `1 / L(s, χ)` to an open neighborhood of `{Re s ≥ 1}`
together with the elementary Dirichlet tail, finite-prefix, and Newman–Zagier kernel bounds on
rectangles.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- Entire denominator for `1 / L(s, χ)`: `LFunctionTrivChar₁ q` when `χ = 1`, else `LFunction χ`. -/
noncomputable def denomLFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q s
  else DirichletCharacter.LFunction χ s

/-- Holomorphic extension of `1 / L(s, χ)` across `{Re s ≥ 1}` (taking value `0` at `s = 1` when `χ = 1`). -/
noncomputable def invLFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if χ = 1 then (s - 1) / DirichletCharacter.LFunctionTrivChar₁ q s
  else (DirichletCharacter.LFunction χ s)⁻¹

lemma differentiable_denomLFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (denomLFunction χ) := by
  unfold denomLFunction
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ

lemma denomLFunction_ne_zero_of_one_le_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : denomLFunction χ s ≠ 0 := by
  unfold denomLFunction
  split_ifs with hχ
  · by_cases hs1 : s = 1
    · rw [hs1]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ q) (.inr hs1) hs)
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

lemma differentiableAt_invLFunction_of_denom_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hne : denomLFunction χ s ≠ 0) :
    DifferentiableAt ℂ (invLFunction χ) s := by
  unfold invLFunction
  unfold denomLFunction at hne
  split_ifs with hχ
  · simp only [hχ, ↓reduceIte] at hne
    exact ((differentiableAt_id.sub (differentiableAt_const 1))).div
      ((DirichletCharacter.differentiable_LFunctionTrivChar₁ q) s) hne
  · simp only [hχ, ↓reduceIte] at hne
    exact ((DirichletCharacter.differentiable_LFunction hχ) s).inv hne

/-- Compact strip extension: for any `q ≥ 1`, `χ : DirichletCharacter ℂ q`, `R ≥ 1`, `T₀ ≥ 0`,
`invLFunction χ` is holomorphic and uniformly bounded on `[1 - δ, 1 + R] × [-(R + T₀), R + T₀]`. -/
lemma invLFunction_holomorphic_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {R T₀ : ℝ} (hR : 1 ≤ R) (hT₀ : 0 ≤ T₀) :
    ∃ (δ M : ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧ 1 ≤ M ∧
      HolomorphicOn (invLFunction χ)
        (Rectangle ((1 - δ : ℝ) - (R + T₀) * I) ((1 + R : ℝ) + (R + T₀) * I)) ∧
      ∀ s ∈ Rectangle ((1 - δ : ℝ) - (R + T₀) * I) ((1 + R : ℝ) + (R + T₀) * I),
        ‖invLFunction χ s‖ ≤ M := by
  set U : Set ℂ := {s : ℂ | denomLFunction χ s ≠ 0}
  have hU_open : IsOpen U :=
    (differentiable_denomLFunction χ).continuous.isOpen_preimage _ isOpen_ne
  set K : Set ℂ := Rectangle (((1 : ℝ) : ℂ) - ((R + T₀ : ℝ) : ℂ) * I) (((1 + R : ℝ) : ℂ) + ((R + T₀ : ℝ) : ℂ) * I)
  have hK_compact : IsCompact K := IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
  have hK_sub : K ⊆ U := fun s hs => by
    have hre_lo : (((1 : ℝ) : ℂ) - ((R + T₀ : ℝ) : ℂ) * I).re = 1 := by simp
    have hre_hi : (((1 + R : ℝ) : ℂ) + ((R + T₀ : ℝ) : ℂ) * I).re = 1 + R := by simp
    have hsre : s.re ∈ Set.uIcc (((1 : ℝ) : ℂ) - ((R + T₀ : ℝ) : ℂ) * I).re
        (((1 + R : ℝ) : ℂ) + ((R + T₀ : ℝ) : ℂ) * I).re := hs.1
    rw [hre_lo, hre_hi, Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + R)] at hsre
    exact denomLFunction_ne_zero_of_one_le_re χ hsre.1
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hK_compact.exists_cthickening_subset_open hU_open hK_sub
  set δ : ℝ := min (1 / 4) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set Rect : Set ℂ := Rectangle ((1 - δ : ℝ) - (R + T₀) * I) ((1 + R : ℝ) + (R + T₀) * I)
  have hRect_sub : Rect ⊆ U := by
    intro s hs
    have hre_lo : (((1 - δ : ℝ) : ℂ) - (R + T₀) * I).re = 1 - δ := by simp
    have hre_hi : (((1 + R : ℝ) : ℂ) + (R + T₀) * I).re = 1 + R := by simp
    have him_lo : (((1 - δ : ℝ) : ℂ) - (R + T₀) * I).im = -(R + T₀) := by simp
    have him_hi : (((1 + R : ℝ) : ℂ) + (R + T₀) * I).im = R + T₀ := by simp
    have hsre : s.re ∈ Set.uIcc (((1 - δ : ℝ) : ℂ) - (R + T₀) * I).re
        (((1 + R : ℝ) : ℂ) + (R + T₀) * I).re := hs.1
    have hsim : s.im ∈ Set.uIcc (((1 - δ : ℝ) : ℂ) - (R + T₀) * I).im
        (((1 + R : ℝ) : ℂ) + (R + T₀) * I).im := hs.2
    rw [hre_lo, hre_hi, Set.uIcc_of_le (by linarith)] at hsre
    rw [him_lo, him_hi, Set.uIcc_of_le (by linarith)] at hsim
    by_cases h1 : 1 ≤ s.re
    · exact denomLFunction_ne_zero_of_one_le_re χ h1
    · push Not at h1
      set s₀ : ℂ := ((1 : ℝ) : ℂ) + (s.im : ℂ) * I
      have hs₀_K : s₀ ∈ K := by
        refine ⟨?_, ?_⟩
        · change s₀.re ∈ Set.uIcc (((1 : ℝ) : ℂ) - ((R + T₀ : ℝ) : ℂ) * I).re
            (((1 + R : ℝ) : ℂ) + ((R + T₀ : ℝ) : ℂ) * I).re
          have hre_lo : (((1 : ℝ) : ℂ) - ((R + T₀ : ℝ) : ℂ) * I).re = 1 := by simp
          have hre_hi : (((1 + R : ℝ) : ℂ) + ((R + T₀ : ℝ) : ℂ) * I).re = 1 + R := by simp
          have hs0r : s₀.re = 1 := by simp [s₀]
          rw [hre_lo, hre_hi, hs0r, Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + R)]
          exact ⟨le_rfl, by linarith⟩
        · change s₀.im ∈ Set.uIcc (((1 : ℝ) : ℂ) - ((R + T₀ : ℝ) : ℂ) * I).im
            (((1 + R : ℝ) : ℂ) + ((R + T₀ : ℝ) : ℂ) * I).im
          have him_lo : (((1 : ℝ) : ℂ) - ((R + T₀ : ℝ) : ℂ) * I).im = -(R + T₀) := by simp
          have him_hi : (((1 + R : ℝ) : ℂ) + ((R + T₀ : ℝ) : ℂ) * I).im = R + T₀ := by simp
          have hs0i : s₀.im = s.im := by simp [s₀]
          rw [him_lo, him_hi, hs0i, Set.uIcc_of_le (by linarith)]
          exact hsim
      have hdist : dist s s₀ ≤ δ₀ := by
        rw [Complex.dist_eq]
        have hsub : s - s₀ = ((s.re - 1 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [s₀]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith [hsre.1, hδ_lt]
      exact hthick (Metric.mem_cthickening_iff.mpr
        (le_trans (Metric.infEDist_le_edist_of_mem hs₀_K)
          (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist)))
  have hholo : HolomorphicOn (invLFunction χ) Rect := fun s hs =>
    (differentiableAt_invLFunction_of_denom_ne_zero χ (hRect_sub hs)).differentiableWithinAt
  have hRect_compact : IsCompact Rect := IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
  obtain ⟨M₀, hM₀⟩ := (hRect_compact.image_of_continuousOn hholo.continuousOn.norm).bddAbove
  refine ⟨δ, max 1 M₀, hδ_pos, hδ_le, le_max_left _ _, hholo, fun s hs => ?_⟩
  exact le_trans (hM₀ ⟨s, hs, rfl⟩) (le_max_right _ _)

/-- Every Dirichlet character has `‖χ n‖ ≤ 1`. -/
lemma norm_dirichletChar_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ n‖ ≤ 1 := by
  by_cases hu : IsUnit ((n : ZMod q))
  · obtain ⟨u, hu⟩ := hu
    have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hcard : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    have hle1 : ‖χ (u : ZMod q)‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have : (1 : ℝ) < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ := one_lt_pow₀ hgt hcard.ne'
      linarith
    rwa [hu] at hle1
  · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num

/-- For `1 < Re s`, the Dirichlet series `∑ μ(n) χ(n) n^{-s}` converges to `invLFunction χ s`. -/
lemma invLFunction_eq_LSeries_moebius {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.moebius n : ℂ) * χ n) s = invLFunction χ s := by
  let f : ArithmeticFunction ℂ :=
    ⟨fun n => (ArithmeticFunction.moebius n : ℂ) * χ n, by simp⟩
  let g : ArithmeticFunction ℂ :=
    ⟨fun n => if n = 0 then 0 else χ n, by simp⟩
  have hf_sum : LSeriesSummable (fun n => f n) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    change ‖(ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤ 1
    rw [norm_mul]
    have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      by_cases hsf : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
    calc ‖(ArithmeticFunction.moebius n : ℂ)‖ * ‖χ n‖ ≤ 1 * 1 :=
          mul_le_mul hμ (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hg_sum : LSeriesSummable (fun n => g n) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    change ‖if n = 0 then (0 : ℂ) else χ n‖ ≤ 1
    split_ifs
    · simp
    · exact norm_dirichletChar_le_one χ n
  have hconv : f * g = 1 := by
    ext n
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply]
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hsum_eq : ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 =
          χ n * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) := by
        rw [Finset.mul_sum, Nat.sum_divisorsAntidiagonal (f := fun a b => f a * g b)]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hq_ne : n / d ≠ 0 := by
          intro h0; exact hn0 (by rw [← Nat.mul_div_cancel' hd_dvd, h0, mul_zero])
        change (ArithmeticFunction.moebius d : ℂ) * χ d * (if n / d = 0 then 0 else χ (n / d)) =
          χ n * (ArithmeticFunction.moebius d : ℂ)
        simp only [hq_ne, ↓reduceIte]
        have hmul : χ d * χ (n / d) = χ n := by
          rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd]
        calc (ArithmeticFunction.moebius d : ℂ) * χ d * χ (n / d)
            = (ArithmeticFunction.moebius d : ℂ) * (χ d * χ (n / d)) := by ring
          _ = χ n * (ArithmeticFunction.moebius d : ℂ) := by rw [hmul]; ring
      rw [hsum_eq]
      have hmob : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) =
          if n = 1 then 1 else 0 := by
        have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
            (1 : ArithmeticFunction ℤ) n := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
        rw [ArithmeticFunction.one_apply, ArithmeticFunction.coe_mul_zeta_apply] at h1
        exact_mod_cast h1
      rw [hmob]
      split_ifs with hn1
      · simp [hn1]
      · simp
  have hmulL : LSeries (fun n => f n) s * LSeries (fun n => g n) s = 1 := by
    rw [← ArithmeticFunction.LSeries_mul' hf_sum hg_sum, hconv]
    unfold LSeries
    rw [tsum_eq_single 1]
    · simp [LSeries.term]
    · intro k hk
      by_cases hk0 : k = 0
      · simp [LSeries.term, hk0]
      · simp [LSeries.term, hk0, hk]
  have hgL : LSeries (fun n => g n) s = DirichletCharacter.LFunction χ s := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn0 : n = 0
    · simp [LSeries.term, hn0]
    · simp [LSeries.term, hn0, g]
  rw [hgL] at hmulL
  have hLne : DirichletCharacter.LFunction χ s ≠ 0 := by
    have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; linarith
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hs1) hs.le
  have hinv_eq : LSeries (fun n => f n) s = (DirichletCharacter.LFunction χ s)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmulL
  have hinv_fn : invLFunction χ s = (DirichletCharacter.LFunction χ s)⁻¹ := by
    unfold invLFunction
    split_ifs with hχ
    · have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; linarith
      simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1, hχ]
      have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      field_simp [hsub_ne, hLne]
    · rfl
  exact hinv_eq.trans hinv_fn.symm

/-- Elementary tail bound for a `1`-bounded Dirichlet series: for `Re z > 0` and `N ≥ 1`,
`‖∑' n, a n / n^{1+z} - ∑_{n=1}^N a n / n^{1+z}‖ ≤ N^{-Re z} / Re z`. -/
lemma dirichlet_tail_norm_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.re) :
    ‖LSeries a (1 + z) - ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 + z)‖ ≤
      (N : ℝ) ^ (-z.re) / z.re := by
  have hre : 1 < (1 + z).re := by simp; linarith
  have hsum : LSeriesSummable a (1 + z) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ha n) hre
  have hsum_if : Summable (fun n : ℕ => if N < n then LSeries.term a (1 + z) n else 0) :=
    Summable.of_norm_bounded_eventually (g := fun n => ‖LSeries.term a (1 + z) n‖)
      hsum.norm (Filter.Eventually.of_forall fun n => by split_ifs <;> simp)
  have hsub : LSeries a (1 + z) - ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 + z) =
      ∑' n : ℕ, if N < n then LSeries.term a (1 + z) n else 0 := by
    have hfin : ∑ n ∈ Finset.range (N + 1), LSeries.term a (1 + z) n =
        ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 + z) := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), LSeries.term_zero, zero_add]
      have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [LSeries.term, hn0]
    rw [LSeries, ← hfin, ← hsum.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
    rw [← hsum_if.sum_add_tsum_nat_add (N + 1)]
    have hzero : ∑ n ∈ Finset.range (N + 1), (if N < n then LSeries.term a (1 + z) n else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have : ¬ N < n := by have := Finset.mem_range.mp hn; omega
        simp [this]
    rw [hzero, zero_add]
    refine tsum_congr fun k => ?_
    have : N < k + (N + 1) := by omega
    simp [this]
  rw [hsub]
  have hsum_r : Summable (fun k : ℕ => ((k + (N + 1) : ℕ) : ℝ) ^ (-(1 + z.re))) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + z.re))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hshift := hbase.comp_injective (add_left_injective (N + 1))
    refine hshift.congr fun k => ?_
    change (((k + (N + 1) : ℕ) : ℝ) ^ (1 + z.re))⁻¹ = ((k + (N + 1) : ℕ) : ℝ) ^ (-(1 + z.re))
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
  have hnorm_le : ‖∑' n : ℕ, if N < n then LSeries.term a (1 + z) n else 0‖ ≤
      ∑' k : ℕ, ((k + (N + 1) : ℕ) : ℝ) ^ (-(1 + z.re)) := by
    refine (norm_tsum_le_tsum_norm hsum_if.norm).trans ?_
    rw [← hsum_if.norm.sum_add_tsum_nat_add (N + 1)]
    have hzero : ∑ n ∈ Finset.range (N + 1), ‖if N < n then LSeries.term a (1 + z) n else 0‖ = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have : ¬ N < n := by have := Finset.mem_range.mp hn; omega
        simp [this]
    rw [hzero, zero_add]
    refine Summable.tsum_le_tsum (fun k => ?_) (hsum_if.norm.comp_injective (add_left_injective (N + 1))) hsum_r
    have hlt : N < k + (N + 1) := by omega
    have hne : k + (N + 1) ≠ 0 := by omega
    simp only [hlt, ↓reduceIte, LSeries.term, hne, norm_div]
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre1 : (1 + z).re = 1 + z.re := by simp
    rw [hre1, Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
    exact div_le_div_of_nonneg_right (ha _) (by positivity)
  refine hnorm_le.trans ?_
  -- Integral test via partial sums `∑_{k < K} (N + 1 + k)^{-(1+σ)} ≤ ∫_N^{N+K} t^{-(1+σ)} dt ≤ N^{-σ}/σ`
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, ((k + (N + 1) : ℕ) : ℝ) ^ (-(1 + z.re)) ≤
      (N : ℝ) ^ (-z.re) / z.re := by
      intro K
      have hstep : ∀ k : ℕ, ((k + (N + 1) : ℕ) : ℝ) ^ (-(1 + z.re)) ≤
          ∫ t in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), t ^ (-(1 + z.re)) := fun k => by
        have hle1 : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        have hpos : 0 < ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + k)
        have hcont : ContinuousOn (fun t : ℝ => t ^ (-(1 + z.re)))
            (Set.uIcc ((N + k : ℕ) : ℝ) ((N + k + 1 : ℕ) : ℝ)) := by
          rw [Set.uIcc_of_le hle1]
          exact fun t ht => ContinuousAt.continuousWithinAt
            (Real.continuousAt_rpow_const t _ (Or.inl (lt_of_lt_of_le hpos ht.1).ne'))
        calc ((k + (N + 1) : ℕ) : ℝ) ^ (-(1 + z.re))
            = ∫ _t in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
                ((k + (N + 1) : ℕ) : ℝ) ^ (-(1 + z.re)) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
          _ ≤ ∫ t in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), t ^ (-(1 + z.re)) := by
                refine intervalIntegral.integral_mono_on hle1 intervalIntegrable_const
                  hcont.intervalIntegrable fun t ht => ?_
                have ht_pos : 0 < t := lt_of_lt_of_le hpos ht.1
                have ht_le : t ≤ ((k + (N + 1) : ℕ) : ℝ) := by
                  have : ((N + k + 1 : ℕ) : ℝ) = ((k + (N + 1) : ℕ) : ℝ) := by push_cast; ring
                  linarith [ht.2]
                exact Real.rpow_le_rpow_of_nonpos ht_pos ht_le (by linarith)
      have hsum_int : ∑ k ∈ Finset.range K,
            ∫ t in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), t ^ (-(1 + z.re)) =
          ∫ t in (N : ℝ)..((N + K : ℕ) : ℝ), t ^ (-(1 + z.re)) := by
        induction K with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
          have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 + z.re))) volume (N : ℝ) ((N + m : ℕ) : ℝ) := by
            apply ContinuousOn.intervalIntegrable
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right N m)]
            exact fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl (lt_of_lt_of_le hpos ht.1).ne')).continuousWithinAt
          have hint2 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 + z.re))) volume ((N + m : ℕ) : ℝ) ((N + m + 1 : ℕ) : ℝ) := by
            apply ContinuousOn.intervalIntegrable
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ (N + m))]
            have hpm : 0 < ((N + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + m)
            exact fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl (lt_of_lt_of_le hpm ht.1).ne')).continuousWithinAt
          exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      refine (Finset.sum_le_sum fun k _ => hstep k).trans ?_
      rw [hsum_int, integral_rpow (Or.inr ⟨by linarith, by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right N K)]
        intro h0
        have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        linarith [h0.1]⟩)]
      have h1 : -(1 + z.re) + 1 = -z.re := by ring
      rw [h1]
      have hpos : (0 : ℝ) ≤ ((N + K : ℕ) : ℝ) ^ (-z.re) / z.re := by positivity
      have : (((N + K : ℕ) : ℝ) ^ (-z.re) - (N : ℝ) ^ (-z.re)) / (-z.re) =
          (N : ℝ) ^ (-z.re) / z.re - ((N + K : ℕ) : ℝ) ^ (-z.re) / z.re := by ring
      linarith
  exact hsum_r.tsum_le_of_sum_range_le hpart

/-- Elementary prefix bound for `Re z = -x < 0` (`x > 0`, `N ≥ 1`):
`‖∑_{n=1}^N a n / n^{1 + z}‖ * N^{-x} ≤ 1/x + (if x ≤ 1 then 1 else 1/N)`. -/
lemma dirichlet_prefix_norm_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} {x : ℝ} (hx : 0 < x) (hzre : z.re = -x) :
    ‖∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 + z)‖ * (N : ℝ) ^ (-x) ≤
      1 / x + if x ≤ 1 then 1 else 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 + z)‖ ≤
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (x - 1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre : (1 + z).re = 1 - x := by simp [hzre]; ring
    rw [hre, show (n : ℝ) ^ (x - 1) = 1 / (n : ℝ) ^ (1 - x) by
      rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]; congr 1; ring]
    exact div_le_div_of_nonneg_right (ha n) (by positivity)
  have hpow_le : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (x - 1) ≤
      (N : ℝ) ^ x / x + if x ≤ 1 then 1 else (N : ℝ) ^ (x - 1) := by
    split_ifs with hx1
    · -- `0 < x ≤ 1`: `t ↦ t^{x - 1}` is decreasing on `[1, N]`
      have hsplit : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (x - 1) =
          1 + ∑ n ∈ Finset.Ioc 1 N, (n : ℝ) ^ (x - 1) := by
        have h1 : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [h1, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
      rw [hsplit]
      have hstep : ∀ n ∈ Finset.Ioc 1 N, (n : ℝ) ^ (x - 1) ≤
          ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (x - 1) := fun n hn => by
        have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hcont : ContinuousOn (fun t : ℝ => t ^ (x - 1)) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
          rw [Set.uIcc_of_le hle]
          exact fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl (lt_of_lt_of_le hpos ht.1).ne')).continuousWithinAt
        calc (n : ℝ) ^ (x - 1)
            = ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (x - 1) := by
                rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]; simp
          _ ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (x - 1) :=
                intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable fun t ht =>
                  Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hpos ht.1) ht.2 (by linarith)
      have htele : ∀ M : ℕ, 1 ≤ M →
          ∑ n ∈ Finset.Ioc 1 M, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (x - 1) =
          ∫ t in (1 : ℝ)..(M : ℝ), t ^ (x - 1) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ioc_succ_top hk, ih, Nat.add_sub_cancel]
          have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (x - 1)) volume (1 : ℝ) (k : ℝ) := by
            apply ContinuousOn.intervalIntegrable
            rw [Set.uIcc_of_le (by exact_mod_cast hk)]
            exact fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt
          have hint2 : IntervalIntegrable (fun t : ℝ => t ^ (x - 1)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
            apply ContinuousOn.intervalIntegrable
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            exact fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt
          exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hint_val : ∫ t in (1 : ℝ)..(N : ℝ), t ^ (x - 1) = ((N : ℝ) ^ x - 1) / x := by
        rw [integral_rpow (Or.inr ⟨by linarith, by
          rw [Set.uIcc_of_le (by exact_mod_cast hN)]; intro h0; linarith [h0.1]⟩)]
        have : x - 1 + 1 = x := by ring
        rw [this, Real.one_rpow]
      have hle_sum : ∑ n ∈ Finset.Ioc 1 N, (n : ℝ) ^ (x - 1) ≤ ((N : ℝ) ^ x - 1) / x := by
        calc _ ≤ ∑ n ∈ Finset.Ioc 1 N, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (x - 1) :=
              Finset.sum_le_sum hstep
          _ = ((N : ℝ) ^ x - 1) / x := by rw [htele N hN, hint_val]
      have hneg : ((N : ℝ) ^ x - 1) / x ≤ (N : ℝ) ^ x / x :=
        div_le_div_of_nonneg_right (by linarith) hx.le
      linarith
    · -- `x > 1`: `t ↦ t^{x - 1}` is increasing on `[0, N]`
      push Not at hx1
      have hsplit : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (x - 1) =
          (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (x - 1)) + (N : ℝ) ^ (x - 1) := by
        have h1 : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h1, Finset.sum_insert (by simp), add_comm]
      rw [hsplit]
      have hstep : ∀ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (x - 1) ≤
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (x - 1) := fun n hn => by
        have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        have hcont : ContinuousOn (fun t : ℝ => t ^ (x - 1)) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
          (Real.continuous_rpow_const (by linarith : 0 ≤ x - 1)).continuousOn
        calc (n : ℝ) ^ (x - 1)
            = ∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℝ) ^ (x - 1) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
          _ ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (x - 1) :=
                intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable fun t ht =>
                  Real.rpow_le_rpow (Nat.cast_nonneg n) ht.1 (by linarith)
      have htele : ∀ M : ℕ, 1 ≤ M →
          ∑ n ∈ Finset.Ico 1 M, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (x - 1) =
          ∫ t in (1 : ℝ)..(M : ℝ), t ^ (x - 1) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]
          exact intervalIntegral.integral_add_adjacent_intervals
            ((Real.continuous_rpow_const (by linarith : 0 ≤ x - 1)).intervalIntegrable _ _)
            ((Real.continuous_rpow_const (by linarith : 0 ≤ x - 1)).intervalIntegrable _ _)
      have hint_val : ∫ t in (1 : ℝ)..(N : ℝ), t ^ (x - 1) = ((N : ℝ) ^ x - 1) / x := by
        rw [integral_rpow (Or.inl (by linarith : -1 < x - 1))]
        have : x - 1 + 1 = x := by ring
        rw [this, Real.one_rpow]
      have hle_sum : ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (x - 1) ≤ (N : ℝ) ^ x / x := by
        calc _ ≤ ∑ n ∈ Finset.Ico 1 N, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (x - 1) :=
              Finset.sum_le_sum hstep
          _ = ((N : ℝ) ^ x - 1) / x := by rw [htele N hN, hint_val]
          _ ≤ (N : ℝ) ^ x / x := div_le_div_of_nonneg_right (by linarith) hx.le
      linarith
  have hmul := mul_le_mul_of_nonneg_right (hsum_le.trans hpow_le) (Real.rpow_nonneg hN_pos.le (-x))
  refine hmul.trans ?_
  rw [add_mul, div_mul_eq_mul_div, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
  split_ifs with hx1
  · have hNneg : (N : ℝ) ^ (-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
    linarith
  · rw [← Real.rpow_add hN_pos, show x - 1 + -x = -1 by ring, Real.rpow_neg_one, ← one_div]

/-- Newman–Zagier kernel `K_R(z) = 1 / z + z / R^2`. -/
noncomputable def nzKernel (R : ℝ) (z : ℂ) : ℂ := 1 / z + z / ((R : ℂ) ^ 2)

/-- Horizontal-edge cancellation: for `z = x ± i R` with `|x| ≤ R` and `R > 0`,
`‖nzKernel R z‖ ≤ 3 * |x| / R^2`. -/
lemma norm_nzKernel_horiz_le {R x sgn : ℝ} (hR : 0 < R) (hsgn : sgn = 1 ∨ sgn = -1)
    (hx : |x| ≤ R) :
    ‖nzKernel R ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * |x| / R ^ 2 := by
  set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
  have hz_im : z.im = sgn * R := by simp [z]
  have hz_norm_ge : R ≤ ‖z‖ := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    rw [hz_im, abs_mul, abs_of_pos hR] at h1
    rcases hsgn with rfl | rfl <;> simpa using h1
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm_ge; linarith
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hrew : nzKernel R z = ((x : ℂ) * ((x : ℂ) + (2 * sgn * R : ℝ) * I)) / ((R : ℂ) ^ 2 * z) := by
    unfold nzKernel
    field_simp [hz_ne, hR_ne]
    have hsq : z ^ 2 + (R : ℂ) ^ 2 = (x : ℂ) * ((x : ℂ) + (2 * sgn * R : ℝ) * I) := by
      apply Complex.ext
      · simp [z, sq]; nlinarith [hsgn_sq]
      · simp [z, sq]; ring
    linear_combination hsq
  rw [hrew, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hR.le]
  have hnum : ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖
        ≤ ‖(x : ℂ)‖ + ‖((2 * sgn * R : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + |2 * sgn * R| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R + 2 * R := by
          have : |2 * sgn * R| = 2 * R := by
            rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
          linarith
      _ = 3 * R := by ring
  calc |x| * ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖ / (R ^ 2 * ‖z‖)
      ≤ |x| * (3 * R) / (R ^ 2 * R) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (abs_nonneg x))
          (by positivity) (mul_le_mul_of_nonneg_left hz_norm_ge (sq_nonneg R))
    _ = 3 * |x| / R ^ 2 := by field_simp [hR.ne']

/-- Vertical-edge bound for `nzKernel R`: for `|z.re| = c > 0`, `|z.im| ≤ R`, `c ≤ R`:
`‖nzKernel R z‖ ≤ 1 / c + 2 / R`. -/
lemma norm_nzKernel_vert_le {R c y : ℝ} (hR : 0 < R) (hc : 0 < c) (hcR : c ≤ R) (hy : |y| ≤ R)
    {x : ℝ} (hx : |x| = c) :
    ‖nzKernel R ((x : ℂ) + (y : ℂ) * I)‖ ≤ 1 / c + 2 / R := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have h1 : c ≤ ‖z‖ := by
    have := Complex.abs_re_le_norm z; simpa [z, hx] using this
  have h2 : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * R := by linarith
  unfold nzKernel
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_one, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hA : 1 / ‖z‖ ≤ 1 / c := one_div_le_one_div_of_le hc h1
  have hB : ‖z‖ / R ^ 2 ≤ 2 / R := by
    calc ‖z‖ / R ^ 2 ≤ (2 * R) / R ^ 2 := div_le_div_of_nonneg_right h2 (sq_nonneg R)
      _ = 2 / R := by field_simp [hR.ne']
  linarith

/-- Non-vacuity witness for `T3D_MR_SmallFreqPart1`. -/
example : ‖nzKernel 2 (1 + 2 * I)‖ ≤ 3 / 4 := by
  have h := norm_nzKernel_horiz_le (R := 2) (x := 1) (sgn := 1) (by norm_num) (Or.inl rfl) (by norm_num)
  norm_num at h; simpa using h

end HardGapBarrier1.ShellLowerBound
