/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MatomakiRadziwillPart4

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł–Tao Twisted Short-Interval Bounds under RH (`T3D_MatomakiRadziwill`)

Unifies `mrt_major_arc_mu_rh` and `mrt_minor_arc_mu` via `dirichlet_approx` to prove:
- `mrt_dyadic_short_interval_mu`: dyadic `L¹` twisted short-interval bound uniform in `α : ℝ`.
- `mrt_log_short_interval_mu`: logarithmic-average twisted short-interval bound on `(X / ω, X]`
  uniform in `α : ℝ`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory
open OpenAI.PrimeGaps

/-- **Dyadic Matomäki–Radziwiłł–Tao Twisted Short-Interval Bound under RH (`mrt_dyadic_short_interval_mu`):**
Under `RiemannHypothesis`, for every `ε > 0`, there exists `H₀ ≥ 4` such that for every `H ≥ H₀`
there exists `Y₀ ≥ 16` such that for every `Y ≥ Y₀` and every `α : ℝ`:
`(1 / Y) * ∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 Y⌋₊, ‖(1 / H) * ∑ h ∈ Icc 1 H, (μ (n + h) : ℂ) * bvExp (h * α)‖ ≤ ε`. -/
theorem mrt_dyadic_short_interval_mu (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε →
      ∃ H₀ : ℕ, 4 ≤ H₀ ∧
        ∀ H : ℕ, H₀ ≤ H →
          ∃ Y₀ : ℝ, 16 ≤ Y₀ ∧
            ∀ Y : ℝ, Y₀ ≤ Y →
              ∀ α : ℝ,
                (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
                  ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
                    (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ ε := by
  intro ε hε
  obtain ⟨Q₀, H_min, hQ₀, hHmin1, hmin⟩ := mrt_minor_arc_mu (ε := ε / 4) (by linarith)
  obtain ⟨H_maj, hHmaj4, hmaj⟩ := mrt_major_arc_mu_rh hRH hQ₀ (ε / 4) (by linarith)
  set H₀ : ℕ := max (max (H_min + Q₀) (H_maj + Q₀)) (max (2 * Q₀) (⌈32 * (Q₀ : ℝ) / ε⌉₊ + Q₀ + 4))
  refine ⟨H₀, by omega, fun H hH => ?_⟩
  set H₁ : ℕ := Q₀ * (H / Q₀)
  have hH₁_le : H₁ ≤ H := Nat.mul_div_le H Q₀
  have hH_sub : H - H₁ < Q₀ := by
    have h1 := Nat.div_add_mod H Q₀
    have h2 := Nat.mod_lt H hQ₀
    dsimp only [H₁]; omega
  have hH₁_min : H_min ≤ H₁ := by
    have : H_min + Q₀ ≤ H := ((le_max_left _ _).trans (le_max_left _ _)).trans hH
    omega
  have hH₁_maj : H_maj ≤ H₁ := by
    have : H_maj + Q₀ ≤ H := ((le_max_right _ _).trans (le_max_left _ _)).trans hH
    omega
  have hN_ge1 : 1 ≤ H₁ / Q₀ := by
    have h1 : 2 * Q₀ ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
    have h2 : Q₀ ≤ H₁ := by omega
    exact Nat.div_pos h2 hQ₀
  obtain ⟨Y_min, hYmin16, hmin_bd⟩ := hmin H₁ hH₁_min
  obtain ⟨Y_maj, hYmaj16, hmaj_bd⟩ := hmaj H₁ hH₁_maj
  refine ⟨max Y_min Y_maj, hYmin16.trans (le_max_left _ _), fun Y hY α => ?_⟩
  have hY_ge16 : 16 ≤ Y := (hYmin16.trans (le_max_left _ _)).trans hY
  have hY_pos : 0 < Y := by linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH₁_pos : (0 : ℝ) < (H₁ : ℝ) := by exact_mod_cast (by omega : 0 < H₁)
  -- Compare `H`-sum with `H₁`-sum pointwise
  have hdiff_pt : ∀ n : ℕ,
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
          (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
      ‖((1 / (H₁ : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H₁,
          (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ +
      2 * (Q₀ : ℝ) / (H : ℝ) := fun n => by
    have hsplit : ∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α) =
        (∑ h ∈ Finset.Icc 1 H₁, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)) +
        (∑ h ∈ Finset.Ioc H₁ H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)) := by
      have hun : Finset.Icc 1 H₁ ∪ Finset.Ioc H₁ H = Finset.Icc 1 H := by
        ext h; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 H₁) (Finset.Ioc H₁ H) :=
        Finset.disjoint_left.mpr fun h h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [← hun, Finset.sum_union hdisj]
    have hμ_le1 : ∀ m : ℕ, ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := fun m => by
      by_cases hsq : Squarefree m
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    have htail : ‖((1 / (H : ℝ) : ℝ) : ℂ) *
        ∑ h ∈ Finset.Ioc H₁ H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
        (Q₀ : ℝ) / (H : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖∑ h ∈ Finset.Ioc H₁ H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
          ((Finset.Ioc H₁ H).card : ℝ) := by
        calc _ ≤ ∑ h ∈ Finset.Ioc H₁ H, ‖(ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ := norm_sum_le _ _
          _ ≤ ∑ _h ∈ Finset.Ioc H₁ H, (1 : ℝ) := Finset.sum_le_sum fun h _ => by rw [norm_mul, norm_bvExp, mul_one]; exact hμ_le1 _
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.Ioc H₁ H).card : ℝ) ≤ (Q₀ : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast hH_sub.le
      calc (1 / (H : ℝ)) * _ ≤ (1 / (H : ℝ)) * (Q₀ : ℝ) := mul_le_mul_of_nonneg_left (h1.trans hcard) (by positivity)
        _ = (Q₀ : ℝ) / (H : ℝ) := by ring
    have hmain_le : ‖((1 / (H : ℝ) : ℝ) : ℂ) *
        ∑ h ∈ Finset.Icc 1 H₁, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
        ‖((1 / (H₁ : ℝ) : ℝ) : ℂ) *
        ∑ h ∈ Finset.Icc 1 H₁, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hH₁_pos (by exact_mod_cast hH₁_le)) (norm_nonneg _)
    rw [hsplit, mul_add]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hmain_le, htail, show 0 ≤ (Q₀ : ℝ) / (H : ℝ) by positivity,
          show 2 * (Q₀ : ℝ) / (H : ℝ) = (Q₀ : ℝ) / (H : ℝ) + (Q₀ : ℝ) / (H : ℝ) by ring]
  -- Apply Dirichlet approximation at `N = H₁ / Q₀`
  obtain ⟨a, q, hq1, hqN, hcop, happrox⟩ := dirichlet_approx α hN_ge1
  have hN_eq : ((H₁ / Q₀ : ℕ) : ℝ) = (H₁ : ℝ) / (Q₀ : ℝ) := by
    have hdvd : Q₀ ∣ H₁ := ⟨H / Q₀, rfl⟩
    exact Nat.cast_div hdvd (by positivity)
  have happrox' : |α - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * (H₁ : ℝ)) := by
    rw [hN_eq] at happrox
    have hrew : 1 / ((q : ℝ) * ((H₁ : ℝ) / (Q₀ : ℝ))) = (Q₀ : ℝ) / ((q : ℝ) * (H₁ : ℝ)) := by
      field_simp [(by positivity : (q : ℝ) ≠ 0), hH₁_pos.ne', (by positivity : (Q₀ : ℝ) ≠ 0)]
    linarith
  have hH₁_avg : (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      ‖((1 / (H₁ : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H₁,
        (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ ε / 4 := by
    by_cases hq_maj : q ≤ Q₀
    · exact hmaj_bd Y ((le_max_right _ _).trans hY) α a q hq1 hq_maj happrox'
    · have hm := hmin_bd Y ((le_max_left _ _).trans hY) α a q (by omega) hqN hcop happrox'
      simpa only [Complex.ofReal_div, Complex.ofReal_one] using hm
  have hcard_Y : ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) ≤ 2 * Y := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith [Nat.floor_le (show 0 ≤ 2 * Y by linarith), Nat.lt_floor_add_one Y]
  have hQ_err : 2 * (2 * (Q₀ : ℝ) / (H : ℝ)) ≤ ε / 4 := by
    have hH_ge : 32 * (Q₀ : ℝ) / ε ≤ (H : ℝ) :=
      (Nat.le_ceil _).trans (by
        have : ⌈32 * (Q₀ : ℝ) / ε⌉₊ + Q₀ + 4 ≤ H := ((le_max_right _ _).trans (le_max_right _ _)).trans hH
        exact_mod_cast (by omega : ⌈32 * (Q₀ : ℝ) / ε⌉₊ ≤ H))
    have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := Nat.cast_pos.mpr hQ₀
    calc 2 * (2 * (Q₀ : ℝ) / (H : ℝ)) ≤ 2 * (2 * (Q₀ : ℝ) / (32 * (Q₀ : ℝ) / ε)) := by gcongr
      _ = ε / 8 := by field_simp [hQ₀_pos.ne', hε.ne']; ring
      _ ≤ ε / 4 := by linarith
  calc (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
          (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖
      ≤ (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          (‖((1 / (H₁ : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H₁,
            (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ + 2 * (Q₀ : ℝ) / (H : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hdiff_pt n) (by positivity)
    _ = (1 / Y) * (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          ‖((1 / (H₁ : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H₁,
            (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖) +
        ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) / Y * (2 * (Q₀ : ℝ) / (H : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]; ring
    _ ≤ ε / 4 + 2 * (2 * (Q₀ : ℝ) / (H : ℝ)) := by
        have hdiv : ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) / Y ≤ 2 := (div_le_iff₀ hY_pos).mpr hcard_Y
        gcongr
    _ ≤ ε := by linarith

/-- **Logarithmic Matomäki–Radziwiłł–Tao Twisted Short-Interval Bound under RH (`mrt_log_short_interval_mu`):**
Under `RiemannHypothesis`, for every `ε > 0`, there exists `H₀ ≥ 4` such that for every `H ≥ H₀`
there exists `ω₀ ≥ 4` such that for every `ω ≥ ω₀` there exists `X₀ ≥ 16` such that for all `X ≥ X₀`
and all `α : ℝ`:
`(1 / log ω) * ∑ n ∈ Ioc ⌊X / ω⌋₊ ⌊X⌋₊, (1 / n) * ‖(1 / H) * ∑ h ∈ Icc 1 H, (μ (n + h) : ℂ) * bvExp (h * α)‖ ≤ ε`. -/
theorem mrt_log_short_interval_mu (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε →
      ∃ H₀ : ℕ, 4 ≤ H₀ ∧
        ∀ H : ℕ, H₀ ≤ H →
          ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
            ∀ ω : ℝ, ω₀ ≤ ω →
              ∃ X₀ : ℝ, 16 ≤ X₀ ∧
                ∀ X : ℝ, X₀ ≤ X →
                  ∀ α : ℝ,
                    (1 / Real.log ω) * ∑ n ∈ Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊,
                      (1 / (n : ℝ)) *
                        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
                          (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ ε := by
  intro ε hε
  obtain ⟨H₀, hH₀4, hdyad⟩ := mrt_dyadic_short_interval_mu hRH (ε / 4) (by linarith)
  refine ⟨H₀, hH₀4, fun H hH => ?_⟩
  obtain ⟨Y₀, hY₀16, hY_bd⟩ := hdyad H hH
  refine ⟨max 4 (Real.exp 4), le_max_left _ _, fun ω hω => ?_⟩
  have hω4 : 4 ≤ ω := (le_max_left _ _).trans hω
  have hω_pos : 0 < ω := by linarith
  have hlogω_ge4 : 4 ≤ Real.log ω := by
    have h1 := Real.log_le_log (Real.exp_pos 4) ((le_max_right _ _).trans hω)
    rwa [Real.log_exp] at h1
  have hlogω_pos : 0 < Real.log ω := by linarith
  refine ⟨max 16 (ω * Y₀), le_max_left _ _, fun X hX α => ?_⟩
  have hXω_ge : Y₀ ≤ X / ω := (le_div_iff₀ hω_pos).mpr (by linarith [(le_max_right _ _).trans hX])
  set J : ℕ := ⌈Real.log ω / Real.log 2⌉₊ + 1
  have h2J : ω ≤ (2 : ℝ) ^ J := by
    have h1 : Real.log ω / Real.log 2 ≤ (J : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.log ω / Real.log 2⌉₊ ≤ J))
    have h2 : Real.log ω ≤ Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]; exact (div_le_iff₀ (Real.log_pos (by norm_num))).mp h1
    exact (Real.log_le_log_iff hω_pos (by positivity)).mp h2
  have hcov : Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊ ⊆
      (Finset.range J).biUnion (fun j => Finset.Ioc ⌊(2 : ℝ) ^ j * (X / ω)⌋₊ ⌊2 * ((2 : ℝ) ^ j * (X / ω))⌋₊) := by
    intro n hn
    have hI := Finset.mem_Ioc.mp hn
    have hn_gt : X / ω < (n : ℝ) := Nat.lt_of_floor_lt hI.1
    have hn_le : (n : ℝ) ≤ X := (Nat.cast_le.mpr hI.2).trans (Nat.floor_le (by linarith [(le_max_left _ _).trans hX]))
    have hratio_gt : 1 < (n : ℝ) / (X / ω) := (one_lt_div (by linarith)).mpr hn_gt
    have hratio_le : (n : ℝ) / (X / ω) ≤ ω := by
      rw [div_le_iff₀ (by linarith)]; have : ω * (X / ω) = X := mul_div_cancel₀ X hω_pos.ne'; linarith
    set j : ℕ := ⌊Real.log ((n : ℝ) / (X / ω)) / Real.log 2⌋₊
    have hj_lt : j < J := by
      have h1 : Real.log ((n : ℝ) / (X / ω)) / Real.log 2 ≤ Real.log ω / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hratio_le) (Real.log_pos (by norm_num)).le
      have h2 : (j : ℝ) ≤ Real.log ω / Real.log 2 :=
        (Nat.floor_le (div_nonneg (Real.log_nonneg hratio_gt.le) (Real.log_pos (by norm_num)).le)).trans h1
      have h3 : (j : ℝ) < (J : ℝ) := by
        have hceil := Nat.le_ceil (Real.log ω / Real.log 2)
        have hJeq : (J : ℝ) = (⌈Real.log ω / Real.log 2⌉₊ : ℝ) + 1 := by dsimp only [J]; push_cast; ring
        linarith
      exact_mod_cast h3
    have h2j_le : (2 : ℝ) ^ j ≤ (n : ℝ) / (X / ω) := by
      have h1 : (j : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) / (X / ω)) :=
        (le_div_iff₀ (Real.log_pos (by norm_num))).mp
          (Nat.floor_le (div_nonneg (Real.log_nonneg hratio_gt.le) (Real.log_pos (by norm_num)).le))
      rw [← Real.log_pow] at h1
      exact (Real.log_le_log_iff (by positivity) (by linarith)).mp h1
    have hXω_pos : 0 < X / ω := by linarith
    by_cases heq : (2 : ℝ) ^ j * (X / ω) < (n : ℝ)
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · exact (Nat.floor_lt (by positivity)).mpr heq
      · have hlt : (n : ℝ) / (X / ω) < (2 : ℝ) ^ (j + 1) := by
          have h1 : Real.log ((n : ℝ) / (X / ω)) < ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
            have hlt_j : Real.log ((n : ℝ) / (X / ω)) / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2 := (div_lt_iff₀ (Real.log_pos (by norm_num))).mp hlt_j
            push_cast; linarith
          rw [← Real.log_pow] at h1
          exact (Real.log_lt_log_iff (by linarith) (by positivity)).mp h1
        have hmul : (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * (X / ω)) := by
          have := (div_lt_iff₀ (by linarith)).mp hlt
          rw [pow_succ] at this; linarith
        exact Nat.le_floor hmul
    · push Not at heq
      have h1 : (2 : ℝ) ^ j * (X / ω) ≤ (n : ℝ) := (le_div_iff₀ (by linarith)).mp h2j_le
      have h2 : (n : ℝ) = (2 : ℝ) ^ j * (X / ω) := le_antisymm heq h1
      have hj_pos : 1 ≤ j := by
        by_contra h0; push Not at h0
        have hj0 : j = 0 := by omega
        rw [hj0] at h2; simp at h2; linarith
      have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
        nth_rw 1 [← Nat.sub_add_cancel hj_pos]; rw [pow_succ]; ring
      refine Finset.mem_biUnion.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · have hlt : (2 : ℝ) ^ (j - 1) * (X / ω) < (n : ℝ) := by
          rw [h2, hpow]
          have hpos : 0 < (2 : ℝ) ^ (j - 1) * (X / ω) := by positivity
          linarith
        exact (Nat.floor_lt (by positivity)).mpr hlt
      · have hle : (n : ℝ) ≤ 2 * ((2 : ℝ) ^ (j - 1) * (X / ω)) := by rw [h2, hpow]; ring_nf; exact le_rfl
        exact Nat.le_floor hle
  -- Sum over dyadic blocks `j ∈ range J`
  have hbi_le : ∀ (S : Finset ℕ) (F : ℕ → Finset ℕ) (g : ℕ → ℝ), (∀ x, 0 ≤ g x) →
      ∑ x ∈ S.biUnion F, g x ≤ ∑ i ∈ S, ∑ x ∈ F i, g x := by
    intro S F g hg
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := F a) (s₂ := s.biUnion F) (f := g)
      have hi : 0 ≤ ∑ x ∈ F a ∩ s.biUnion F, g x := Finset.sum_nonneg fun x _ => hg x
      linarith
  have hsum_le : ∑ n ∈ Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊,
      (1 / (n : ℝ)) * ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
        (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ (J : ℝ) * (ε / 4) := by
    calc _ ≤ ∑ n ∈ (Finset.range J).biUnion (fun j => Finset.Ioc ⌊(2 : ℝ) ^ j * (X / ω)⌋₊ ⌊2 * ((2 : ℝ) ^ j * (X / ω))⌋₊),
            (1 / (n : ℝ)) * ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
              (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc ⌊(2 : ℝ) ^ j * (X / ω)⌋₊ ⌊2 * ((2 : ℝ) ^ j * (X / ω))⌋₊,
            (1 / (n : ℝ)) * ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
              (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ :=
          hbi_le _ _ _ fun _ => by positivity
      _ ≤ ∑ _j ∈ Finset.range J, (ε / 4) := by
          refine Finset.sum_le_sum fun j _ => ?_
          set Yj : ℝ := (2 : ℝ) ^ j * (X / ω)
          have hYj_ge : Y₀ ≤ Yj := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            dsimp only [Yj]; nlinarith
          have hYj_pos : 0 < Yj := by linarith
          calc ∑ n ∈ Finset.Ioc ⌊Yj⌋₊ ⌊2 * Yj⌋₊,
                (1 / (n : ℝ)) * ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
                  (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖
              ≤ ∑ n ∈ Finset.Ioc ⌊Yj⌋₊ ⌊2 * Yj⌋₊,
                (1 / Yj) * ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
                  (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ := by
                refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                exact one_div_le_one_div_of_le hYj_pos (Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hn).1).le
            _ = (1 / Yj) * ∑ n ∈ Finset.Ioc ⌊Yj⌋₊ ⌊2 * Yj⌋₊,
                ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
                  (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ := (Finset.mul_sum ..).symm
            _ ≤ ε / 4 := hY_bd Yj hYj_ge α
      _ = (J : ℝ) * (ε / 4) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hJ_le : (J : ℝ) / Real.log ω ≤ 4 := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9; linarith
    have hJ_ub : (J : ℝ) ≤ Real.log ω / Real.log 2 + 2 := by
      have h1 : (⌈Real.log ω / Real.log 2⌉₊ : ℝ) < Real.log ω / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hlogω_pos.le (Real.log_pos (by norm_num)).le)
      dsimp only [J]; push_cast; linarith
    rw [div_le_iff₀ hlogω_pos]
    have hdiv2 : Real.log ω / Real.log 2 ≤ 2 * Real.log ω := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith
    linarith
  calc (1 / Real.log ω) * ∑ n ∈ Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊, _
      ≤ (1 / Real.log ω) * ((J : ℝ) * (ε / 4)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((J : ℝ) / Real.log ω) * (ε / 4) := by ring
    _ ≤ 4 * (ε / 4) := mul_le_mul_of_nonneg_right hJ_le (by linarith)
    _ = ε := by ring

/-- Non-vacuity witness for `T3D_MatomakiRadziwill`. -/
example (hRH : RiemannHypothesis) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H → ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧ ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ α : ℝ,
        (1 / Real.log ω) * ∑ n ∈ Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊, (1 / (n : ℝ)) *
          ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
            (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ 1 :=
  mrt_log_short_interval_mu hRH 1 (by norm_num)

end HardGapBarrier1.ShellLowerBound
