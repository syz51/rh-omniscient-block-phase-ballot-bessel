/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MatomakiRadziwillPart1

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł–Tao Discrete-to-Continuous Helpers (`T3D_MatomakiRadziwillPart2`)

Converts discrete short-interval `L¹` averages into `Real.sqrt` of continuous `L²` averages:
- `short_sum_shift_lip`: `|x - u| ≤ 1` shifts a short sum by `≤ 2`.
- `discrete_short_avg_le_sqrt_l2`: bounds `(1/Y) ∑_{Y < m ≤ 2Y} ‖(1/L') ∑_{m/d < k ≤ m/d + L'} a k‖`
  by `Real.sqrt ((1/(Y/d)) ∫_{Y/d}^{2Y/d} ‖...‖² dx) + 4/L' + 4/Y`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- Shifting the endpoint of a short sum `∑_{m ∈ Ioc ⌊u⌋₊ ⌊u + L⌋₊} a m` by `|x - u| ≤ 1`
changes the sum by at most `2` when `‖a m‖ ≤ 1`. -/
lemma short_sum_shift_lip (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1)
    {u x L : ℝ} (_hu : 0 ≤ u) (hx : 0 ≤ x) (hL : 0 ≤ L) (hux : u ≤ x) (hxu : x ≤ u + 1) :
    ‖∑ m ∈ Finset.Ioc ⌊u⌋₊ ⌊u + L⌋₊, a m - ∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊, a m‖ ≤ 2 := by
  have h1 : ⌊u⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hux
  have h2 : ⌊u + L⌋₊ ≤ ⌊x + L⌋₊ := Nat.floor_mono (by linarith)
  have h3 : ⌊x⌋₊ ≤ ⌊u⌋₊ + 1 := by
    have : x < (⌊u⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one u]
    have hlt : ⌊x⌋₊ < ⌊u⌋₊ + 2 := (Nat.floor_lt hx).mpr (by push_cast; linarith)
    omega
  have h4 : ⌊x + L⌋₊ ≤ ⌊u + L⌋₊ + 1 := by
    have : x + L < (⌊u + L⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (u + L)]
    have hlt : ⌊x + L⌋₊ < ⌊u + L⌋₊ + 2 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
    omega
  have h5 : ⌊u⌋₊ ≤ ⌊u + L⌋₊ := Nat.floor_mono (by linarith)
  have h6 : ⌊x⌋₊ ≤ ⌊x + L⌋₊ := Nat.floor_mono (by linarith)
  have hU1 : Finset.Ioc ⌊u⌋₊ ⌊u + L⌋₊ ∪ Finset.Ioc ⌊u + L⌋₊ ⌊x + L⌋₊ = Finset.Ioc ⌊u⌋₊ ⌊x + L⌋₊ := by
    ext m; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hD1 : Disjoint (Finset.Ioc ⌊u⌋₊ ⌊u + L⌋₊) (Finset.Ioc ⌊u + L⌋₊ ⌊x + L⌋₊) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 => by
      have := (Finset.mem_Ioc.mp hm1).2; have := (Finset.mem_Ioc.mp hm2).1; omega
  have hU2 : Finset.Ioc ⌊u⌋₊ ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊ = Finset.Ioc ⌊u⌋₊ ⌊x + L⌋₊ := by
    ext m; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hD2 : Disjoint (Finset.Ioc ⌊u⌋₊ ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 => by
      have := (Finset.mem_Ioc.mp hm1).2; have := (Finset.mem_Ioc.mp hm2).1; omega
  have heq : ∑ m ∈ Finset.Ioc ⌊u⌋₊ ⌊u + L⌋₊, a m - ∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊, a m =
      ∑ m ∈ Finset.Ioc ⌊u⌋₊ ⌊x⌋₊, a m - ∑ m ∈ Finset.Ioc ⌊u + L⌋₊ ⌊x + L⌋₊, a m := by
    have hs1 := Finset.sum_union hD1 (f := a); rw [hU1] at hs1
    have hs2 := Finset.sum_union hD2 (f := a); rw [hU2] at hs2
    linear_combination hs2 - hs1
  rw [heq]
  have hbnd : ∀ A B : ℕ, B ≤ A + 1 → ‖∑ m ∈ Finset.Ioc A B, a m‖ ≤ 1 := fun A B hAB => by
    calc ‖∑ m ∈ Finset.Ioc A B, a m‖ ≤ ∑ m ∈ Finset.Ioc A B, ‖a m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Ioc A B, (1 : ℝ) := Finset.sum_le_sum fun m _ => ha m
      _ = ((Finset.Ioc A B).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 1 := by rw [Nat.card_Ioc]; exact_mod_cast (by omega : B - A ≤ 1)
  calc ‖∑ m ∈ Finset.Ioc ⌊u⌋₊ ⌊x⌋₊, a m - ∑ m ∈ Finset.Ioc ⌊u + L⌋₊ ⌊x + L⌋₊, a m‖
      ≤ ‖∑ m ∈ Finset.Ioc ⌊u⌋₊ ⌊x⌋₊, a m‖ + ‖∑ m ∈ Finset.Ioc ⌊u + L⌋₊ ⌊x + L⌋₊, a m‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (hbnd _ _ h3) (hbnd _ _ h4)
    _ = 2 := by norm_num

/-- Converts the discrete `L¹` short-interval average over `m ∈ Ioc ⌊Y⌋₊ ⌊2 Y⌋₊` (at scale `m / d`)
into `Real.sqrt` of the continuous `L²` average on `[Y / d, 2 * (Y / d)]`. -/
lemma discrete_short_avg_le_sqrt_l2 (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1)
    {Y L' : ℝ} {d : ℕ} (hd : 1 ≤ d) (hY : 16 * (d : ℝ) ≤ Y) (hL' : 1 ≤ L') :
    (1 / Y) * ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        ‖((1 / L' : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc ⌊(m : ℝ) / (d : ℝ)⌋₊ ⌊(m : ℝ) / (d : ℝ) + L'⌋₊, a k‖ ≤
      Real.sqrt ((1 / (Y / (d : ℝ))) * ∫ x in Set.Icc (Y / (d : ℝ)) (2 * (Y / (d : ℝ))),
        ‖((1 / L' : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊, a k‖ ^ 2) +
      4 / L' + 4 / Y := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hY_pos : 0 < Y := by linarith
  have hL'_pos : 0 < L' := by linarith
  set X : ℝ := Y / (d : ℝ)
  have hX_ge16 : 16 ≤ X := by dsimp only [X]; rw [le_div_iff₀ hd_pos]; linarith
  have hX_pos : 0 < X := by linarith
  let g : ℝ → ℝ := fun x => ‖((1 / L' : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊, a k‖
  have hg_nn : ∀ x, 0 ≤ g x := fun _ => norm_nonneg _
  have hg_le : ∀ x, 0 ≤ x → g x ≤ 2 := fun x hx => by
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊, a k‖ ≤ ((Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊).card : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊, ‖a k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊, (1 : ℝ) := Finset.sum_le_sum fun k _ => ha k
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊).card : ℝ) ≤ L' + 1 := by
      rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
      linarith [Nat.floor_le (show 0 ≤ x + L' by linarith), Nat.lt_floor_add_one x]
    calc (1 / L') * ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊, a k‖
        ≤ (1 / L') * (L' + 1) := mul_le_mul_of_nonneg_left (hsum.trans hcard) (by positivity)
      _ = 1 + 1 / L' := by field_simp [hL'_pos.ne']
      _ ≤ 2 := by have : 1 / L' ≤ 1 := (div_le_one hL'_pos).mpr hL'; linarith
  have hg_meas : Measurable g := by
    have hsum_meas : Measurable (fun x : ℝ => ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊, a k) := by
      have hfloor_m : Measurable (fun x : ℝ => ⌊x⌋₊) := Nat.measurable_floor
      have hfloor2_m : Measurable (fun x : ℝ => ⌊x + L'⌋₊) :=
        Nat.measurable_floor.comp (measurable_id.add measurable_const)
      have hpair : Measurable (fun x : ℝ => (⌊x⌋₊, ⌊x + L'⌋₊)) := hfloor_m.prodMk hfloor2_m
      exact (measurable_of_countable (fun p : ℕ × ℕ => ∑ k ∈ Finset.Ioc p.1 p.2, a k)).comp hpair
    exact (measurable_const.mul hsum_meas).norm
  have hg_int : IntegrableOn g (Set.Icc X (2 * X)) volume := by
    refine Integrable.mono' (integrableOn_const (C := (2 : ℝ)) (hs := measure_Icc_lt_top.ne))
      hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (hg_nn x)]; exact hg_le x (by linarith [hx.1])
  have hg2_int : IntegrableOn (fun x => (g x) ^ 2) (Set.Icc X (2 * X)) volume := by
    refine Integrable.mono' (integrableOn_const (C := (4 : ℝ)) (hs := measure_Icc_lt_top.ne))
      (hg_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h2 := hg_le x (by linarith [hx.1])
    nlinarith [hg_nn x]
  have hY_ge16 : 16 ≤ Y := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hY_fl : ⌊Y⌋₊ + 1 ≤ ⌊2 * Y⌋₊ := by
    have : (⌊Y⌋₊ : ℝ) + 1 ≤ 2 * Y := by linarith [Nat.floor_le hY_pos.le]
    exact Nat.le_floor (by push_cast; linarith)
  set I : Finset ℕ := Finset.Ioc ⌊Y⌋₊ (⌊2 * Y⌋₊ - 1)
  have hsplit : ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g ((m : ℝ) / (d : ℝ)) =
      (∑ m ∈ I, g ((m : ℝ) / (d : ℝ))) + g ((⌊2 * Y⌋₊ : ℝ) / (d : ℝ)) := by
    have hun : Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ = insert ⌊2 * Y⌋₊ I := by
      ext m; simp only [I, Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : ⌊2 * Y⌋₊ ∉ I := by simp only [I, Finset.mem_Ioc]; omega
    rw [hun, Finset.sum_insert hnot, add_comm]
  have hstep : ∀ m ∈ I,
      (1 / (d : ℝ)) * g ((m : ℝ) / (d : ℝ)) ≤
        (∫ x in Set.Ioc ((m : ℝ) / (d : ℝ)) (((m : ℝ) + 1) / (d : ℝ)), g x) +
        (1 / (d : ℝ)) * (2 / L') := fun m hm => by
    have hI := Finset.mem_Ioc.mp hm
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) / (d : ℝ) := by positivity
    have hpt : ∀ x ∈ Set.Ioc ((m : ℝ) / (d : ℝ)) (((m : ℝ) + 1) / (d : ℝ)),
        g ((m : ℝ) / (d : ℝ)) - 2 / L' ≤ g x := fun x hx => by
      have hux : (m : ℝ) / (d : ℝ) ≤ x := hx.1.le
      have hxu : x ≤ (m : ℝ) / (d : ℝ) + 1 := by
        have h1d : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd)
        have hadd : ((m : ℝ) + 1) / (d : ℝ) = (m : ℝ) / (d : ℝ) + 1 / (d : ℝ) := by ring
        linarith [hx.2, hadd]
      have hlip := short_sum_shift_lip a ha hm_nn (by linarith) hL'_pos.le hux hxu
      have hsub : g ((m : ℝ) / (d : ℝ)) - g x ≤
          ‖((1 / L' : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc ⌊(m : ℝ) / (d : ℝ)⌋₊ ⌊(m : ℝ) / (d : ℝ) + L'⌋₊, a k -
            ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊, a k)‖ := by
        dsimp only [g]
        rw [mul_sub]; exact norm_sub_norm_le _ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hsub
      have h2 : (1 / L') * ‖∑ k ∈ Finset.Ioc ⌊(m : ℝ) / (d : ℝ)⌋₊ ⌊(m : ℝ) / (d : ℝ) + L'⌋₊, a k -
          ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊, a k‖ ≤ 2 / L' := by
        calc _ ≤ (1 / L') * 2 := mul_le_mul_of_nonneg_left hlip (by positivity)
          _ = 2 / L' := by ring
      linarith
    have hsub_Icc : Set.Ioc ((m : ℝ) / (d : ℝ)) (((m : ℝ) + 1) / (d : ℝ)) ⊆ Set.Icc X (2 * X) := by
      intro x hx
      have hm_lo : Y < (m : ℝ) := Nat.lt_of_floor_lt hI.1
      have hm_hi : (m : ℝ) + 1 ≤ 2 * Y := by
        have h1 : m + 1 ≤ ⌊2 * Y⌋₊ := by omega
        exact (by exact_mod_cast h1 : (m : ℝ) + 1 ≤ (⌊2 * Y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      exact ⟨by dsimp only [X]; linarith [div_le_div_of_nonneg_right hm_lo.le hd_pos.le, hx.1],
             by dsimp only [X]; have : 2 * (Y / (d : ℝ)) = 2 * Y / (d : ℝ) := by ring
                rw [this]; exact hx.2.trans (div_le_div_of_nonneg_right hm_hi hd_pos.le)⟩
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hg_int.mono_set hsub_Icc) measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by
        have : ((m : ℝ) + 1) / (d : ℝ) - (m : ℝ) / (d : ℝ) = 1 / (d : ℝ) := by ring
        rw [this]; positivity)] at hmono
    have hlen : ((m : ℝ) + 1) / (d : ℝ) - (m : ℝ) / (d : ℝ) = 1 / (d : ℝ) := by ring
    rw [hlen] at hmono
    linarith
  have hsum_int : ∑ m ∈ I, ∫ x in Set.Ioc ((m : ℝ) / (d : ℝ)) (((m : ℝ) + 1) / (d : ℝ)), g x ≤
      ∫ x in Set.Icc X (2 * X), g x := by
    have hsub_all : ∀ m ∈ I, Set.Ioc ((m : ℝ) / (d : ℝ)) (((m : ℝ) + 1) / (d : ℝ)) ⊆ Set.Icc X (2 * X) := by
      intro m hm x hx
      have hI := Finset.mem_Ioc.mp hm
      have hm_lo : Y < (m : ℝ) := Nat.lt_of_floor_lt hI.1
      have hm_hi : (m : ℝ) + 1 ≤ 2 * Y := by
        have h1 : m + 1 ≤ ⌊2 * Y⌋₊ := by omega
        exact (by exact_mod_cast h1 : (m : ℝ) + 1 ≤ (⌊2 * Y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      exact ⟨by dsimp only [X]; linarith [div_le_div_of_nonneg_right hm_lo.le hd_pos.le, hx.1],
             by dsimp only [X]; have : 2 * (Y / (d : ℝ)) = 2 * Y / (d : ℝ) := by ring
                rw [this]; exact hx.2.trans (div_le_div_of_nonneg_right hm_hi hd_pos.le)⟩
    have hdisj : Set.PairwiseDisjoint (I : Set ℕ)
        (fun m => Set.Ioc ((m : ℝ) / (d : ℝ)) (((m : ℝ) + 1) / (d : ℝ))) := by
      intro m₁ _ m₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
        have := div_le_div_of_nonneg_right hle hd_pos.le
        linarith [hx1.2, hx2.1]
      · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hlt
        have := div_le_div_of_nonneg_right hle hd_pos.le
        linarith [hx2.2, hx1.1]
    rw [← MeasureTheory.integral_biUnion_finset I (fun m _ => measurableSet_Ioc) hdisj
        (fun m hm => hg_int.mono_set (hsub_all m hm))]
    refine setIntegral_mono_set hg_int (ae_of_all _ hg_nn) ?_
    exact Filter.Eventually.of_forall fun x hx => by
      rcases Set.mem_iUnion₂.mp hx with ⟨m, hm, hxm⟩
      exact hsub_all m hm hxm
  have hcard_I : (I.card : ℝ) ≤ Y + 1 := by
    have hsub : I.card ≤ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card := Finset.card_le_card (fun m hm => by
      simp only [I, Finset.mem_Ioc] at hm ⊢; omega)
    have h2 : ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) ≤ Y + 1 := by
      rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
      linarith [Nat.floor_le (show 0 ≤ 2 * Y by linarith), Nat.lt_floor_add_one Y]
    exact (Nat.cast_le.mpr hsub).trans h2
  have hsum_I : (1 / (d : ℝ)) * ∑ m ∈ I, g ((m : ℝ) / (d : ℝ)) ≤
      (∫ x in Set.Icc X (2 * X), g x) + (1 / (d : ℝ)) * (Y + 1) * (2 / L') := by
    rw [Finset.mul_sum]
    calc ∑ m ∈ I, (1 / (d : ℝ)) * g ((m : ℝ) / (d : ℝ))
        ≤ ∑ m ∈ I, ((∫ x in Set.Ioc ((m : ℝ) / (d : ℝ)) (((m : ℝ) + 1) / (d : ℝ)), g x) +
            (1 / (d : ℝ)) * (2 / L')) := Finset.sum_le_sum hstep
      _ = (∑ m ∈ I, ∫ x in Set.Ioc ((m : ℝ) / (d : ℝ)) (((m : ℝ) + 1) / (d : ℝ)), g x) +
            (I.card : ℝ) * ((1 / (d : ℝ)) * (2 / L')) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∫ x in Set.Icc X (2 * X), g x) + (Y + 1) * ((1 / (d : ℝ)) * (2 / L')) := by
          gcongr
      _ = _ := by ring
  have hCS : (1 / X) * ∫ x in Set.Icc X (2 * X), g x ≤
      Real.sqrt ((1 / X) * ∫ x in Set.Icc X (2 * X), (g x) ^ 2) := by
    have hL1_nn : 0 ≤ (1 / X) * ∫ x in Set.Icc X (2 * X), g x :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun x _ => hg_nn x)
    rw [← Real.sqrt_sq hL1_nn]
    refine Real.sqrt_le_sqrt ?_
    have hcs_raw : (∫ x in Set.Icc X (2 * X), g x) ^ 2 ≤
        (∫ x in Set.Icc X (2 * X), (g x) ^ 2) * X := by
      have h0 : ∀ c : ℝ, 0 ≤ ∫ x in Set.Icc X (2 * X), (g x - c) ^ 2 := fun c =>
        setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
      have hexp : ∀ c : ℝ, ∫ x in Set.Icc X (2 * X), (g x - c) ^ 2 =
          (∫ x in Set.Icc X (2 * X), (g x) ^ 2) - 2 * c * (∫ x in Set.Icc X (2 * X), g x) +
            c ^ 2 * X := fun c => by
        have hfun : (fun x => (g x - c) ^ 2) = fun x => ((g x) ^ 2 - (2 * c) * g x) + c ^ 2 := by
          ext x; ring
        have hsub_int : IntegrableOn (fun x => (g x) ^ 2 - (2 * c) * g x) (Set.Icc X (2 * X)) volume :=
          hg2_int.sub (hg_int.const_mul (2 * c))
        rw [hfun, integral_add hsub_int (integrableOn_const (hs := measure_Icc_lt_top.ne)),
          integral_sub hg2_int (hg_int.const_mul (2 * c)), integral_const_mul, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring
      have hmin := h0 ((∫ x in Set.Icc X (2 * X), g x) / X)
      rw [hexp] at hmin
      have hsimp : (∫ x in Set.Icc X (2 * X), (g x) ^ 2) -
          2 * ((∫ x in Set.Icc X (2 * X), g x) / X) * (∫ x in Set.Icc X (2 * X), g x) +
          ((∫ x in Set.Icc X (2 * X), g x) / X) ^ 2 * X =
          (∫ x in Set.Icc X (2 * X), (g x) ^ 2) - (∫ x in Set.Icc X (2 * X), g x) ^ 2 / X := by
        field_simp [hX_pos.ne']; ring
      rw [hsimp] at hmin
      exact (div_le_iff₀ hX_pos).mp (by linarith)
    calc ((1 / X) * ∫ x in Set.Icc X (2 * X), g x) ^ 2
        = (1 / X ^ 2) * (∫ x in Set.Icc X (2 * X), g x) ^ 2 := by ring
      _ ≤ (1 / X ^ 2) * ((∫ x in Set.Icc X (2 * X), (g x) ^ 2) * X) :=
          mul_le_mul_of_nonneg_left hcs_raw (by positivity)
      _ = (1 / X) * ∫ x in Set.Icc X (2 * X), (g x) ^ 2 := by field_simp [hX_pos.ne']
  have hI_div : (1 / Y) * ∑ m ∈ I, g ((m : ℝ) / (d : ℝ)) ≤
      (1 / X) * (∫ x in Set.Icc X (2 * X), g x) + ((Y + 1) / Y) * (2 / L') := by
    have hmul := mul_le_mul_of_nonneg_left hsum_I (show 0 ≤ (d : ℝ) / Y by positivity)
    have hL : ((d : ℝ) / Y) * ((1 / (d : ℝ)) * ∑ m ∈ I, g ((m : ℝ) / (d : ℝ))) =
        (1 / Y) * ∑ m ∈ I, g ((m : ℝ) / (d : ℝ)) := by field_simp [hY_pos.ne', hd_pos.ne']
    have hR : ((d : ℝ) / Y) * ((∫ x in Set.Icc X (2 * X), g x) + (1 / (d : ℝ)) * (Y + 1) * (2 / L')) =
        (1 / X) * (∫ x in Set.Icc X (2 * X), g x) + ((Y + 1) / Y) * (2 / L') := by
      dsimp only [X]; field_simp [hY_pos.ne', hd_pos.ne', hL'_pos.ne']
    linarith
  have hYY : (Y + 1) / Y ≤ 2 := (div_le_iff₀ hY_pos).mpr (by linarith only [hY_ge16])
  have hbd_last : g ((⌊2 * Y⌋₊ : ℝ) / (d : ℝ)) ≤ 2 := hg_le _ (by positivity)
  rw [hsplit, mul_add]
  have hlast_div : (1 / Y) * g ((⌊2 * Y⌋₊ : ℝ) / (d : ℝ)) ≤ 4 / Y := by
    calc (1 / Y) * g ((⌊2 * Y⌋₊ : ℝ) / (d : ℝ)) ≤ (1 / Y) * 2 := mul_le_mul_of_nonneg_left hbd_last (by positivity)
      _ ≤ 4 / Y := by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by norm_num) hY_pos.le
  have hL'_term : ((Y + 1) / Y) * (2 / L') ≤ 4 / L' := by
    calc ((Y + 1) / Y) * (2 / L') ≤ 2 * (2 / L') := mul_le_mul_of_nonneg_right hYY (by positivity)
      _ = 4 / L' := by ring
  linarith

/-- Non-vacuity witness for `T3D_MatomakiRadziwillPart2`. -/
example : ‖∑ _m ∈ Finset.Ioc ⌊(10 : ℝ)⌋₊ ⌊(10 : ℝ) + 5⌋₊, (1 : ℂ) -
    ∑ _m ∈ Finset.Ioc ⌊(10.5 : ℝ)⌋₊ ⌊(10.5 : ℝ) + 5⌋₊, (1 : ℂ)‖ ≤ 2 :=
  short_sum_shift_lip (fun _ => 1) (fun _ => by simp) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end HardGapBarrier1.ShellLowerBound
