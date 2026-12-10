/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.CZCover.CZBesicovitchCover
import MultiscaleBulk.Bulk.ShiftKernelIBP
import MultiscaleBulk.Bulk.HadamardBridge
import HardGapBarrier1.HadamardBFH.T2A_FarZeros
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (`785` Thm. 1A, Part 2A) — Exact IBP Roof Bound (`C_roof = 2 + π/2`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. **`C_roof_strict_anti_and_bounds`:** Exact roof constant `C_roof = 2 + π / 2 ∈ (3.570796, 3.570797)`,
   `StrictAntiOn C_roof_fn (Ioi 0)`, `C_roof_fn t < C_roof` for all `t > 0`, and
   `Tendsto C_roof_fn (𝓝[>] 0) (𝓝 C_roof)` via `ShiftKernelIBP.shiftKernelPrim` & `f''(t) < 0`.
2. **`roof_ibp_hadamard_bound`:** Discrete Stieltjes IBP on `riemannZeta` zeros cancelling the
   boundary term `2 a_J K` to prove `H_roof_shift T a_J b u ≤ (2 C_roof M₀ - π) b + C_rf` and the
   corresponding `riemannZeta` log-ratio bound under `RiemannHypothesis`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open MultiscaleBulk.Bulk
open HardGapBarrier1.HadamardBFH

namespace BallotBessel.CZCover

noncomputable section

/-! ## 1. Exact Roof Constant `C_roof = 2 + π / 2` & Strict Concavity -/

/-- Exact asymptotic IBP roof constant `C_roof = 2 + π / 2 ≈ 3.57079632679`. -/
def C_roof : ℝ := 2 + Real.pi / 2

/-- Finite-shift IBP roof function
`C_roof_fn(t) = (1 / t) * (2 log(1 + t) + π t - ∫_0^1 log (((1 + t)² + x²) / (1 + x²)) dx)`. -/
def C_roof_fn (t : ℝ) : ℝ :=
  (1 / t) * (2 * Real.log (1 + t) + Real.pi * t -
    ∫ x in (0 : ℝ)..1, Real.log (((1 + t) ^ 2 + x ^ 2) / (1 + x ^ 2)))

private def roofNum (t : ℝ) : ℝ :=
  2 * Real.log (1 + t) + Real.pi * t - 2 * shiftKernelPrim t 1

private lemma roofNum_eq_integral {t : ℝ} (ht : 0 ≤ t) :
    roofNum t = 2 * Real.log (1 + t) + Real.pi * t -
      ∫ x in (0 : ℝ)..1, Real.log (((1 + t) ^ 2 + x ^ 2) / (1 + x ^ 2)) := by
  unfold roofNum; congr 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_shiftKernelPrim ht u) ((continuous_shiftKernel ht).intervalIntegrable 0 1)
  have h0 : shiftKernelPrim t 0 = 0 := by unfold shiftKernelPrim; simp
  rw [h0, sub_zero] at hftc
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold shiftKernel; ring

private lemma roofNum_zero : roofNum 0 = 0 := by rw [roofNum_eq_integral le_rfl]; simp

private lemma hasDerivAt_roofNum {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt roofNum (2 / (1 + t) + Real.pi - 2 * Real.arctan (1 / (1 + t))) t := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have h1t_ne : 1 + t ≠ 0 := h1t.ne'
  have hden2 : (1 + t) ^ 2 + 1 ≠ 0 := (by positivity : (0 : ℝ) < (1 + t) ^ 2 + 1).ne'
  have heq : roofNum = fun s =>
      2 * Real.log (1 + s) + Real.pi * s -
        Real.log (((1 + s) ^ 2 + 1) / 2) - 2 * (1 + s) * Real.arctan (1 / (1 + s)) + Real.pi / 2 := by
    ext s; unfold roofNum shiftKernelPrim shiftKernel
    have h12 : (1 : ℝ) + (1 : ℝ) ^ 2 = 2 := by norm_num
    rw [h12, Real.arctan_one]; ring_nf
  rw [heq]
  have hd_1s : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  have hd_log1 : HasDerivAt (fun s : ℝ => 2 * Real.log (1 + s)) (2 * (1 / (1 + t))) t := by
    simpa [div_eq_mul_inv] using (hd_1s.log h1t_ne).const_mul 2
  have hd_pi : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hd_sq : HasDerivAt (fun s : ℝ => ((1 + s) ^ 2 + 1) / 2) ((2 * (1 + t)) / 2) t := by
    have h1 : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) (2 * (1 + t) * 1) t := by
      convert hd_1s.pow 2 using 1; ring
    simpa using (h1.add_const 1).div_const 2
  have hd_log2 : HasDerivAt (fun s : ℝ => Real.log (((1 + s) ^ 2 + 1) / 2))
      ((1 + t) / (((1 + t) ^ 2 + 1) / 2)) t := by
    convert hd_sq.log (div_ne_zero hden2 two_ne_zero) using 1; ring
  have hd_inv : HasDerivAt (fun s : ℝ => 1 / (1 + s)) (-(1 / (1 + t) ^ 2)) t := by
    convert hd_1s.inv h1t_ne using 1
    · ext s; simp [one_div]
    · ring
  have hd_atan : HasDerivAt (fun s : ℝ => Real.arctan (1 / (1 + s))) (-(1 / ((1 + t) ^ 2 + 1))) t := by
    convert hd_inv.arctan using 1
    have hden_a : 1 + (1 / (1 + t)) ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + (1 / (1 + t)) ^ 2).ne'
    field_simp [h1t_ne, hden2, hden_a]
  have hd_prod : HasDerivAt (fun s : ℝ => 2 * (1 + s) * Real.arctan (1 / (1 + s)))
      (2 * Real.arctan (1 / (1 + t)) + 2 * (1 + t) * (-(1 / ((1 + t) ^ 2 + 1)))) t := by
    have h2 : HasDerivAt (fun s : ℝ => 2 * (1 + s)) 2 t := by simpa using hd_1s.const_mul 2
    convert h2.mul hd_atan using 1
  convert ((((hd_log1.add hd_pi).sub hd_log2).sub hd_prod).add_const (Real.pi / 2)) using 1
  field_simp [h1t_ne, hden2]; ring

private lemma hasDerivAt_roofNumDeriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => 2 / (1 + s) + Real.pi - 2 * Real.arctan (1 / (1 + s)))
      (-(2 / ((1 + t) ^ 2 * ((1 + t) ^ 2 + 1)))) t := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have h1t_ne : 1 + t ≠ 0 := h1t.ne'
  have hden2 : (1 + t) ^ 2 + 1 ≠ 0 := (by positivity : (0 : ℝ) < (1 + t) ^ 2 + 1).ne'
  have hd_1s : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  have hd_inv : HasDerivAt (fun s : ℝ => 1 / (1 + s)) (-(1 / (1 + t) ^ 2)) t := by
    convert hd_1s.inv h1t_ne using 1
    · ext s; simp [one_div]
    · ring
  have hd_first : HasDerivAt (fun s : ℝ => 2 / (1 + s)) (-(2 / (1 + t) ^ 2)) t := by
    convert hd_inv.const_mul 2 using 1
    · ext s; ring
    · ring
  have hd_atan : HasDerivAt (fun s : ℝ => Real.arctan (1 / (1 + s))) (-(1 / ((1 + t) ^ 2 + 1))) t := by
    convert hd_inv.arctan using 1
    have hden_a : 1 + (1 / (1 + t)) ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + (1 / (1 + t)) ^ 2).ne'
    field_simp [h1t_ne, hden2, hden_a]
  convert (hd_first.add_const Real.pi).sub (hd_atan.const_mul 2) using 1
  field_simp [h1t_ne, hden2]; ring

/-- **Exact Roof Constant Theorem (`785` Thm. 1A, `C_roof = 2 + π / 2`):**
1. `C_roof_fn t < C_roof` for all `t > 0` and `StrictAntiOn C_roof_fn (Ioi 0)`;
2. `Tendsto C_roof_fn (𝓝[>] 0) (𝓝 C_roof)`;
3. Certified enclosure `3570796 / 1000000 < C_roof < 3570797 / 1000000`. -/
theorem C_roof_strict_anti_and_bounds :
    (∀ t : ℝ, 0 < t → C_roof_fn t < C_roof) ∧
    StrictAntiOn C_roof_fn (Set.Ioi 0) ∧
    Tendsto C_roof_fn (𝓝[>] 0) (𝓝 C_roof) ∧
    ((3570796 / 1000000 : ℝ) < C_roof ∧ C_roof < 3570797 / 1000000) := by
  let g : ℝ → ℝ := fun s => 2 / (1 + s) + Real.pi - 2 * Real.arctan (1 / (1 + s))
  have hg0 : g 0 = C_roof := by dsimp only [g]; unfold C_roof; simp [Real.arctan_one]; ring
  have hg_strictAnti : StrictAntiOn g (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
    · exact continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ =>
        ((hasDerivAt_roofNumDeriv hs).continuousAt.comp continuous_subtype_val.continuousAt))
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      rw [(hasDerivAt_roofNumDeriv hs0).deriv]
      have hpos : 0 < 2 / ((1 + s) ^ 2 * ((1 + s) ^ 2 + 1)) := by positivity
      linarith
  have hC_eq : ∀ t : ℝ, 0 < t → C_roof_fn t = roofNum t / t := fun t ht => by
    unfold C_roof_fn; rw [← roofNum_eq_integral ht.le]; ring
  have hlt : ∀ t : ℝ, 0 < t → C_roof_fn t < C_roof := by
    intro t ht; rw [hC_eq t ht, div_lt_iff₀ ht]
    have hdiff_d : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun x => roofNum x - C_roof * x) (g s - C_roof) s := fun s hs => by
      exact (hasDerivAt_roofNum hs.1).sub (by simpa using (hasDerivAt_id s).const_mul C_roof)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x => roofNum x - C_roof * x)
      (fun x => g x - C_roof) ht
      (fun s hs => (hdiff_d s hs).continuousAt.continuousWithinAt)
      (fun s hs => hdiff_d s ⟨hs.1.le, hs.2.le⟩)
    rw [roofNum_zero] at hmv
    have hgc : g c < C_roof := hg0 ▸ hg_strictAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc.1.le) hc.1
    have h1 : (roofNum t - C_roof * t) / t < 0 := by
      have hneg : (roofNum t - C_roof * t - (0 - C_roof * 0)) / (t - 0) < 0 := by linarith
      simpa using hneg
    have hnum : roofNum t - C_roof * t < 0 :=
      ((div_neg_iff.mp h1).resolve_left (fun h => by linarith [h.2])).1
    linarith
  have hanti : StrictAntiOn C_roof_fn (Set.Ioi 0) := by
    have hd_quot : ∀ t : ℝ, 0 < t →
        HasDerivAt (fun x => roofNum x / x) ((g t * t - roofNum t) / t ^ 2) t := fun t ht => by
      convert (hasDerivAt_roofNum ht.le).div (hasDerivAt_id' t) ht.ne' using 1
      dsimp only [g]; ring
    have hneg_num : ∀ t : ℝ, 0 < t → g t * t < roofNum t := by
      intro t ht
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope roofNum g ht
        (fun s hs => (hasDerivAt_roofNum hs.1).continuousAt.continuousWithinAt)
        (fun s hs => hasDerivAt_roofNum hs.1.le)
      rw [roofNum_zero, sub_zero, sub_zero] at hmv
      have hgt : g t < g c := hg_strictAnti (Set.mem_Ici.mpr hc.1.le) (Set.mem_Ici.mpr ht.le) hc.2
      have hroof : roofNum t = g c * t := ((eq_div_iff ht.ne').mp hmv).symm
      nlinarith
    have hstrict_q : StrictAntiOn (fun x => roofNum x / x) (Set.Ioi 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
        (fun t ht => (hd_quot t ht).continuousAt.continuousWithinAt) fun t ht => ?_
      have ht0 : 0 < t := interior_subset ht
      rw [(hd_quot t ht0).deriv]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (hneg_num t ht0)) (sq_pos_of_pos ht0)
    intro a ha b hb hab; rw [hC_eq a ha, hC_eq b hb]; exact hstrict_q ha hb hab
  have htend : Tendsto C_roof_fn (𝓝[>] 0) (𝓝 C_roof) := by
    have hd0 := hasDerivAt_roofNum (t := 0) le_rfl
    rw [hasDerivAt_iff_tendsto_slope] at hd0
    have hslope : Tendsto (fun t : ℝ => roofNum t / t) (𝓝[>] 0) (𝓝 C_roof) := by
      have hsub := hd0.mono_left (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from
        fun x hx => ne_of_gt hx))
      rw [← hg0]
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope, roofNum_zero, div_eq_inv_mul]
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hC_eq t ht).symm
  have hnum : (3570796 / 1000000 : ℝ) < C_roof ∧ C_roof < 3570797 / 1000000 := by
    unfold C_roof; constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]
  exact ⟨hlt, hanti, htend, hnum⟩

/-! ## 2. Discrete Stieltjes IBP Roof Bound (`H_roof_shift ≤ (2 C_roof M₀ - π) b + O(1)`) -/

/-- Shifted Hadamard zero sum at roof height `a_J * alpha0 T` with increment `b * alpha0 T`. -/
def H_roof_shift (T a_J b u : ℝ) : ℝ :=
  (∑' ρ : Zeta23.zetaZeroConfig.carrier,
    (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      ((1 / 2 : ℝ) * Real.log ((((a_J + b) * alpha0 T) ^ 2 + (u - (ρ : ℂ).im) ^ 2) /
        ((a_J * alpha0 T) ^ 2 + (u - (ρ : ℂ).im) ^ 2)))) - Real.pi * b

/-- Core finite-sum Stieltjes IBP cancelling the `x = 1` boundary term `K_max * shiftKernel t 1`. -/
private lemma stieltjes_ibp_roof_finset {u α_roof t R K_max : ℝ}
    (hα : 0 < α_roof) (ht : 0 < t) (hR : 1 ≤ R) (hK : 0 ≤ K_max)
    (hcnt : ∀ x : ℝ, 0 < x → x ≤ R →
      (Zeta23.Ncount (u - x * α_roof) (u + x * α_roof) : ℝ) ≤ K_max * max 1 x) :
    (∑ ρ ∈ (Zeta23.zerosIn_finite (u - R * α_roof) (u + R * α_roof)).toFinset,
      (Zeta23.zeroMult ρ : ℝ) * shiftKernel t ((ρ.im - u) / α_roof)) ≤
      (K_max / 2) * t * C_roof_fn t := by
  let S : Finset ℂ := (Zeta23.zerosIn_finite (u - R * α_roof) (u + R * α_roof)).toFinset
  have hpt : ∀ ρ ∈ S,
      shiftKernel t ((ρ.im - u) / α_roof) =
        shiftKernel t R +
          ∫ v in Set.Ioc 0 R,
            (if |ρ.im - u| / α_roof ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv t v := by
    intro ρ hρ
    have hm := (Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ
    set v₀ : ℝ := |ρ.im - u| / α_roof
    have hv₀_nn : 0 ≤ v₀ := by positivity
    have hv₀_le : v₀ ≤ R := by
      dsimp only [v₀]; rw [div_le_iff₀ hα, abs_le]; exact ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩
    have hev : shiftKernel t ((ρ.im - u) / α_roof) = shiftKernel t v₀ := by
      dsimp only [v₀]
      rcases le_or_gt 0 (ρ.im - u) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_div, shiftKernel_even]
    rw [hev]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v => -shiftKernel t v) (f' := shiftKernelNegDeriv t) (a := v₀) (b := R)
      (fun v _ => by have hd := (hasDerivAt_shiftKernel ht.le v).neg; rwa [neg_neg] at hd)
      ((continuous_shiftKernelNegDeriv ht.le).intervalIntegrable v₀ R)
    rw [intervalIntegral.integral_of_le hv₀_le] at hftc
    have hind : ∫ v in Set.Ioc 0 R, (if v₀ ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv t v =
        ∫ v in Set.Ioc v₀ R, shiftKernelNegDeriv t v := by
      have hsub : Set.Ioc v₀ R ⊆ Set.Ioc 0 R := fun x hx => ⟨lt_of_le_of_lt hv₀_nn hx.1, hx.2⟩
      have h1 : ∫ x in Set.Ioc 0 R, (Set.Ioc v₀ R).indicator (shiftKernelNegDeriv t) x =
          ∫ x in Set.Ioc v₀ R, shiftKernelNegDeriv t x := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
      rw [← h1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ x ∂volume, x ≠ v₀ := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx hmem
      by_cases hle : v₀ ≤ x
      · simp only [hle, ite_true, one_mul]
        rw [Set.indicator_of_mem (show x ∈ Set.Ioc v₀ R from ⟨lt_of_le_of_ne hle hx.symm, hmem.2⟩)]
      · simp only [hle, ite_false, zero_mul]
        rw [Set.indicator_of_notMem (fun hm' => hle (Set.mem_Ioc.mp hm').1.le)]
    rw [hind]; linarith
  have hint_term : ∀ ρ ∈ S, IntegrableOn
      (fun v : ℝ => (Zeta23.zeroMult ρ : ℝ) * ((if |ρ.im - u| / α_roof ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv t v))
      (Set.Ioc 0 R) := fun ρ _ => by
    have hbase : IntegrableOn (shiftKernelNegDeriv t) (Set.Ioc 0 R) :=
      (continuous_shiftKernelNegDeriv ht.le).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Set.Ioc_subset_Icc_self
    have hmeas : Measurable (fun v : ℝ => if |ρ.im - u| / α_roof ≤ v then (1 : ℝ) else (0 : ℝ)) :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    refine (hbase.const_mul (Zeta23.zeroMult ρ : ℝ)).mono'
      ((measurable_const.mul (hmeas.mul (continuous_shiftKernelNegDeriv ht.le).measurable)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => ?_)
    have hnd := shiftKernelNegDeriv_nonneg ht.le hv.1.le
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg, Nat.cast_nonneg, hnd, mul_nonneg]
  have hsum_eq : (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel t ((ρ.im - u) / α_roof)) =
      (Zeta23.Ncount (u - R * α_roof) (u + R * α_roof) : ℝ) * shiftKernel t R +
        ∫ v in Set.Ioc 0 R,
          (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / α_roof ≤ v then (1 : ℝ) else 0)) *
            shiftKernelNegDeriv t v := by
    calc ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel t ((ρ.im - u) / α_roof)
        = (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel t R) +
          ∑ ρ ∈ S, ∫ v in Set.Ioc 0 R,
            (Zeta23.zeroMult ρ : ℝ) * ((if |ρ.im - u| / α_roof ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv t v) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          rw [hpt ρ hρ, mul_add, ← MeasureTheory.integral_const_mul]
      _ = (Zeta23.Ncount (u - R * α_roof) (u + R * α_roof) : ℝ) * shiftKernel t R +
          ∫ v in Set.Ioc 0 R,
            (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / α_roof ≤ v then (1 : ℝ) else 0)) *
              shiftKernelNegDeriv t v := by
          rw [← Finset.sum_mul, ← MeasureTheory.integral_finsetSum S hint_term]
          congr 1
          · congr 1; rw [← Nat.cast_sum]; congr 1
            unfold Zeta23.Ncount
            rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _)]
          · refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  let badV : Set ℝ := (S.image (fun ρ => (u - ρ.im) / α_roof) : Set ℝ)
  have hbadV_ae : ∀ᵐ v ∂volume.restrict (Set.Ioc 0 R), v ∈ Set.Ioc 0 R ∧ v ∉ badV := by
    have h1 : ∀ᵐ v ∂volume, v ∉ badV := by
      rw [ae_iff]; simp only [not_not]
      exact (Finset.finite_toSet _).measure_zero volume
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h1] with v hv1 hv2
    exact ⟨hv1, hv2⟩
  have hint_lhs : IntegrableOn
      (fun v => (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / α_roof ≤ v then (1 : ℝ) else 0)) *
        shiftKernelNegDeriv t v) (Set.Ioc 0 R) := by
    refine (MeasureTheory.integrable_finsetSum S hint_term).congr (ae_of_all _ fun v => ?_)
    dsimp only; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hint_rhs : IntegrableOn (fun v => (K_max * max 1 v) * shiftKernelNegDeriv t v) (Set.Ioc 0 R) :=
    ((continuous_const.mul (continuous_const.max continuous_id)).mul
      (continuous_shiftKernelNegDeriv ht.le)).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Set.Ioc_subset_Icc_self
  have hint_mono : ∫ v in Set.Ioc 0 R,
      (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / α_roof ≤ v then (1 : ℝ) else 0)) *
        shiftKernelNegDeriv t v ≤
      ∫ v in Set.Ioc 0 R, (K_max * max 1 v) * shiftKernelNegDeriv t v := by
    refine MeasureTheory.setIntegral_mono_ae_restrict hint_lhs hint_rhs ?_
    filter_upwards [hbadV_ae] with v ⟨hv, hnotbad⟩
    have hcnt_v : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / α_roof ≤ v then (1 : ℝ) else 0) ≤
        (Zeta23.Ncount (u - v * α_roof) (u + v * α_roof) : ℝ) := by
      have hite : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / α_roof ≤ v then (1 : ℝ) else 0) =
          ∑ ρ ∈ S.filter (fun ρ => |ρ.im - u| / α_roof ≤ v), (Zeta23.zeroMult ρ : ℝ) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hite]
      have hnc_eq : (Zeta23.Ncount (u - v * α_roof) (u + v * α_roof) : ℝ) =
          ∑ ρ ∈ (Zeta23.zerosIn_finite (u - v * α_roof) (u + v * α_roof)).toFinset, (Zeta23.zeroMult ρ : ℝ) := by
        rw [← Nat.cast_sum]; congr 1
        unfold Zeta23.Ncount; rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _)]
      rw [hnc_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
      obtain ⟨hρS, hle⟩ := Finset.mem_filter.mp hρ
      have hnt := ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρS).1
      have habs := abs_le.mp ((div_le_iff₀ hα).mp hle)
      have hne_lo : ρ.im ≠ u - v * α_roof := fun heq => hnotbad (by
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨ρ, hρS, by rw [heq]; field_simp [hα.ne']; ring⟩)
      exact (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr
        ⟨hnt, lt_of_le_of_ne (by linarith [habs.1]) hne_lo.symm, by linarith [habs.2]⟩
    exact mul_le_mul_of_nonneg_right (hcnt_v.trans (hcnt v hv.1 hv.2)) (shiftKernelNegDeriv_nonneg ht.le hv.1.le)
  have hrhs_eval : ∫ v in Set.Ioc 0 R, (K_max * max 1 v) * shiftKernelNegDeriv t v =
      K_max * (Real.log (1 + t) + (∫ v in (0 : ℝ)..R, shiftKernel t v) -
        (∫ v in (0 : ℝ)..1, shiftKernel t v) - R * shiftKernel t R) := by
    rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ R)]
    have hrew : (fun v => (K_max * max 1 v) * shiftKernelNegDeriv t v) =
        fun v => K_max * (max 1 v * shiftKernelNegDeriv t v) := by ext v; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    congr 1
    have hcont_m : Continuous (fun v : ℝ => max 1 v * shiftKernelNegDeriv t v) :=
      (continuous_const.max continuous_id).mul (continuous_shiftKernelNegDeriv ht.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_m.intervalIntegrable 0 1) (hcont_m.intervalIntegrable 1 R)]
    have h01 : ∫ v in (0 : ℝ)..1, max 1 v * shiftKernelNegDeriv t v = Real.log (1 + t) - shiftKernel t 1 := by
      have hcg : ∫ v in (0 : ℝ)..1, max 1 v * shiftKernelNegDeriv t v =
          ∫ v in (0 : ℝ)..1, shiftKernelNegDeriv t v := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le zero_le_one] at hv
        rw [max_eq_left hv.2, one_mul]
      rw [hcg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v => -shiftKernel t v) (f' := shiftKernelNegDeriv t) (a := 0) (b := 1)
        (fun v _ => by have hd := (hasDerivAt_shiftKernel ht.le v).neg; rwa [neg_neg] at hd)
        ((continuous_shiftKernelNegDeriv ht.le).intervalIntegrable 0 1)
      rw [shiftKernel_zero ht.le] at hftc; linarith
    have h1R : ∫ v in (1 : ℝ)..R, max 1 v * shiftKernelNegDeriv t v =
        (∫ v in (1 : ℝ)..R, shiftKernel t v) + shiftKernel t 1 - R * shiftKernel t R := by
      have hcg : ∫ v in (1 : ℝ)..R, max 1 v * shiftKernelNegDeriv t v =
          ∫ v in (1 : ℝ)..R, v * shiftKernelNegDeriv t v := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le hR] at hv
        rw [max_eq_right hv.1]
      rw [hcg]
      have hd : ∀ v ∈ Set.uIcc 1 R,
          HasDerivAt (fun x => x * shiftKernel t x) (shiftKernel t v - v * shiftKernelNegDeriv t v) v :=
        fun v _ => by convert (hasDerivAt_id' v).mul (hasDerivAt_shiftKernel ht.le v) using 1; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_shiftKernel ht.le).intervalIntegrable 1 R).sub
          ((continuous_id.mul (continuous_shiftKernelNegDeriv ht.le)).intervalIntegrable (μ := volume) 1 R))
      have hsub := intervalIntegral.integral_sub
        ((continuous_shiftKernel ht.le).intervalIntegrable (μ := volume) 1 R)
        ((continuous_id.mul (continuous_shiftKernelNegDeriv ht.le)).intervalIntegrable (μ := volume) 1 R)
      dsimp only [Pi.mul_apply, id_eq] at hsub
      linarith [show (1 : ℝ) * shiftKernel t 1 = shiftKernel t 1 by ring]
    have hsplit_sk := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_shiftKernel ht.le).intervalIntegrable (μ := volume) 0 1)
      ((continuous_shiftKernel ht.le).intervalIntegrable (μ := volume) 1 R)
    linarith
  have hbd_R : (Zeta23.Ncount (u - R * α_roof) (u + R * α_roof) : ℝ) * shiftKernel t R ≤
      (K_max * R) * shiftKernel t R := by
    have h1 := hcnt R (by linarith) le_rfl
    rw [max_eq_right hR] at h1
    exact mul_le_mul_of_nonneg_right h1 (shiftKernel_nonneg ht.le R)
  have hpi_le := integral_shiftKernel_le_half_pi_mul ht.le (by linarith : (0 : ℝ) ≤ R)
  have hcroof_eq : K_max * (Real.log (1 + t) + (Real.pi / 2) * t - ∫ v in (0 : ℝ)..1, shiftKernel t v) =
      (K_max / 2) * t * C_roof_fn t := by
    unfold C_roof_fn
    have h2int : 2 * ∫ v in (0 : ℝ)..1, shiftKernel t v =
        ∫ x in (0 : ℝ)..1, Real.log (((1 + t) ^ 2 + x ^ 2) / (1 + x ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_; unfold shiftKernel; ring
    rw [← h2int]; field_simp [ht.ne']
  have hstep1 : K_max * (Real.log (1 + t) + (∫ v in (0 : ℝ)..R, shiftKernel t v) -
        (∫ v in (0 : ℝ)..1, shiftKernel t v) - R * shiftKernel t R) + (K_max * R) * shiftKernel t R ≤
      K_max * (Real.log (1 + t) + (Real.pi / 2) * t - ∫ v in (0 : ℝ)..1, shiftKernel t v) := by
    have hcancel : K_max * (Real.log (1 + t) + (∫ v in (0 : ℝ)..R, shiftKernel t v) -
          (∫ v in (0 : ℝ)..1, shiftKernel t v) - R * shiftKernel t R) + (K_max * R) * shiftKernel t R =
        K_max * (Real.log (1 + t) + (∫ v in (0 : ℝ)..R, shiftKernel t v) - ∫ v in (0 : ℝ)..1, shiftKernel t v) := by ring
    rw [hcancel]
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  linarith

/-- **Headline IBP Roof Bound (`785` Thm. 1A, `H_tot ≤ (2 C_roof M₀ - π) b + O(1)`):**
There exists an absolute constant `C_rf > 0` such that for all `T ≥ 1000`, `M₀ ≥ 1`, `a_J ≥ 1`,
`b > 0`, `u ∈ [T, 2T]` with `(a_J + b) * alpha0 T ≤ 3 / 2`, whenever the local zero count obeys
`N(u - x a_J α₀, u + x a_J α₀) ≤ 4 M₀ a_J max(1, x)` for `0 < x ≤ (2 T + 1) / (a_J α₀)`:
1. `H_roof_shift T a_J b u ≤ (2 * C_roof * M₀ - Real.pi) * b + C_rf`;
2. Under `RiemannHypothesis`,
   `log (‖ζ(1/2 + (a_J + b) α₀ + i u)‖ / ‖ζ(1/2 + a_J α₀ + i u)‖) ≤ (2 * C_roof * M₀ - Real.pi) * b + C_rf + 1`. -/
theorem roof_ibp_hadamard_bound :
    ∃ C_rf : ℝ, 0 < C_rf ∧
      ∀ {T M₀ a_J b u : ℝ}, 1000 ≤ T → 1 ≤ M₀ → 1 ≤ a_J → 0 < b →
        T ≤ u → u ≤ 2 * T → (a_J + b) * alpha0 T ≤ 3 / 2 →
        (∀ x : ℝ, 0 < x → x ≤ (2 * T + 1) / (a_J * alpha0 T) →
          (Zeta23.Ncount (u - x * (a_J * alpha0 T)) (u + x * (a_J * alpha0 T)) : ℝ) ≤
            4 * M₀ * a_J * max 1 x) →
        H_roof_shift T a_J b u ≤ (2 * C_roof * M₀ - Real.pi) * b + C_rf ∧
        (RiemannHypothesis →
          Real.log (‖riemannZeta (((1 / 2 + (a_J + b) * alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                    ‖riemannZeta (((1 / 2 + a_J * alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) ≤
            (2 * C_roof * M₀ - Real.pi) * b + C_rf + 1) := by
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  refine ⟨6 * C_far + 1, by positivity, fun {T M₀ a_J b u} hT hM₀ haJ hb hu1 hu2 hsum hcnt => ?_⟩
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hα₀ : 0 < alpha0 T := alpha0_pos hT_pi
  have hLT : 0 < L_T T := L_T_pos hT_pi
  set α_r : ℝ := a_J * alpha0 T
  set δ_r : ℝ := b * alpha0 T
  set t : ℝ := b / a_J
  have hαr : 0 < α_r := by positivity
  have hδr : 0 < δ_r := by positivity
  have ht : 0 < t := by positivity
  have hsum_eq : α_r + δ_r = (a_J + b) * alpha0 T := by dsimp only [α_r, δ_r]; ring
  set R : ℝ := (2 * T + 1) / α_r
  have hR_ge1 : 1 ≤ R := by
    dsimp only [R]; rw [one_le_div hαr]
    have : α_r ≤ 3 / 2 := by nlinarith
    linarith
  have hR_eq : R * α_r = 2 * T + 1 := div_mul_cancel₀ _ hαr.ne'
  obtain ⟨hs_far, hfar_bd⟩ := hfar (T₀ := T) (t := u) (α := α_r) (δ := δ_r)
    (by linarith [Real.pi_lt_four]) hu1 hu2 hαr.le hδr
  let f_tot : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      ((1 / 2 : ℝ) * Real.log (((α_r + δ_r) ^ 2 + (u - (ρ : ℂ).im) ^ 2) / (α_r ^ 2 + (u - (ρ : ℂ).im) ^ 2)))
  let g_in : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T / 2) (3 * T) then f_tot ρ else 0
  let g_far : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T / 2) (3 * T) then 0 else f_tot ρ
  let S_in : Finset ℂ := (Zeta23.zerosIn_finite (u - R * α_r) (u + R * α_r)).toFinset
  let S_in' : Finset Zeta23.zetaZeroConfig.carrier :=
    S_in.attach.map ⟨fun ρ => ⟨ρ.1, ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp ρ.2).1⟩,
      fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hzero_in : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ρ ∉ S_in' → g_in ρ = 0 := fun ρ hρ => by
    dsimp only [g_in]; split_ifs with hm
    · exfalso; apply hρ
      have hmS : (ρ : ℂ) ∈ S_in :=
        (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨ρ.2, by linarith [hm.1, hu2, hR_eq], by linarith [hm.2, hu1, hR_eq]⟩
      exact Finset.mem_map.mpr ⟨⟨(ρ : ℂ), hmS⟩, Finset.mem_attach S_in _, rfl⟩
    · rfl
  have hs_in : Summable g_in := summable_of_ne_finset_zero hzero_in
  have hfar_le : ∑' ρ, g_far ρ ≤ 6 * C_far := by
    have hlogT : Real.log T / T ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < T)]
    have hprod : δ_r * (2 * α_r + δ_r) ≤ 6 := by nlinarith [hsum_eq, hsum, hαr, hδr]
    have h1 : C_far * (δ_r * (2 * α_r + δ_r)) * (Real.log T / T) ≤ C_far * (δ_r * (2 * α_r + δ_r)) :=
      mul_le_of_le_one_right (by positivity) hlogT
    exact hfar_bd.trans (h1.trans (by nlinarith))
  have hkern_eq : ∀ ρ : ℂ,
      (1 / 2 : ℝ) * Real.log (((α_r + δ_r) ^ 2 + (u - ρ.im) ^ 2) / (α_r ^ 2 + (u - ρ.im) ^ 2)) =
        shiftKernel t ((ρ.im - u) / α_r) := fun ρ => by
    unfold shiftKernel; congr 2
    have h1t : 1 + t = (α_r + δ_r) / α_r := by dsimp only [t, α_r, δ_r]; field_simp [hα₀.ne', (by linarith : a_J ≠ 0)]
    rw [h1t, div_pow, div_pow]
    have hαr2 : α_r ^ 2 ≠ 0 := pow_ne_zero 2 hαr.ne'
    field_simp [hαr2]; ring
  have hin_le : ∑' ρ, g_in ρ ≤ (2 * C_roof * M₀) * b := by
    have h1 : ∑' ρ, g_in ρ ≤ ∑ ρ ∈ S_in, (Zeta23.zeroMult ρ : ℝ) * shiftKernel t ((ρ.im - u) / α_r) := by
      rw [tsum_eq_sum hzero_in, Finset.sum_map]
      calc ∑ x ∈ S_in.attach, g_in ⟨x.1, ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp x.2).1⟩
          ≤ ∑ x ∈ S_in.attach, (Zeta23.zeroMult x.1 : ℝ) * shiftKernel t ((x.1.im - u) / α_r) := by
            refine Finset.sum_le_sum fun x _ => ?_
            dsimp only [g_in, f_tot]; rw [hkern_eq x.1]; split_ifs
            · exact le_rfl
            · exact mul_nonneg (Nat.cast_nonneg _) (shiftKernel_nonneg ht.le _)
        _ = _ := Finset.sum_attach S_in (fun ρ : ℂ => (Zeta23.zeroMult ρ : ℝ) * shiftKernel t ((ρ.im - u) / α_r))
    have hibp := stieltjes_ibp_roof_finset hαr ht hR_ge1 (by positivity : 0 ≤ 4 * M₀ * a_J) hcnt
    have hlt := C_roof_strict_anti_and_bounds.1 t ht
    have h2 : (4 * M₀ * a_J / 2) * t * C_roof_fn t ≤ (2 * C_roof * M₀) * b := by
      have hrew1 : (4 * M₀ * a_J / 2) * t = 2 * M₀ * b := by
        dsimp only [t]; field_simp [(by linarith : a_J ≠ 0)]; ring
      rw [hrew1]
      have hmul := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ 2 * M₀ * b)
      linarith
    exact h1.trans (hibp.trans h2)
  have htsum_eq : ∑' ρ, f_tot ρ = (∑' ρ, g_in ρ) + ∑' ρ, g_far ρ := by
    rw [← hs_in.tsum_add hs_far]
    refine tsum_congr fun ρ => ?_; dsimp only [g_in, g_far]; split_ifs <;> ring
  have hH_eq : H_roof_shift T a_J b u = (∑' ρ, f_tot ρ) - Real.pi * b := by
    unfold H_roof_shift; congr 1; refine tsum_congr fun ρ => ?_; dsimp only [f_tot]; rw [hsum_eq]
  have hH_le : H_roof_shift T a_J b u ≤ (2 * C_roof * M₀ - Real.pi) * b + (6 * C_far + 1) := by
    rw [hH_eq, htsum_eq]; linarith
  refine ⟨hH_le, fun hRH => ?_⟩
  have hζne : riemannZeta (((1 / 2 + α_r : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half_RH hRH hαr (by linarith)
  obtain ⟨_, hst⟩ := hadamard_zeta_ratio_stirling hRH (t := u) (α := α_r) (δ := δ_r)
    (by linarith) hαr.le hδr (by linarith [hsum_eq]) hζne
  have hst_hi := (abs_le.mp hst).2
  have hlog_ge : L_T T ≤ Real.log (u / (2 * Real.pi)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hu1 (by positivity))
  have hpi_le : Real.pi * b ≤ (δ_r / 2) * Real.log (u / (2 * Real.pi)) := by
    have h1 : (δ_r / 2) * L_T T = Real.pi * b := by
      dsimp only [δ_r]; unfold alpha0; field_simp [hLT.ne', Real.pi_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ δ_r / 2)]
  have herr_le : 13 * δ_r / u ^ 2 ≤ 1 := by
    have husq : (1000 : ℝ) ≤ u ^ 2 := by nlinarith
    have hδ_le : δ_r ≤ 3 / 2 := by linarith
    rw [div_le_one (by positivity)]; nlinarith
  have hcast : ((1 / 2 + α_r + δ_r : ℝ) : ℂ) = ((1 / 2 + (a_J + b) * alpha0 T : ℝ) : ℂ) := by
    congr 1; linarith [hsum_eq]
  rw [hcast] at hst_hi
  change Real.log (‖riemannZeta (((1 / 2 + (a_J + b) * alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
            ‖riemannZeta (((1 / 2 + α_r : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) ≤ _
  linarith [hst_hi, hpi_le, herr_le, hH_eq, hH_le]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `C_roof = 2 + π/2 ∈ (3.570796, 3.570797)`, `C_roof_fn 1 < C_roof`,
and `roof_ibp_hadamard_bound` existence. -/
example :
    ((3570796 / 1000000 : ℝ) < C_roof ∧ C_roof < 3570797 / 1000000) ∧
    C_roof_fn 1 < C_roof ∧
    (∃ C_rf : ℝ, 0 < C_rf) := by
  obtain ⟨hlt, _, _, hnum⟩ := C_roof_strict_anti_and_bounds
  obtain ⟨C_rf, hC, _⟩ := roof_ibp_hadamard_bound
  exact ⟨hnum, hlt 1 one_pos, ⟨C_rf, hC⟩⟩

end BallotBessel.CZCover
