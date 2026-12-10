/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.CCMZeroSums

/-!
# Paper B2-5 Multi-Scale Bulk — Pure-Mathlib RH Short-Interval Zero Count (`CCMShortInterval`)

Pure-Mathlib proof of the RH short-interval zero-count bound (`CCM` / Littlewood–Selberg):
for `T ≥ T₀`, `t ∈ [T / 2, 3 * T]`, and `h ∈ [0, 1]`,
`|(Zeta23.Ncount t (t + h) : ℝ) - (h / (2 * π)) * L_T T| ≤ C_CCM * (L_T T / L_2 T)`.

Combines `CCMZeroSums.{zero_sum_ccG_unit_le, zero_sum_G_conv_diff_le}` with
`CCMKernels.ccm_majorant_minorant_sandwich` at `L = (1 / 4) * log (L_T T)` and the exact
indicator identity `tsum_indicator_Ioc_eq_Ncount`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Real Finset Set
open HardGapBarrier1.HadamardBFH

namespace MultiscaleBulk.Bulk

noncomputable section

/-- The indicator zero sum over `Zeta23.zetaZeroConfig.carrier` equals `Zeta23.Ncount a b`. -/
lemma tsum_indicator_Ioc_eq_Ncount (a b : ℝ) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Set.indicator (Set.Ioc a b) (1 : ℝ → ℝ) (ρ : ℂ).im) ∧
    (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Set.indicator (Set.Ioc a b) (1 : ℝ → ℝ) (ρ : ℂ).im) =
      (Zeta23.Ncount a b : ℝ) := by
  let S : Finset ℂ := (Zeta23.zerosIn_finite a b).toFinset
  let S' : Finset Zeta23.zetaZeroConfig.carrier :=
    S.attach.map ⟨fun (ρ : {x // x ∈ S}) => ⟨ρ.1, ((Zeta23.zerosIn_finite a b).mem_toFinset.mp ρ.2).1⟩,
      fun x y h => Subtype.ext (congrArg (fun z : Zeta23.zetaZeroConfig.carrier => z.1) h)⟩
  have hzero : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ρ ∉ S' →
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Set.indicator (Set.Ioc a b) (1 : ℝ → ℝ) (ρ : ℂ).im = 0 := by
    intro ρ hρ
    have hnot : (ρ : ℂ).im ∉ Set.Ioc a b := by
      intro hmem; apply hρ
      have hmemS : (ρ : ℂ) ∈ S := (Zeta23.zerosIn_finite a b).mem_toFinset.mpr ⟨ρ.2, hmem.1, hmem.2⟩
      exact Finset.mem_map.mpr ⟨⟨(ρ : ℂ), hmemS⟩, Finset.mem_attach S _, rfl⟩
    rw [Set.indicator_of_notMem hnot, mul_zero]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  have hsum_eq : ∑ ρ ∈ S', (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Set.indicator (Set.Ioc a b) (1 : ℝ → ℝ) (ρ : ℂ).im =
      ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) := by
    rw [Finset.sum_map]
    calc ∑ x ∈ S.attach, (Zeta23.zeroMult x.1 : ℝ) * Set.indicator (Set.Ioc a b) (1 : ℝ → ℝ) x.1.im
        = ∑ x ∈ S.attach, (Zeta23.zeroMult x.1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hm := (Zeta23.zerosIn_finite a b).mem_toFinset.mp x.2
          rw [Set.indicator_of_mem (show x.1.im ∈ Set.Ioc a b from ⟨hm.2.1, hm.2.2⟩), Pi.one_apply, mul_one]
      _ = ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) := Finset.sum_attach S (fun ρ => (Zeta23.zeroMult ρ : ℝ))
  rw [hsum_eq, ← Nat.cast_sum]
  congr 1
  unfold Zeta23.Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite a b)]

/-- **Pure-Mathlib RH Short-Interval Zero Count (`CCM` / Littlewood–Selberg):**
There exist absolute constants `T₀ ≥ 1000` and `C_CCM > 0` such that under `RiemannHypothesis`,
for all `T ≥ T₀`, `t ∈ [T / 2, 3 * T]`, and `h ∈ [0, 1]`,
`|(Zeta23.Ncount t (t + h) : ℝ) - (h / (2 * π)) * L_T T| ≤ C_CCM * (L_T T / L_2 T)`. -/
theorem rh_ccm_short_interval_zero_count :
    ∃ T₀ C_CCM : ℝ, 1000 ≤ T₀ ∧ 0 < C_CCM ∧
      ∀ (_hRH : RiemannHypothesis) {T t h : ℝ},
        T₀ ≤ T → T / 2 ≤ t → t ≤ 3 * T → 0 ≤ h → h ≤ 1 →
        |(Zeta23.Ncount t (t + h) : ℝ) - (h / (2 * Real.pi)) * L_T T| ≤
          C_CCM * (L_T T / L_2 T) := by
  obtain ⟨C_cc, hC_cc, hcc⟩ := zero_sum_ccG_unit_le
  obtain ⟨C_G, hC_G, hG⟩ := zero_sum_G_conv_diff_le
  set T₀ : ℝ := 2 * Real.pi * Real.exp (Real.exp 6)
  have he6 : (256 : ℝ) ≤ Real.exp 6 := by
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]; nlinarith [pow_le_pow_left₀ (by norm_num) he1 6, show (2.7 : ℝ) ^ 6 = 387.420489 by norm_num]
  have hT₀_ge : 1000 ≤ T₀ := by
    have he256 : (256 : ℝ) ≤ Real.exp (Real.exp 6) := le_trans (by linarith) (Real.add_one_le_exp (Real.exp 6))
    dsimp only [T₀]; nlinarith [Real.pi_gt_three]
  set C_CCM : ℝ := 10 * C_G + 20 * C_edge_ccm * C_cc
  refine ⟨T₀, C_CCM, hT₀_ge, by have := C_edge_ccm_pos; positivity, fun hRH {T t h} hT ht1 ht2 hh0 hh1 => ?_⟩
  have hT1000 : 1000 ≤ T := le_trans hT₀_ge hT
  have hLT_ge : Real.exp 6 ≤ L_T T := by
    unfold L_T
    have hdiv : Real.exp (Real.exp 6) ≤ T / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; dsimp only [T₀] at hT; linarith
    calc Real.exp 6 = Real.log (Real.exp (Real.exp 6)) := (Real.log_exp _).symm
      _ ≤ Real.log (T / (2 * Real.pi)) := Real.log_le_log (Real.exp_pos _) hdiv
  have hLT_pos : 0 < L_T T := by linarith
  have hlogLT_ge : 6 ≤ Real.log (L_T T) := by
    calc (6 : ℝ) = Real.log (Real.exp 6) := (Real.log_exp 6).symm
      _ ≤ Real.log (L_T T) := Real.log_le_log (Real.exp_pos 6) hLT_ge
  -- Compare `L_2 T = log (log T)` with `log (L_T T)`
  have hlogT_eq : Real.log T = L_T T + Real.log (2 * Real.pi) := by
    unfold L_T
    rw [Real.log_div (by linarith) (by positivity)]
    ring
  have hlog2pi_le : Real.log (2 * Real.pi) ≤ 2 := by
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have he2 : (2 * Real.pi : ℝ) ≤ Real.exp 2 := by rw [hpow]; nlinarith [Real.pi_lt_d4]
    calc Real.log (2 * Real.pi) ≤ Real.log (Real.exp 2) := Real.log_le_log (by positivity) he2
      _ = 2 := Real.log_exp 2
  have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlogT_ge : L_T T ≤ Real.log T := by linarith
  have hlogT_le : Real.log T ≤ 2 * L_T T := by linarith
  have hL2_ge : 6 ≤ L_2 T := by
    unfold L_2
    exact le_trans hlogLT_ge (Real.log_le_log hLT_pos hlogT_ge)
  have hL2_pos : 0 < L_2 T := by linarith
  have hL2_le_two : L_2 T ≤ 2 * Real.log (L_T T) := by
    unfold L_2
    have h1 : Real.log (Real.log T) ≤ Real.log (2 * L_T T) :=
      Real.log_le_log (by linarith) hlogT_le
    rw [Real.log_mul (by norm_num) hLT_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- Choose `L = (1 / 4) * log (L_T T)`
  set L : ℝ := (1 / 4) * Real.log (L_T T)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have hL_pos : 0 < L := by linarith
  have hL_le_LT : L ≤ L_T T := by
    have hlog : Real.log (L_T T) ≤ L_T T := (Real.log_le_sub_one_of_pos hLT_pos).trans (by linarith)
    dsimp only [L]; linarith
  have hLT_div_L : L_T T / L ≤ 8 * (L_T T / L_2 T) := by
    have h8 : L_2 T ≤ 8 * L := by dsimp only [L]; linarith
    calc L_T T / L = 8 * (L_T T / (8 * L)) := by field_simp [hL_pos.ne']
      _ ≤ 8 * (L_T T / L_2 T) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hLT_pos.le hL2_pos h8) (by norm_num)
  -- Growth bound: `L * exp L ≤ 2 * (L_T T / L_2 T)` for `L = (1/4) log (L_T T)`
  have hLexp_le : L * Real.exp L ≤ 2 * (L_T T / L_2 T) := by
    set q : ℝ := (L_T T) ^ (1 / 4 : ℝ)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hLT_pos _
    have hexpL : Real.exp L = q := by
      dsimp only [L, q]; rw [Real.rpow_def_of_pos hLT_pos]; congr 1; ring
    have hlog_le : Real.log (L_T T) ≤ 4 * q := by
      have h1 := Real.log_le_sub_one_of_pos hq_pos
      dsimp only [q] at h1
      rw [Real.log_rpow hLT_pos] at h1
      linarith
    have hpow_eq : q ^ (4 : ℕ) = L_T T := by
      dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hLT_pos.le]; norm_num
    have hq_ge4 : 4 ≤ q := by
      by_contra hlt; push Not at hlt
      have h4 : q ^ (4 : ℕ) < (4 : ℝ) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ hlt hq_pos.le (by norm_num)
      norm_num at h4; linarith
    have hbase : L * q ≤ L_T T / Real.log (L_T T) := by
      rw [le_div_iff₀ (by linarith : 0 < Real.log (L_T T))]
      dsimp only [L]
      have hsq : Real.log (L_T T) ^ 2 ≤ 16 * q ^ 2 := by nlinarith
      have hmul : (1 / 4) * Real.log (L_T T) * q * Real.log (L_T T) ≤ 4 * q ^ 3 := by nlinarith
      have h4q : 4 * q ^ 3 ≤ q ^ (4 : ℕ) := by
        calc 4 * q ^ 3 ≤ q * q ^ 3 := mul_le_mul_of_nonneg_right hq_ge4 (by positivity)
          _ = q ^ (4 : ℕ) := by ring
      linarith
    rw [hexpL]
    calc L * q ≤ L_T T / Real.log (L_T T) := hbase
      _ = 2 * (L_T T / (2 * Real.log (L_T T))) := by field_simp [(by linarith : Real.log (L_T T) ≠ 0)]
      _ ≤ 2 * (L_T T / L_2 T) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hLT_pos.le hL2_pos hL2_le_two) (by norm_num)
  have hexp_le : Real.exp L ≤ 2 * (L_T T / L_2 T) :=
    le_trans (le_mul_of_one_le_left (Real.exp_pos L).le hL1) hLexp_le
  -- Apply `zero_sum_G_conv_diff_le` and `zero_sum_ccG_unit_le` at `a = t`, `b = t + h`
  set a : ℝ := t
  set b : ℝ := t + h
  set t₀ : ℝ := (a + b) / 2
  set r₀ : ℝ := (b - a) / 2
  obtain ⟨hsG, hG_bd⟩ := hG hRH hT1000 (t₀ := t₀) (r₀ := r₀) (L := L)
    (by dsimp only [t₀, a, b]; linarith) (by dsimp only [t₀, a, b]; linarith)
    (by dsimp only [r₀, a, b]; linarith) (by dsimp only [r₀, a, b]; linarith) hL1 hL_le_LT
  obtain ⟨hsa, ha_bd⟩ := hcc hRH hT1000 (t := a) (L := L)
    (by dsimp only [a]; linarith) (by dsimp only [a]; linarith) hL1 hL_le_LT
  obtain ⟨hsb, hb_bd⟩ := hcc hRH hT1000 (t := b) (L := L)
    (by dsimp only [b]; linarith) (by dsimp only [b]; linarith) hL1 hL_le_LT
  obtain ⟨hsI, hI_eq⟩ := tsum_indicator_Ioc_eq_Ncount a b
  have hcc_even_a : (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L ((ρ : ℂ).im - a)) =
      fun (ρ : Zeta23.zetaZeroConfig.carrier) =>
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (a - (ρ : ℂ).im) := by
    ext ρ; rw [show (ρ : ℂ).im - a = -(a - (ρ : ℂ).im) by ring, ccG_even]
  have hcc_even_b : (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L ((ρ : ℂ).im - b)) =
      fun (ρ : Zeta23.zetaZeroConfig.carrier) =>
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (b - (ρ : ℂ).im) := by
    ext ρ; rw [show (ρ : ℂ).im - b = -(b - (ρ : ℂ).im) by ring, ccG_even]
  have hEdge_s : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (C_edge_ccm *
        (ccG (1 / L) (2 / L) L ((ρ : ℂ).im - a) + ccG (1 / L) (2 / L) L ((ρ : ℂ).im - b)))) := by
    refine ((hsa.add hsb).mul_left C_edge_ccm).congr fun ρ => ?_
    have ha' := congrFun hcc_even_a ρ
    have hb' := congrFun hcc_even_b ρ
    change C_edge_ccm * ((Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (a - (ρ : ℂ).im) +
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (b - (ρ : ℂ).im)) = _
    rw [← ha', ← hb']; ring
  have hEdge_val : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (C_edge_ccm *
        (ccG (1 / L) (2 / L) L ((ρ : ℂ).im - a) + ccG (1 / L) (2 / L) L ((ρ : ℂ).im - b)))) =
      C_edge_ccm * ((∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (a - (ρ : ℂ).im)) +
        (∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (b - (ρ : ℂ).im))) := by
    rw [← hsa.tsum_add hsb, ← tsum_mul_left]
    congr 1; ext ρ
    have ha' := congrFun hcc_even_a ρ
    have hb' := congrFun hcc_even_b ρ
    rw [← ha', ← hb']; ring
  have hupper : (Zeta23.Ncount a b : ℝ) ≤
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * G_conv L r₀ ((ρ : ℂ).im - t₀)) +
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (C_edge_ccm *
          (ccG (1 / L) (2 / L) L ((ρ : ℂ).im - a) + ccG (1 / L) (2 / L) L ((ρ : ℂ).im - b)))) := by
    rw [← hI_eq, ← hsG.tsum_add hEdge_s]
    refine Summable.tsum_le_tsum (fun ρ => ?_) hsI (hsG.add hEdge_s)
    have hs := (ccm_majorant_minorant_sandwich hL_pos (by dsimp only [a, b]; linarith : a ≤ b) (ρ : ℂ).im).2
    have hmul := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Zeta23.zeroMult (ρ : ℂ)))
    rw [mul_add] at hmul
    simpa [t₀, r₀, Pi.one_def] using hmul
  have hlower :
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * G_conv L r₀ ((ρ : ℂ).im - t₀)) -
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (C_edge_ccm *
          (ccG (1 / L) (2 / L) L ((ρ : ℂ).im - a) + ccG (1 / L) (2 / L) L ((ρ : ℂ).im - b)))) ≤
      (Zeta23.Ncount a b : ℝ) := by
    rw [← hI_eq, ← hsG.tsum_sub hEdge_s]
    refine Summable.tsum_le_tsum (fun ρ => ?_) (hsG.sub hEdge_s) hsI
    have hs := (ccm_majorant_minorant_sandwich hL_pos (by dsimp only [a, b]; linarith : a ≤ b) (ρ : ℂ).im).1
    have hmul := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Zeta23.zeroMult (ρ : ℂ)))
    rw [mul_sub] at hmul
    simpa [t₀, r₀, Pi.one_def] using hmul
  have h2r0 : 2 * r₀ = h := by dsimp only [r₀, a, b]; ring
  rw [h2r0] at hG_bd
  have hEdge_bd : C_edge_ccm * ((∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (a - (ρ : ℂ).im)) +
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (b - (ρ : ℂ).im))) ≤
      20 * C_edge_ccm * C_cc * (L_T T / L_2 T) := by
    have h1 : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (a - (ρ : ℂ).im)) +
        (∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (b - (ρ : ℂ).im)) ≤
        20 * C_cc * (L_T T / L_2 T) := by
      have hsum : L_T T / L + Real.exp L ≤ 10 * (L_T T / L_2 T) := by linarith
      nlinarith
    calc C_edge_ccm * _ ≤ C_edge_ccm * (20 * C_cc * (L_T T / L_2 T)) :=
          mul_le_mul_of_nonneg_left h1 C_edge_ccm_pos.le
      _ = 20 * C_edge_ccm * C_cc * (L_T T / L_2 T) := by ring
  have hG_bd' : |(∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * G_conv L r₀ ((ρ : ℂ).im - t₀)) -
      (h / (2 * Real.pi)) * L_T T| ≤ 10 * C_G * (L_T T / L_2 T) := by
    have hsum : L_T T / L + L * Real.exp L ≤ 10 * (L_T T / L_2 T) := by linarith
    nlinarith
  rw [hEdge_val] at hupper hlower
  rw [abs_le] at hG_bd' ⊢
  dsimp only [C_CCM]
  constructor <;> linarith

/-- One-sided RH short-interval upper bound (direct input to discrete Stieltjes IBP):
`(Zeta23.Ncount t (t + h) : ℝ) ≤ (h / (2 * π)) * L_T T + C_CCM * (L_T T / L_2 T)`. -/
theorem rh_ccm_short_interval_upper :
    ∃ T₀ C_CCM : ℝ, 1000 ≤ T₀ ∧ 0 < C_CCM ∧
      ∀ (_hRH : RiemannHypothesis) {T t h : ℝ},
        T₀ ≤ T → T / 2 ≤ t → t ≤ 3 * T → 0 ≤ h → h ≤ 1 →
        (Zeta23.Ncount t (t + h) : ℝ) ≤
          (h / (2 * Real.pi)) * L_T T + C_CCM * (L_T T / L_2 T) := by
  obtain ⟨T₀, C_CCM, hT₀, hC, hccm⟩ := rh_ccm_short_interval_zero_count
  exact ⟨T₀, C_CCM, hT₀, hC, fun hRH {T t h} hT ht1 ht2 hh0 hh1 => by
    linarith [(abs_le.mp (hccm hRH hT ht1 ht2 hh0 hh1)).2]⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: empty-interval `tsum_indicator_Ioc_eq_Ncount` identity. -/
example :
    (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Set.indicator (Set.Ioc (1 : ℝ) 1) (1 : ℝ → ℝ) (ρ : ℂ).im) =
      (Zeta23.Ncount 1 1 : ℝ) :=
  (tsum_indicator_Ioc_eq_Ncount 1 1).2

end MultiscaleBulk.Bulk
