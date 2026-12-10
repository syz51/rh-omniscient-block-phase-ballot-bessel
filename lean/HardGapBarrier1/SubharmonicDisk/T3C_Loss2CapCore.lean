/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_CertsAndSeam
import HardGapBarrier1.SubharmonicDisk.T3C_OverlapAndHolder
import HardGapBarrier1.SubharmonicDisk.T3C_RightStripMoment

/-!
# Track 3C — Core Loss-`#2` Disjoint-Disk Energy Bound (`T3C_Loss2CapCore`)

Core definitions, integrability lemmas, boundary cardinality bound, and the main disjoint-disk
Loss-`#2` energy inequality `disjoint_loss2_energy_le` wiring `disk_union_holder_bound_interior_I_neg`
directly into `T1_CertsAndSeam.subharmonic_disk_holder_le_three` and `_gt_three`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set

namespace HardGapBarrier1.SubharmonicDisk

noncomputable section

/-! ## 1. Definitions & Integrability Helpers -/

/-- Integrated adversarial Loss-`#2` boundary energy over `α ∈ [1 / log T₀, 1 / 2]`:
`∫_{1 / log T₀}^{1/2} ((1 / T₀) ∑_{t ∈ B} |ζ(1/2 + α + i t)|⁻²)^{1/2} dα`. -/
def loss2BoundaryEnergy (B : Finset ℝ) (T₀ : ℝ) : ℝ :=
  ∫ α in (1 / Real.log T₀)..(1 / 2),
    Real.sqrt ((1 / T₀) * ∑ t ∈ B,
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))

/-- Bounded-`p` Subharmonic Disk decay exponent `e(λ) > 0` from `T1_CertsAndSeam`:
`(1/2)(√(1 + λ) - 1)²` for `0 < λ ≤ 3`, and `(λ - 1) / 4` for `λ > 3`. -/
def diskDecayExp (lam : ℝ) : ℝ :=
  if lam ≤ 3 then (1 / 2 : ℝ) * (Real.sqrt (1 + lam) - 1) ^ 2 else (lam - 1) / 4

lemma diskDecayExp_pos {lam : ℝ} (hlam : 0 < lam) : 0 < diskDecayExp lam := by
  unfold diskDecayExp
  split_ifs with h3
  · exact (subharmonic_disk_holder_le_three hlam h3 le_rfl).2 |> fun h => by linarith
  · linarith [not_le.mp h3]

/-- `σ ↦ I_neg p σ T₀` is `IntervalIntegrable` on `[α/2, 3α/2]` for `0 < α`, `2 ≤ T₀` under RH. -/
lemma intervalIntegrable_I_neg (hRH : RiemannHypothesis) {T₀ α p : ℝ} (hT₀ : 2 ≤ T₀) (hα : 0 < α) :
    IntervalIntegrable (fun σ : ℝ => I_neg p σ T₀) volume (α / 2) (3 * α / 2) := by
  set a : ℝ := 1 / 2 + α / 2
  set b : ℝ := 1 / 2 + 3 * α / 2
  have hcont_c := continuousOn_zeta_inv_rpow_rectC hRH (a := a) (b := b) (u₁ := T₀) (u₂ := 2 * T₀)
    (p := p) (by dsimp only [a]; linarith) (by linarith)
  have hcont_p : ContinuousOn (fun q : ℝ × ℝ => ‖riemannZeta ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ ^ (-(2 * p)))
      (Set.Icc a b ×ˢ Set.Icc T₀ (2 * T₀)) := by
    refine hcont_c.comp ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn ?_
    intro q hq; exact ⟨by simpa using hq.1, by simpa using hq.2⟩
  have hint_prod : Integrable (fun q : ℝ × ℝ => ‖riemannZeta ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ ^ (-(2 * p)))
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc T₀ (2 * T₀)))) := by
    rw [Measure.prod_restrict]
    exact hcont_p.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hleft : IntegrableOn
      (fun x : ℝ => ∫ u in Set.Icc T₀ (2 * T₀), ‖riemannZeta ((x : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)))
      (Set.Icc a b) := hint_prod.integral_prod_left
  have hleft_ii : IntervalIntegrable
      (fun x : ℝ => ∫ u in T₀..(2 * T₀), ‖riemannZeta ((x : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)))
      volume a b := by
    have hcongr : IntegrableOn
        (fun x : ℝ => ∫ u in T₀..(2 * T₀), ‖riemannZeta ((x : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)))
        (Set.Ioc a b) :=
      (hleft.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun x _ => by
        dsimp only
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)])
        measurableSet_Ioc
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by dsimp only [a, b]; linarith)).mpr hcongr
  have hshift := hleft_ii.comp_add_left (1 / 2 : ℝ)
  simpa only [I_neg, a, b, Function.comp_def, add_comm (1 / 2 : ℝ), add_sub_cancel_right] using
    hshift.const_mul (1 / T₀)

/-- `α ↦ √((1 / T₀) ∑_{t ∈ B} |ζ(1/2 + α + i t)|⁻²)` is `IntervalIntegrable` on `[1/log T₀, 1/2]`
under RH for any `B ⊆ [T₀, 2 T₀]` (`T₀ > exp(exp 1)`). -/
lemma intervalIntegrable_loss2_integrand (hRH : RiemannHypothesis) {B : Finset ℝ} {T₀ : ℝ}
    (hTee : Real.exp (Real.exp 1) < T₀) (hB : ∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) :
    IntervalIntegrable
      (fun α : ℝ => Real.sqrt ((1 / T₀) * ∑ t ∈ B,
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)))
      volume (1 / Real.log T₀) (1 / 2) := by
  have hlogT_gt_e : Real.exp 1 < Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hTee
  have hlogT_pos : 0 < Real.log T₀ := lt_trans (Real.exp_pos 1) hlogT_gt_e
  have hinv_le : 1 / Real.log T₀ ≤ 1 / 2 := by
    rw [one_div_le_one_div hlogT_pos (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hT₀_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hTee
  have hterm : ∀ t ∈ B, ContinuousOn
      (fun α : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
      (Set.Icc (1 / Real.log T₀) (1 / 2)) := by
    intro t ht α hα
    have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα.1
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos (hB t ht).1
    have hne1 : ((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_re_gt_half hRH (by simp; linarith) hne1
    have hline : Continuous (fun x : ℝ => ((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add continuous_const
    exact ((((differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun x : ℝ => ((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I) hline.continuousAt).norm).rpow_const
      (Or.inl (norm_ne_zero_iff.mpr hζ_ne))).continuousWithinAt
  have hsum_cont : ContinuousOn
      (fun α : ℝ => ∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
      (Set.Icc (1 / Real.log T₀) (1 / 2)) := by
    revert hterm
    refine Finset.induction_on B ?_ ?_
    · intro _; simpa using continuousOn_const
    · intro t s hts ih hterm'
      have h1 := hterm' t (Finset.mem_insert_self t s)
      have h2 := ih fun x hx => hterm' x (Finset.mem_insert_of_mem hx)
      have h3 : ContinuousOn
          (fun α : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) +
            ∑ x ∈ s, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (x : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
          (Set.Icc (1 / Real.log T₀) (1 / 2)) := h1.add h2
      refine h3.congr fun α _ => ?_
      exact Finset.sum_insert hts
  have hcont : ContinuousOn
      (fun α : ℝ => Real.sqrt ((1 / T₀) * ∑ t ∈ B,
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)))
      (Set.Icc (1 / Real.log T₀) (1 / 2)) :=
    Real.continuous_sqrt.continuousOn.comp (continuousOn_const.mul hsum_cont) (fun _ _ => Set.mem_univ _)
  exact hcont.intervalIntegrable_of_Icc hinv_le

/-- Helper bounding `B_bdy = {t ∈ B | ¬(T₀ + α/2 ≤ t ∧ t ≤ 2 T₀ - α/2)}`:
`(B_bdy.card : ℝ) ≤ α / Δ_M + 2` for any `Δ_M`-separated `B ⊆ [T₀, 2 T₀]`. -/
lemma boundary_card_le {B : Finset ℝ} {T₀ Δ_M α : ℝ}
    (hΔ : 0 < Δ_M) (hα : 0 < α)
    (hB : ∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) :
    ((B.filter (fun t => ¬(T₀ + α / 2 ≤ t ∧ t ≤ 2 * T₀ - α / 2))).card : ℝ) ≤ α / Δ_M + 2 := by
  set B_lo := B.filter (fun t => t < T₀ + α / 2)
  set B_hi := B.filter (fun t => 2 * T₀ - α / 2 < t)
  have hsub : B.filter (fun t => ¬(T₀ + α / 2 ≤ t ∧ t ≤ 2 * T₀ - α / 2)) ⊆ B_lo ∪ B_hi := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htB, hnot⟩
    rw [not_and_or, not_le, not_le] at hnot
    exact Finset.mem_union.mpr (hnot.imp (fun h => Finset.mem_filter.mpr ⟨htB, h⟩)
      (fun h => Finset.mem_filter.mpr ⟨htB, h⟩))
  have hlo : (B_lo.card : ℝ) ≤ (α / 2) / Δ_M + 1 := by
    have h := separated_finset_card_le (S := B_lo) (a := T₀) (b := T₀ + α / 2) (by linarith) hΔ
      (fun t ht => ⟨(hB t (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2.le⟩)
      (fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
    rwa [show T₀ + α / 2 - T₀ = α / 2 by ring] at h
  have hhi : (B_hi.card : ℝ) ≤ (α / 2) / Δ_M + 1 := by
    have h := separated_finset_card_le (S := B_hi) (a := 2 * T₀ - α / 2) (b := 2 * T₀) (by linarith) hΔ
      (fun t ht => ⟨(Finset.mem_filter.mp ht).2.le, (hB t (Finset.mem_filter.mp ht).1).2⟩)
      (fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
    rwa [show 2 * T₀ - (2 * T₀ - α / 2) = α / 2 by ring] at h
  have hcard : (B.filter (fun t => ¬(T₀ + α / 2 ≤ t ∧ t ≤ 2 * T₀ - α / 2))).card ≤
      B_lo.card + B_hi.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hreal : ((B.filter (fun t => ¬(T₀ + α / 2 ≤ t ∧ t ≤ 2 * T₀ - α / 2))).card : ℝ) ≤
      (B_lo.card : ℝ) + (B_hi.card : ℝ) := by exact_mod_cast hcard
  have hadd : (α / 2) / Δ_M + 1 + ((α / 2) / Δ_M + 1) = α / Δ_M + 2 := by ring
  linarith

/-- Elementary decay helper: for any `A > 0`, `c > 0`, `ε > 0`, `A * x ^ (-c) * log x < ε`
for all sufficiently large `x > exp 1`. -/
lemma rpow_neg_mul_log_lt {A c ε : ℝ} (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε) :
    ∃ X : ℝ, Real.exp 1 < X ∧ ∀ x : ℝ, X ≤ x → A * x ^ (-c) * Real.log x < ε := by
  set M : ℝ := max (Real.exp 1) ((4 * A / (c * ε)) ^ (2 / c)) + 1
  refine ⟨M, by dsimp only [M]; linarith [le_max_left (Real.exp 1) ((4 * A / (c * ε)) ^ (2 / c))],
    fun x hx => ?_⟩
  have hx_gt_e : Real.exp 1 < x :=
    lt_of_lt_of_le (by dsimp only [M]; linarith [le_max_left (Real.exp 1) ((4 * A / (c * ε)) ^ (2 / c))]) hx
  have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx_gt_e
  have hlog_le : Real.log x ≤ (2 / c) * x ^ (c / 2) := by
    have h1 := Real.add_one_le_exp ((c / 2) * Real.log x)
    have hpow : Real.exp ((c / 2) * Real.log x) = x ^ (c / 2) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    rw [hpow] at h1
    have h2 : (c / 2) * Real.log x ≤ x ^ (c / 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / c)
    have hcancel : (2 / c) * ((c / 2) * Real.log x) = Real.log x := by field_simp [hc.ne']
    linarith
  have hM_gt : (4 * A / (c * ε)) ^ (2 / c) < x :=
    lt_of_lt_of_le (by dsimp only [M]; linarith [le_max_right (Real.exp 1) ((4 * A / (c * ε)) ^ (2 / c))]) hx
  have hx_c2 : 4 * A / (c * ε) < x ^ (c / 2) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hM_gt (by positivity : 0 < c / 2)
    rw [← Real.rpow_mul (by positivity), show (2 / c) * (c / 2) = 1 by field_simp [hc.ne'],
        Real.rpow_one] at h1
    exact h1
  have hsplit : x ^ (-c) * x ^ (c / 2) = (x ^ (c / 2))⁻¹ := by
    rw [← Real.rpow_add hx_pos, show -c + c / 2 = -(c / 2) by ring, Real.rpow_neg hx_pos.le]
  calc A * x ^ (-c) * Real.log x
      ≤ A * x ^ (-c) * ((2 / c) * x ^ (c / 2)) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = (2 * A / c) * (x ^ (c / 2))⁻¹ := by rw [← hsplit]; ring
    _ < (2 * A / c) * (4 * A / (c * ε))⁻¹ :=
        mul_lt_mul_of_pos_left (inv_strictAnti₀ (by positivity) hx_c2) (by positivity)
    _ = ε / 2 := by field_simp [hA.ne', hc.ne', hε.ne']; ring
    _ < ε := by linarith

/-! ## 2. Core Disjoint-Disk Loss-`#2` Decay Inequality (via `T1_CertsAndSeam`) -/

/-- Helper bounding the interior disk sum on `B_int ⊆ [T₀ + α/2, 2 T₀ - α/2]` via
`disk_union_holder_bound_interior_I_neg` and `T1_CertsAndSeam`. -/
private lemma disjoint_loss2_interior_bound {δ_gap T₀ lam C_p C_R α : ℝ}
    (hRH : RiemannHypothesis) (hTee : Real.exp (Real.exp 1) < T₀)
    (hlam : 0 < lam) (hC_p : 0 < C_p) (hC_R : 0 < C_R)
    (hIp_left : ∀ σ : ℝ, (1 / 2 : ℝ) / Real.log T₀ ≤ σ → σ ≤ 1 / 2 →
      I_neg (diskHolderP lam) σ T₀ ≤ C_p * (min (Real.log T₀) (1 / σ)) ^ (diskHolderP lam ^ 2))
    (hIp_right : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 4 → I_neg (diskHolderP lam) σ T₀ ≤ C_R)
    (hα_lo : 1 / Real.log T₀ ≤ α) (hα_hi : α ≤ 1 / 2) (hΔ_lt : (Real.log T₀) ^ lam < T₀)
    {B_int : Finset ℝ}
    (hB_E : ∀ t ∈ B_int, t ∈ E_gap δ_gap T₀)
    (hB_int : ∀ t ∈ B_int, T₀ + α / 2 ≤ t ∧ t ≤ 2 * T₀ - α / 2)
    (hsep : ∀ t₁ ∈ B_int, ∀ t₂ ∈ B_int, t₁ ≠ t₂ → (Real.log T₀) ^ lam ≤ |t₁ - t₂|) :
    (1 / T₀) * ∑ t ∈ B_int,
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
      (4 * (1 + max (16 * C_p) C_R) * (Real.log T₀) ^ (-(2 * diskDecayExp lam))) / α ^ 2 := by
  set p : ℝ := diskHolderP lam
  set Δ_M : ℝ := (Real.log T₀) ^ lam
  set M_p : ℝ := max (16 * C_p) C_R
  have ⟨hp1, hp2⟩ := diskHolderP_mem hlam
  have hp_pos : 0 < p := by linarith
  have hT₀_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hTee
  have hT₀_ge2 : 2 ≤ T₀ := by
    have : (2 : ℝ) < Real.exp (Real.exp 1) := by
      linarith [Real.one_lt_exp_iff.mpr one_pos, Real.add_one_le_exp (Real.exp 1)]
    linarith
  have hlogT_gt_e : Real.exp 1 < Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hTee
  have hlogT_gt1 : 1 < Real.log T₀ := lt_trans (Real.one_lt_exp_iff.mpr one_pos) hlogT_gt_e
  have hlogT_pos : 0 < Real.log T₀ := by linarith
  have hΔ_ge1 : 1 ≤ Δ_M := Real.one_le_rpow hlogT_gt1.le hlam.le
  have hΔ_pos : 0 < Δ_M := by linarith
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  have hα_le_Δ : α ≤ Δ_M := le_trans hα_hi (by linarith)
  have hM_p_pos : 0 < M_p := lt_of_lt_of_le hC_R (le_max_right _ _)
  have hIp_int : ∫ σ in (α / 2)..(3 * α / 2), I_neg p σ T₀ ≤ M_p * α * (1 / α) ^ (p ^ 2) := by
    have hpt_σ : ∀ σ ∈ Set.Icc (α / 2) (3 * α / 2), I_neg p σ T₀ ≤ M_p * (1 / α) ^ (p ^ 2) := by
      intro σ hσ
      have hinvα_ge1 : 1 ≤ 1 / α := (one_le_div hα_pos).mpr (by linarith)
      by_cases hσ_half : σ ≤ 1 / 2
      · have hlo : (1 / 2 : ℝ) / Real.log T₀ ≤ σ := by
          have : (1 / 2 : ℝ) / Real.log T₀ = (1 / Real.log T₀) / 2 := by ring
          linarith [hσ.1, hα_lo]
        have h := hIp_left σ hlo hσ_half
        have hmin_le : min (Real.log T₀) (1 / σ) ≤ 2 * (1 / α) := by
          calc min (Real.log T₀) (1 / σ) ≤ 1 / σ := min_le_right _ _
            _ ≤ 1 / (α / 2) := one_div_le_one_div_of_le (by positivity) hσ.1
            _ = 2 * (1 / α) := by ring
        have hmin_nn : 0 ≤ min (Real.log T₀) (1 / σ) :=
          le_min hlogT_pos.le (div_nonneg zero_le_one (by linarith [hσ.1, hα_pos]))
        have hpow2 : (2 : ℝ) ^ (p ^ 2) ≤ 16 := by
          calc (2 : ℝ) ^ (p ^ 2) ≤ (2 : ℝ) ^ (4 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
            _ = 16 := by norm_num
        have hpow : (min (Real.log T₀) (1 / σ)) ^ (p ^ 2) ≤ 16 * (1 / α) ^ (p ^ 2) := by
          calc (min (Real.log T₀) (1 / σ)) ^ (p ^ 2)
              ≤ (2 * (1 / α)) ^ (p ^ 2) := Real.rpow_le_rpow hmin_nn hmin_le (by positivity)
            _ = (2 : ℝ) ^ (p ^ 2) * (1 / α) ^ (p ^ 2) := Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ 16 * (1 / α) ^ (p ^ 2) := mul_le_mul_of_nonneg_right hpow2 (by positivity)
        calc I_neg p σ T₀ ≤ C_p * (min (Real.log T₀) (1 / σ)) ^ (p ^ 2) := h
          _ ≤ C_p * (16 * (1 / α) ^ (p ^ 2)) := mul_le_mul_of_nonneg_left hpow hC_p.le
          _ = (16 * C_p) * (1 / α) ^ (p ^ 2) := by ring
          _ ≤ M_p * (1 / α) ^ (p ^ 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · have h := hIp_right σ (le_of_not_ge hσ_half) (by linarith [hσ.2])
        have hge1 : 1 ≤ (1 / α) ^ (p ^ 2) := Real.one_le_rpow hinvα_ge1 (by positivity)
        calc I_neg p σ T₀ ≤ C_R := h
          _ ≤ C_R * (1 / α) ^ (p ^ 2) := by nlinarith
          _ ≤ M_p * (1 / α) ^ (p ^ 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_I_neg hRH hT₀_ge2 hα_pos) (intervalIntegrable_const (μ := volume)) hpt_σ
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith [show (3 * α / 2 - α / 2) * (M_p * (1 / α) ^ (p ^ 2)) = M_p * α * (1 / α) ^ (p ^ 2) by ring]
  have hU_le : volume.real (diskUnion B_int α) / T₀ ≤ (Real.pi * α ^ 2 / 2) / Δ_M := by
    have hv := (volume_real_diskUnion_eq_and_le hT₀_pos.le hα_pos hΔ_pos hα_le_Δ
      (fun t ht => ⟨(hB_E t ht).1, (hB_E t ht).2.1⟩) hsep).2
    have hsum_le : T₀ / Δ_M + 1 ≤ 2 * (T₀ / Δ_M) := by
      have : 1 ≤ T₀ / Δ_M := (one_le_div hΔ_pos).mpr hΔ_lt.le
      linarith
    calc volume.real (diskUnion B_int α) / T₀
        ≤ ((Real.pi * α ^ 2 / 4) * (T₀ / Δ_M + 1)) / T₀ := div_le_div_of_nonneg_right hv hT₀_pos.le
      _ ≤ ((Real.pi * α ^ 2 / 4) * (2 * (T₀ / Δ_M))) / T₀ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hT₀_pos.le
      _ = (Real.pi * α ^ 2 / 2) / Δ_M := by field_simp [hT₀_pos.ne', hΔ_pos.ne']; ring
  have hhold := disk_union_holder_bound_interior_I_neg hRH hT₀_ge2 hΔ_pos hα_pos hα_le_Δ hp1.le hB_int hsep
  have hI_nn : 0 ≤ ∫ σ in (α / 2)..(3 * α / 2), I_neg p σ T₀ :=
    intervalIntegral.integral_nonneg (by linarith) fun σ _ => by
      unfold I_neg
      exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hexp_nn : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1.le
    linarith
  have hstep1 := hhold.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg MeasureTheory.measureReal_nonneg hT₀_pos.le)
      hU_le hexp_nn) (by positivity))
    (Real.rpow_le_rpow hI_nn hIp_int (by positivity))
    (Real.rpow_nonneg hI_nn _) (by positivity))
  have hMp_rpow : M_p ^ (1 / p) ≤ 1 + M_p := by
    by_cases h1 : M_p ≤ 1
    · linarith [Real.rpow_le_one hM_p_pos.le h1 (by positivity : 0 ≤ 1 / p)]
    · have : M_p ^ (1 / p) ≤ M_p ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) ((div_le_one hp_pos).mpr hp1.le)
      rw [Real.rpow_one] at this; linarith
  have hconst_fac : (4 / Real.pi) * (Real.pi / 2) ^ (1 - 1 / p) ≤ 4 := by
    have hpi2_ge1 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hpow : (Real.pi / 2) ^ (1 - 1 / p) ≤ Real.pi / 2 := by
      calc (Real.pi / 2) ^ (1 - 1 / p) ≤ (Real.pi / 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hpi2_ge1 (by linarith [show (0 : ℝ) < 1 / p by positivity])
        _ = Real.pi / 2 := Real.rpow_one _
    calc (4 / Real.pi) * (Real.pi / 2) ^ (1 - 1 / p)
        ≤ (4 / Real.pi) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 := by field_simp [Real.pi_pos.ne']; ring
      _ ≤ 4 := by norm_num
  have hα_simp : (4 / (Real.pi * α ^ 2)) * ((Real.pi * α ^ 2 / 2) / Δ_M) ^ (1 - 1 / p) *
      (M_p * α * (1 / α) ^ (p ^ 2)) ^ (1 / p) =
      ((4 / Real.pi) * (Real.pi / 2) ^ (1 - 1 / p)) * M_p ^ (1 / p) *
        (1 / α ^ 2) * (Δ_M ^ (-(1 - 1 / p)) * (1 / α) ^ ((p - 1) ^ 2 / p)) := by
    have hA : ((Real.pi * α ^ 2 / 2) / Δ_M) ^ (1 - 1 / p) =
        (Real.pi / 2) ^ (1 - 1 / p) * (α ^ 2) ^ (1 - 1 / p) * Δ_M ^ (-(1 - 1 / p)) := by
      rw [show (Real.pi * α ^ 2 / 2) / Δ_M = (Real.pi / 2) * α ^ 2 * Δ_M⁻¹ by ring,
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow hΔ_pos.le, ← Real.rpow_neg hΔ_pos.le]
    have hB : (M_p * α * (1 / α) ^ (p ^ 2)) ^ (1 / p) =
        M_p ^ (1 / p) * α ^ (1 / p) * (1 / α) ^ p := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hM_p_pos.le hα_pos.le,
          ← Real.rpow_mul (by positivity), show p ^ 2 * (1 / p) = p by field_simp [hp_pos.ne']]
    have hα_pow : (α ^ 2) ^ (1 - 1 / p) * α ^ (1 / p) * (1 / α) ^ p =
        (1 / α) ^ ((p - 1) ^ 2 / p) := by
      have h1 : (α ^ 2) ^ (1 - 1 / p) = α ^ (2 * (1 - 1 / p)) := by
        rw [← Real.rpow_natCast α 2, ← Real.rpow_mul hα_pos.le]; push_cast; rfl
      have h2 : (1 / α) ^ p = α ^ (-p) := by
        rw [one_div, Real.inv_rpow hα_pos.le, ← Real.rpow_neg hα_pos.le]
      have h3 : (1 / α) ^ ((p - 1) ^ 2 / p) = α ^ (-((p - 1) ^ 2 / p)) := by
        rw [one_div, Real.inv_rpow hα_pos.le, ← Real.rpow_neg hα_pos.le]
      rw [h1, h2, h3, ← Real.rpow_add hα_pos, ← Real.rpow_add hα_pos]
      congr 1; field_simp [hp_pos.ne']; ring
    rw [hA, hB, show 4 / (Real.pi * α ^ 2) = (4 / Real.pi) * (1 / α ^ 2) by ring]
    calc (4 / Real.pi) * (1 / α ^ 2) *
          ((Real.pi / 2) ^ (1 - 1 / p) * (α ^ 2) ^ (1 - 1 / p) * Δ_M ^ (-(1 - 1 / p))) *
          (M_p ^ (1 / p) * α ^ (1 / p) * (1 / α) ^ p)
        = ((4 / Real.pi) * (Real.pi / 2) ^ (1 - 1 / p)) * M_p ^ (1 / p) * (1 / α ^ 2) *
          (Δ_M ^ (-(1 - 1 / p)) * ((α ^ 2) ^ (1 - 1 / p) * α ^ (1 / p) * (1 / α) ^ p)) := by ring
      _ = ((4 / Real.pi) * (Real.pi / 2) ^ (1 - 1 / p)) * M_p ^ (1 / p) * (1 / α ^ 2) *
          (Δ_M ^ (-(1 - 1 / p)) * (1 / α) ^ ((p - 1) ^ 2 / p)) := by rw [hα_pow]
  set θ : ℝ := Real.log (1 / α) / Real.log (Real.log T₀)
  have hlog2_pos : 0 < Real.log (Real.log T₀) := Real.log_pos hlogT_gt1
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]; rw [div_le_one hlog2_pos]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hα_pos]
    have := (div_le_iff₀ hlogT_pos).mp hα_lo
    linarith
  have hdecay : Δ_M ^ (-(1 - 1 / p)) * (1 / α) ^ ((p - 1) ^ 2 / p) ≤
      (Real.log T₀) ^ (-(2 * diskDecayExp lam)) := by
    have hΔ_eq : Δ_M ^ (-(1 - 1 / p)) = (Real.log T₀) ^ (-(lam * (1 - 1 / p))) := by
      dsimp only [Δ_M]; rw [← Real.rpow_mul hlogT_pos.le]; congr 1; ring
    have hα_eq : (1 / α) ^ ((p - 1) ^ 2 / p) = (Real.log T₀) ^ (θ * ((p - 1) ^ 2 / p)) := by
      have h1 : 1 / α = (Real.log T₀) ^ θ := by
        rw [Real.rpow_def_of_pos hlogT_pos]
        dsimp only [θ]
        rw [mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log (by positivity)]
      rw [h1, ← Real.rpow_mul hlogT_pos.le]
    rw [hΔ_eq, hα_eq, ← Real.rpow_add hlogT_pos]
    apply Real.rpow_le_rpow_of_exponent_le hlogT_gt1.le
    have hhalf : -(lam / 2) * (1 - 1 / p) + θ * ((p - 1) ^ 2 / (2 * p)) ≤ -diskDecayExp lam := by
      unfold diskDecayExp
      split_ifs with h3
      · have h := (subharmonic_disk_holder_le_three hlam h3 hθ1).1; linarith
      · have h := (subharmonic_disk_holder_gt_three (not_le.mp h3) hθ1).1; linarith
    have h2eq : -(lam * (1 - 1 / p)) + θ * ((p - 1) ^ 2 / p) =
        2 * (-(lam / 2) * (1 - 1 / p) + θ * ((p - 1) ^ 2 / (2 * p))) := by ring
    linarith
  rw [hα_simp] at hstep1
  have h1 : ((4 / Real.pi) * (Real.pi / 2) ^ (1 - 1 / p)) * M_p ^ (1 / p) ≤ 4 * (1 + M_p) :=
    mul_le_mul hconst_fac hMp_rpow (by positivity) (by norm_num)
  calc (1 / T₀) * ∑ t ∈ B_int, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)
      ≤ ((4 / Real.pi) * (Real.pi / 2) ^ (1 - 1 / p)) * M_p ^ (1 / p) * (1 / α ^ 2) *
          (Δ_M ^ (-(1 - 1 / p)) * (1 / α) ^ ((p - 1) ^ 2 / p)) := hstep1
    _ ≤ (4 * (1 + M_p)) * (1 / α ^ 2) * (Real.log T₀) ^ (-(2 * diskDecayExp lam)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hdecay (by positivity) (by positivity)
    _ = (4 * (1 + M_p) * (Real.log T₀) ^ (-(2 * diskDecayExp lam))) / α ^ 2 := by ring

/-- Core integrated Loss-`#2` decay inequality on `Δ_M = (log T₀)^λ` (`λ > 0`), wiring
`disk_union_holder_bound_interior_I_neg` directly into `T1_CertsAndSeam.subharmonic_disk_holder_le_three`
and `subharmonic_disk_holder_gt_three` at `p = diskHolderP λ ∈ (1, 2]`. -/
theorem disjoint_loss2_energy_le {δ_gap T₀ lam C_p C_R : ℝ}
    (hRH : RiemannHypothesis) (hTee : Real.exp (Real.exp 1) < T₀)
    (hlam : 0 < lam) (hC_p : 0 < C_p) (hC_R : 0 < C_R)
    (hIp_left : ∀ σ : ℝ, (1 / 2 : ℝ) / Real.log T₀ ≤ σ → σ ≤ 1 / 2 →
      I_neg (diskHolderP lam) σ T₀ ≤ C_p * (min (Real.log T₀) (1 / σ)) ^ (diskHolderP lam ^ 2))
    (hIp_right : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 4 → I_neg (diskHolderP lam) σ T₀ ≤ C_R)
    (hBdy_pt : ∀ t ∈ E_gap δ_gap T₀, ∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 →
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤ T₀ ^ (1 / 4 : ℝ))
    {B : Finset ℝ} (hB_E : ∀ t ∈ B, t ∈ E_gap δ_gap T₀)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → (Real.log T₀) ^ lam ≤ |t₁ - t₂|) :
    loss2BoundaryEnergy B T₀ ≤
      (2 * Real.sqrt (1 + max (16 * C_p) C_R) * (Real.log T₀) ^ (-diskDecayExp lam) +
        Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ))) * Real.log (Real.log T₀) := by
  set Δ_M : ℝ := (Real.log T₀) ^ lam
  set M_p : ℝ := max (16 * C_p) C_R
  have hT₀_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hTee
  have hlogT_gt_e : Real.exp 1 < Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hTee
  have hlogT_gt1 : 1 < Real.log T₀ := lt_trans (Real.one_lt_exp_iff.mpr one_pos) hlogT_gt_e
  have hlogT_pos : 0 < Real.log T₀ := by linarith
  have hΔ_ge1 : 1 ≤ Δ_M := Real.one_le_rpow hlogT_gt1.le hlam.le
  have hΔ_pos : 0 < Δ_M := by linarith
  have hinv_le : 1 / Real.log T₀ ≤ 1 / 2 := by
    rw [one_div_le_one_div hlogT_pos (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hM_p_pos : 0 < M_p := lt_of_lt_of_le hC_R (le_max_right _ _)
  set K_const : ℝ := 2 * Real.sqrt (1 + M_p) * (Real.log T₀) ^ (-diskDecayExp lam) +
    Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ))
  have hpt_α : ∀ α ∈ Set.Icc (1 / Real.log T₀) (1 / 2),
      Real.sqrt ((1 / T₀) * ∑ t ∈ B,
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤ K_const / α := by
    intro α hα
    have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα.1
    have hT34 : (1 / T₀) * T₀ ^ (1 / 4 : ℝ) = T₀ ^ (-(3 / 4 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hT₀_pos]; congr 1; norm_num
    have hsqrt_T34 : Real.sqrt (2 * T₀ ^ (-(3 / 4 : ℝ))) = Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (T₀ ^ (-(3 / 4 : ℝ))),
          ← Real.rpow_mul hT₀_pos.le]
      congr 2; norm_num
    by_cases hΔ_big : T₀ ≤ Δ_M
    · have hcard := separated_finset_card_le (S := B) (a := T₀) (b := 2 * T₀) (by linarith) hΔ_pos
        (fun t ht => ⟨(hB_E t ht).1, (hB_E t ht).2.1⟩) hsep
      have hcard2 : (B.card : ℝ) ≤ 2 := by
        have h1 : (2 * T₀ - T₀) / Δ_M ≤ 1 := by rw [div_le_one hΔ_pos]; linarith
        linarith
      have hsum_le : (1 / T₀) * ∑ t ∈ B,
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
          2 * T₀ ^ (-(3 / 4 : ℝ)) := by
        calc (1 / T₀) * ∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)
            ≤ (1 / T₀) * ((B.card : ℝ) * T₀ ^ (1 / 4 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (Finset.sum_le_sum fun t ht => hBdy_pt t (hB_E t ht) α hα_pos.le hα.2).trans
                (by rw [Finset.sum_const, nsmul_eq_mul])
          _ = (B.card : ℝ) * T₀ ^ (-(3 / 4 : ℝ)) := by rw [← hT34]; ring
          _ ≤ 2 * T₀ ^ (-(3 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hcard2 (by positivity)
      have hsq := Real.sqrt_le_sqrt hsum_le
      rw [hsqrt_T34] at hsq
      have hle_K : Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) ≤ K_const := by
        dsimp only [K_const]; linarith [show 0 ≤ 2 * Real.sqrt (1 + M_p) * (Real.log T₀) ^ (-diskDecayExp lam) by positivity]
      have hK_le : K_const ≤ K_const / α := by
        rw [le_div_iff₀ hα_pos]; nlinarith [hα.2, show 0 ≤ K_const by dsimp only [K_const]; positivity]
      exact hsq.trans (hle_K.trans hK_le)
    · have hΔ_lt_T₀ : Δ_M < T₀ := lt_of_not_ge hΔ_big
      set B_int := B.filter (fun t => T₀ + α / 2 ≤ t ∧ t ≤ 2 * T₀ - α / 2)
      set B_bdy := B.filter (fun t => ¬(T₀ + α / 2 ≤ t ∧ t ≤ 2 * T₀ - α / 2))
      have hsplit : ∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) =
          (∑ t ∈ B_int, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) +
          (∑ t ∈ B_bdy, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) :=
        (Finset.sum_filter_add_sum_filter_not B _ _).symm
      have hbdy_card2 : (B_bdy.card : ℝ) ≤ 2 := by
        have h1 := boundary_card_le hΔ_pos hα_pos (fun t ht => ⟨(hB_E t ht).1, (hB_E t ht).2.1⟩) hsep
        have hlt3 : (B_bdy.card : ℝ) < 3 := by
          have : α / Δ_M ≤ 1 / 2 := (div_le_iff₀ hΔ_pos).mpr (by linarith [hα.2, hΔ_ge1])
          linarith
        have hnat : B_bdy.card < 3 := by exact_mod_cast hlt3
        exact_mod_cast (by omega : B_bdy.card ≤ 2)
      have hbdy_le : (1 / T₀) * ∑ t ∈ B_bdy,
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
          2 * T₀ ^ (-(3 / 4 : ℝ)) := by
        calc (1 / T₀) * ∑ t ∈ B_bdy, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)
            ≤ (1 / T₀) * ((B_bdy.card : ℝ) * T₀ ^ (1 / 4 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (Finset.sum_le_sum fun t ht =>
                hBdy_pt t (hB_E t (Finset.mem_filter.mp ht).1) α hα_pos.le hα.2).trans
                (by rw [Finset.sum_const, nsmul_eq_mul])
          _ = (B_bdy.card : ℝ) * T₀ ^ (-(3 / 4 : ℝ)) := by rw [← hT34]; ring
          _ ≤ 2 * T₀ ^ (-(3 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hbdy_card2 (by positivity)
      have hint_bound := disjoint_loss2_interior_bound hRH hTee hlam hC_p hC_R hIp_left hIp_right
        hα.1 hα.2 hΔ_lt_T₀ (fun t ht => hB_E t (Finset.mem_filter.mp ht).1)
        (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
      have htot : (1 / T₀) * ∑ t ∈ B,
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
          (4 * (1 + M_p) * (Real.log T₀) ^ (-(2 * diskDecayExp lam))) / α ^ 2 +
            2 * T₀ ^ (-(3 / 4 : ℝ)) := by
        rw [hsplit, mul_add]; exact add_le_add hint_bound hbdy_le
      have hsqrt_add : Real.sqrt ((4 * (1 + M_p) * (Real.log T₀) ^ (-(2 * diskDecayExp lam))) / α ^ 2 +
            2 * T₀ ^ (-(3 / 4 : ℝ))) ≤
          Real.sqrt ((4 * (1 + M_p) * (Real.log T₀) ^ (-(2 * diskDecayExp lam))) / α ^ 2) +
            Real.sqrt (2 * T₀ ^ (-(3 / 4 : ℝ))) := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [Real.sqrt_nonneg ((4 * (1 + M_p) * (Real.log T₀) ^ (-(2 * diskDecayExp lam))) / α ^ 2),
          Real.sqrt_nonneg (2 * T₀ ^ (-(3 / 4 : ℝ)))]
      have hsqrt_int : Real.sqrt ((4 * (1 + M_p) * (Real.log T₀) ^ (-(2 * diskDecayExp lam))) / α ^ 2) =
          (2 * Real.sqrt (1 + M_p) * (Real.log T₀) ^ (-diskDecayExp lam)) / α := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hα_pos.le,
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            Real.sqrt_eq_rpow ((Real.log T₀) ^ (-(2 * diskDecayExp lam))),
            ← Real.rpow_mul hlogT_pos.le]
        congr 2; congr 1; ring
      have hsqrt_bdy_le : Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) ≤ (Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ))) / α := by
        rw [le_div_iff₀ hα_pos]; nlinarith [hα.2, show 0 ≤ Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) by positivity]
      calc Real.sqrt ((1 / T₀) * ∑ t ∈ B,
              ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
          ≤ Real.sqrt ((4 * (1 + M_p) * (Real.log T₀) ^ (-(2 * diskDecayExp lam))) / α ^ 2 +
              2 * T₀ ^ (-(3 / 4 : ℝ))) := Real.sqrt_le_sqrt htot
        _ ≤ Real.sqrt ((4 * (1 + M_p) * (Real.log T₀) ^ (-(2 * diskDecayExp lam))) / α ^ 2) +
              Real.sqrt (2 * T₀ ^ (-(3 / 4 : ℝ))) := hsqrt_add
        _ = (2 * Real.sqrt (1 + M_p) * (Real.log T₀) ^ (-diskDecayExp lam)) / α +
              Real.sqrt 2 * T₀ ^ (-(3 / 8 : ℝ)) := by rw [hsqrt_int, hsqrt_T34]
        _ ≤ K_const / α := by dsimp only [K_const]; rw [add_div]; linarith
  have hinv_ii : IntervalIntegrable (fun α : ℝ => K_const / α) volume (1 / Real.log T₀) (1 / 2) := by
    have hc : ContinuousOn (fun α : ℝ => K_const / α) (Set.Icc (1 / Real.log T₀) (1 / 2)) :=
      continuousOn_const.div continuousOn_id fun α hα => (lt_of_lt_of_le (by positivity) hα.1).ne'
    exact hc.intervalIntegrable_of_Icc hinv_le
  have hmono := intervalIntegral.integral_mono_on hinv_le
    (intervalIntegrable_loss2_integrand hRH hTee (fun t ht => ⟨(hB_E t ht).1, (hB_E t ht).2.1⟩))
    hinv_ii hpt_α
  have hint_log : ∫ α in (1 / Real.log T₀)..(1 / 2), K_const / α ≤ K_const * Real.log (Real.log T₀) := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by positivity) (by norm_num)]
    have hK_nn : 0 ≤ K_const := by dsimp only [K_const]; positivity
    have hlog_le : Real.log ((1 / 2 : ℝ) / (1 / Real.log T₀)) ≤ Real.log (Real.log T₀) := by
      apply Real.log_le_log (by positivity)
      rw [div_div_eq_mul_div, div_one]; linarith
    exact mul_le_mul_of_nonneg_left hlog_le hK_nn
  exact hmono.trans hint_log

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `diskDecayExp 1 > 0` and `diskDecayExp 4 = 3 / 4`. -/
example : 0 < diskDecayExp 1 ∧ diskDecayExp 4 = 3 / 4 :=
  ⟨diskDecayExp_pos one_pos, by unfold diskDecayExp; norm_num⟩

end HardGapBarrier1.SubharmonicDisk
