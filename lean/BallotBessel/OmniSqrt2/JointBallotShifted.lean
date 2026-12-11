/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.BallotFirstPassage
import BallotBessel.ProbEngine.ThreeHalvesConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Shifted-Start Discrete Ballot Tail Bound

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
shifted-start ballot bound for `B22BallotBesselKhas.stdWalkMeasure`:
1. **`discrete_excursion_unit_bin_lower_bound`:** By cyclic shift invariance
   (`cyclic_shift_strict_pos_exists`) and `stdWalkSum_hasLaw`, for every `k ≥ 1`:
   `P_0(∀ m ∈ [1, k], S_m > 0 ∧ S_k ∈ (0, 1]) ≥ exp(-1) / (√π k^{3/2})`.
2. **`discrete_ballot_shifted_start_tail_bound`:** Prepending `m_s = 4 * (⌊x⌋₊ + 1)` steps tilted
   by `μ = 1/4` via `stdWalkMeasure_girsanov_tilt` and applying `discrete_ballot_tail_bound` on
   length `n + m_s` yields the exact Gaussian shifted-start ballot bound with zero loss in the
   Gaussian exponent `-y² / (n + m_s)`:
   `P_x(∀ j ∈ [1, n], x + S_j > 0 ∧ x + S_n ∈ [y, y+1)) ≤ 60000 (s+1)^{3/2} e^{s/4} ((y + 2 + √(n + m_s)) / (n + m_s)^{3/2}) exp(-y² / (n + m_s))`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Unit-Bin Discrete Excursion Lower Bound -/

/-- **Unit-Bin Discrete Excursion Lower Bound (`discrete_excursion_unit_bin_lower_bound`):**
For every `k ≥ 1`,
`P_0(∀ m ∈ [1, k], S_m > 0 ∧ S_k ∈ (0, 1]) ≥ exp(-1) / (√π k^{3/2})`. -/
theorem discrete_excursion_unit_bin_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    ENNReal.ofReal (Real.exp (-1) / (Real.sqrt Real.pi * (k : ℝ) ^ (3 / 2 : ℝ))) ≤
      stdWalkMeasure k {z | (∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m) ∧ walkSum z k ∈ Ioc 0 1} := by
  set PosSet : Set (Fin k → ℝ) := {z | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m}
  set E : Set (Fin k → ℝ) := PosSet ∩ {z | walkSum z k ∈ Ioc 0 1}
  have hPos_meas : MeasurableSet PosSet := by
    have hEq : PosSet = {z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < (0 : ℝ) + walkSum z m} := by
      ext z; simp [PosSet]
    rw [hEq]; exact measurableSet_all_pos k 0
  have hE_meas : MeasurableSet E := hPos_meas.inter (measurableSet_Ioc.preimage (measurable_walkSum k))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Cyclic shift covering gives `P(S_k ∈ (0, 1]) ≤ k * P(E)`
  have hcyc : stdWalkMeasure k {z | walkSum z k ∈ Ioc 0 1} ≤ (k : ℝ≥0∞) * stdWalkMeasure k E := by
    have hcover : {z : Fin k → ℝ | walkSum z k ∈ Ioc 0 1} ⊆
        ⋃ r : Fin k, (fun z => fun j => z (cyclicShiftPerm k r j)) ⁻¹' E := by
      intro z hz
      obtain ⟨r, hr⟩ := cyclic_shift_strict_pos_exists hk z hz.1
      refine Set.mem_iUnion.mpr ⟨r, hr, ?_⟩
      have htot : walkSum (fun j => z (cyclicShiftPerm k r j)) k = walkSum z k := by
        rw [walkSum_eq_sum, walkSum_eq_sum]
        exact Fintype.sum_equiv (cyclicShiftPerm k r) _ _ fun _ => rfl
      change walkSum (fun j => z (cyclicShiftPerm k r j)) k ∈ Ioc 0 1
      rw [htot]; exact hz
    calc stdWalkMeasure k {z | walkSum z k ∈ Ioc 0 1}
        ≤ stdWalkMeasure k (⋃ r : Fin k, (fun z => fun j => z (cyclicShiftPerm k r j)) ⁻¹' E) :=
          measure_mono hcover
      _ ≤ ∑ r : Fin k, stdWalkMeasure k ((fun z => fun j => z (cyclicShiftPerm k r j)) ⁻¹' E) :=
          measure_iUnion_fintype_le _ _
      _ = ∑ _r : Fin k, stdWalkMeasure k E := Finset.sum_congr rfl fun r _ =>
          (stdWalkMeasure_map_perm (cyclicShiftPerm k r)).measure_preimage hE_meas.nullMeasurableSet
      _ = (k : ℝ≥0∞) * stdWalkMeasure k E := by simp
  -- Step 2: Gaussian density lower bound on `(0, 1]`
  have hgauss_lb : ENNReal.ofReal (Real.exp (-1) / (Real.sqrt Real.pi * Real.sqrt (k : ℝ))) ≤
      stdWalkMeasure k {z | walkSum z k ∈ Ioc 0 1} := by
    have hlaw := stdWalkSum_hasLaw (K := k) (k := k) le_rfl
    have hv_ne : (((k : ℕ) : ℝ≥0) / 2 : ℝ≥0) ≠ 0 := by
      have : (0 : ℝ) < ((k : ℕ) : ℝ) / 2 := by positivity
      intro h0
      have := congrArg NNReal.toReal h0
      simp at this; linarith
    have hmap : stdWalkMeasure k {z | walkSum z k ∈ Ioc 0 1} =
        gaussianReal 0 (((k : ℕ) : ℝ≥0) / 2) (Ioc 0 1) := by
      rw [← hlaw.map_eq, Measure.map_apply (measurable_walkSum k) measurableSet_Ioc]; rfl
    rw [hmap, gaussianReal_apply_eq_integral 0 hv_ne]
    apply ENNReal.ofReal_le_ofReal
    have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
        Real.exp (-1) / (Real.sqrt Real.pi * Real.sqrt (k : ℝ)) ≤
          gaussianPDFReal 0 (((k : ℕ) : ℝ≥0) / 2) t := fun t ht => by
      unfold gaussianPDFReal
      have hv : ((((k : ℕ) : ℝ≥0) / 2 : ℝ≥0) : ℝ) = (k : ℝ) / 2 := by simp
      rw [hv, sub_zero]
      have hden : Real.sqrt (2 * Real.pi * ((k : ℝ) / 2)) = Real.sqrt Real.pi * Real.sqrt (k : ℝ) := by
        rw [show 2 * Real.pi * ((k : ℝ) / 2) = Real.pi * (k : ℝ) by ring, Real.sqrt_mul Real.pi_pos.le]
      rw [hden, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hdiv : t ^ 2 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (ht2.trans hk1)
      have hexp_eq : -t ^ 2 / (2 * ((k : ℝ) / 2)) = -(t ^ 2 / (k : ℝ)) := by field_simp [hk_pos.ne']
      linarith
    have hm := setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_gaussianPDFReal 0 _).integrableOn measurableSet_Ioc hpt
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul] at hm
    exact hm
  -- Step 3: Divide by `k`
  have hk_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hk_ne0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hmul_le : ENNReal.ofReal (Real.exp (-1) / (Real.sqrt Real.pi * Real.sqrt (k : ℝ))) ≤
      (k : ℝ≥0∞) * stdWalkMeasure k E := hgauss_lb.trans hcyc
  have hdiv : ENNReal.ofReal (Real.exp (-1) / (Real.sqrt Real.pi * (k : ℝ) ^ (3 / 2 : ℝ))) =
      ENNReal.ofReal (Real.exp (-1) / (Real.sqrt Real.pi * Real.sqrt (k : ℝ))) / (k : ℝ≥0∞) := by
    rw [show (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) from (ENNReal.ofReal_natCast k).symm,
      ← ENNReal.ofReal_div_of_pos hk_pos]
    congr 1
    have hpow : (k : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (k : ℝ) * (k : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hk_pos.ne']; norm_num
    rw [hpow]; ring
  rw [hdiv]
  exact ENNReal.div_le_of_le_mul (by rw [mul_comm (stdWalkMeasure k _)]; exact hmul_le)

/-! ## 2. Shifted-Start Discrete Ballot Tail Bound via `μ = 1/4` Prepending -/

private lemma ballot_tail_pos_direction {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 0 ≤ y) :
    stdWalkMeasure N {z | (∀ m ∈ Finset.Icc 1 N, 0 < walkSum z m) ∧ walkSum z N ∈ Ico y (y + 1)} ≤
      ENNReal.ofReal (64 * ((y + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) *
        Real.exp (-y ^ 2 / (N : ℝ))) := by
  set G : Set (Fin N → ℝ) := {z | (∀ m ∈ Finset.Icc 1 N, 0 < walkSum z m) ∧ walkSum z N ∈ Ico y (y + 1)}
  set F : Set (Fin N → ℝ) := {z | (∀ j < N, walkSum z j < walkSum z N) ∧ walkSum z N ∈ Ico y (y + 1)}
  have hG_meas : MeasurableSet G := by
    have h1 : MeasurableSet {z : Fin N → ℝ | ∀ m ∈ Finset.Icc 1 N, 0 < walkSum z m} := by
      have heq : {z : Fin N → ℝ | ∀ m ∈ Finset.Icc 1 N, 0 < walkSum z m} =
          {z : Fin N → ℝ | ∀ m ∈ Finset.Icc 1 N, 0 < (0 : ℝ) + walkSum z m} := by ext z; simp
      rw [heq]; exact measurableSet_all_pos N 0
    exact h1.inter (measurableSet_Ico.preimage (measurable_walkSum N))
  have hmp := stdWalkMeasure_map_perm (K := N) Fin.revPerm
  have hpre : (fun z : Fin N → ℝ => fun j => z (Fin.revPerm j)) ⁻¹' G = F := by
    ext z
    have hsum_rev : ∀ m ≤ N, walkSum (fun j => z (Fin.revPerm j)) m = walkSum z N - walkSum z (N - m) := by
      intro m hm
      have hsub : walkSum z N - walkSum z (N - m) = ∑ i : Fin N, if N - m ≤ i.val then z i else 0 := by
        rw [walkSum_eq_sum]; unfold walkSum; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val < N - m
        · have hnot : ¬ (N - m ≤ i.val) := by omega
          simp [hi, hnot]
        · have hge : N - m ≤ i.val := by omega
          simp [hi, hge]
      rw [hsub]; unfold walkSum
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
      have hrv : (Fin.revPerm i).val = N - (i.val + 1) := Fin.val_rev i
      have hiff : i.val < m ↔ N - m ≤ (Fin.revPerm i).val := by rw [hrv]; omega
      simp [hiff]
    simp only [Set.mem_preimage, G, F, Set.mem_ofPred_eq]
    have hsk := hsum_rev N le_rfl
    rw [Nat.sub_self, walkSum_zero, sub_zero] at hsk
    rw [hsk]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h j hj
      have hm : N - j ∈ Finset.Icc 1 N := by rw [Finset.mem_Icc]; omega
      have := h (N - j) hm
      rw [hsum_rev (N - j) (by omega), show N - (N - j) = j by omega] at this
      linarith
    · intro h m hm
      have hm' := Finset.mem_Icc.mp hm
      rw [hsum_rev m hm'.2]
      linarith [h (N - m) (by omega)]
  have hrev_eq : stdWalkMeasure N G = stdWalkMeasure N F := by
    rw [← hpre, hmp.measure_preimage hG_meas.nullMeasurableSet]
  rw [hrev_eq]; exact discrete_ballot_tail_bound hN hy

/-- **Shifted-Start Discrete Ballot Tail Bound (`discrete_ballot_shifted_start_tail_bound`):**
For every `n ≥ 1`, `x ≥ 0`, and `y ≥ 0`, setting `s := ⌊x⌋₊` and `m_s := 4 * (s + 1)`:
`P_x(∀ j ∈ [1, n], x + S_j > 0 ∧ x + S_n ∈ [y, y + 1)) ≤ 60000 (s + 1)^{3/2} exp(s / 4) * ((y + 2 + √(n + m_s)) / (n + m_s)^{3/2}) * exp(-y² / (n + m_s))`. -/
theorem discrete_ballot_shifted_start_tail_bound {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let s : ℕ := ⌊x⌋₊
    let m_s : ℕ := 4 * (s + 1)
    stdWalkMeasure n {z | (∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j) ∧
        x + walkSum z n ∈ Ico y (y + 1)} ≤
      ENNReal.ofReal (60000 * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.exp ((s : ℝ) / 4) *
        (((y + 2) + Real.sqrt ((n + m_s : ℕ) : ℝ)) / (((n + m_s : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
        Real.exp (-y ^ 2 / ((n + m_s : ℕ) : ℝ))) := by
  intro s m_s
  have hm_pos : 1 ≤ m_s := by dsimp [m_s]; omega
  set N : ℕ := m_s + n
  have hN_eq : N = n + m_s := Nat.add_comm m_s n
  have hN_ge : 1 ≤ N := by omega
  have hs_le : (s : ℝ) ≤ x := Nat.floor_le hx
  have hx_lt : x < (s : ℝ) + 1 := Nat.lt_floor_add_one x
  -- Step 1: Lower bound `P(E_pre)` where `E_pre = {∀ j ∈ [1, m_s], S_j > 0 ∧ S_{m_s} ∈ (s+1, s+2]}`
  set E_pre : Set (Fin m_s → ℝ) :=
    {w | (∀ j ∈ Finset.Icc 1 m_s, 0 < walkSum w j) ∧ walkSum w m_s ∈ Ioc ((s : ℝ) + 1) ((s : ℝ) + 2)}
  have hEpre_meas : MeasurableSet E_pre := by
    have h1 : MeasurableSet {w : Fin m_s → ℝ | ∀ j ∈ Finset.Icc 1 m_s, 0 < walkSum w j} := by
      have heq : {w : Fin m_s → ℝ | ∀ j ∈ Finset.Icc 1 m_s, 0 < walkSum w j} =
          {w : Fin m_s → ℝ | ∀ j ∈ Finset.Icc 1 m_s, 0 < (0 : ℝ) + walkSum w j} := by ext w; simp
      rw [heq]; exact measurableSet_all_pos m_s 0
    exact h1.inter (measurableSet_Ioc.preimage (measurable_walkSum m_s))
  set E0 : Set (Fin m_s → ℝ) :=
    {u | (∀ j ∈ Finset.Icc 1 m_s, 0 < walkSum u j) ∧ walkSum u m_s ∈ Ioc 0 1}
  have hE0_meas : MeasurableSet E0 := by
    have h1 : MeasurableSet {u : Fin m_s → ℝ | ∀ j ∈ Finset.Icc 1 m_s, 0 < walkSum u j} := by
      have heq : {u : Fin m_s → ℝ | ∀ j ∈ Finset.Icc 1 m_s, 0 < walkSum u j} =
          {u : Fin m_s → ℝ | ∀ j ∈ Finset.Icc 1 m_s, 0 < (0 : ℝ) + walkSum u j} := by ext u; simp
      rw [heq]; exact measurableSet_all_pos m_s 0
    exact h1.inter (measurableSet_Ioc.preimage (measurable_walkSum m_s))
  have hEpre_lb : ENNReal.ofReal (Real.exp (-7 / 4) * Real.exp (-((s : ℝ) / 4)) /
      (8 * Real.sqrt Real.pi * ((s : ℝ) + 1) ^ (3 / 2 : ℝ))) ≤ stdWalkMeasure m_s E_pre := by
    have hgirs := stdWalkMeasure_girsanov_tilt (K := m_s) (1 / 4 : ℝ)
      (f := fun u => E_pre.indicator (fun _ => (1 : ℝ≥0∞)) (fun j => u j + (1 / 4 : ℝ)))
      ((measurable_const.indicator hEpre_meas).comp
        (measurable_pi_iff.mpr fun j => (measurable_pi_apply j).add measurable_const))
    have hcancel : (fun w : Fin m_s → ℝ => E_pre.indicator (fun _ => (1 : ℝ≥0∞)) (fun j => (w j - 1 / 4) + 1 / 4)) =
        E_pre.indicator (fun _ => (1 : ℝ≥0∞)) := by ext w; congr 1; ext j; ring
    rw [hcancel, lintegral_indicator_const hEpre_meas, one_mul] at hgirs
    rw [hgirs]
    have hpt : ∀ u : Fin m_s → ℝ,
        E0.indicator (fun _ => ENNReal.ofReal (Real.exp (-3 / 4) * Real.exp (-((s : ℝ) / 4)))) u ≤
        E_pre.indicator (fun _ => (1 : ℝ≥0∞)) (fun j => u j + (1 / 4 : ℝ)) *
          ENNReal.ofReal (Real.exp (-2 * (1 / 4 : ℝ) * walkSum u m_s - (m_s : ℝ) * (1 / 4 : ℝ) ^ 2)) := fun u => by
      by_cases hu : u ∈ E0
      · have hshift_sum : ∀ j ≤ m_s, walkSum (fun i => u i + (1 / 4 : ℝ)) j = walkSum u j + (j : ℝ) / 4 := by
          intro j hj
          unfold walkSum
          have h1 : ∀ i : Fin m_s, (if i.val < j then u i + (1 / 4 : ℝ) else 0) =
              (if i.val < j then u i else 0) + (if i.val < j then (1 / 4 : ℝ) else 0) := fun i => by split_ifs <;> ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter fun i : Fin m_s => i.val < j).card = j := by
            have hbij : (Finset.univ.filter fun i : Fin m_s => i.val < j) =
                (Finset.range j).attach.image (fun a => ⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) hj⟩) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun h => ⟨i.1, h, Fin.ext rfl⟩, fun ⟨a, ha, hia⟩ => by rw [← hia]; exact ha⟩
            rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
          rw [hcard]; ring
        have hmem_pre : (fun i => u i + (1 / 4 : ℝ)) ∈ E_pre := by
          refine ⟨fun j hj => ?_, ?_⟩
          · have hj' := Finset.mem_Icc.mp hj
            rw [hshift_sum j hj'.2]; linarith [hu.1 j hj, show (0 : ℝ) ≤ (j : ℝ) / 4 by positivity]
          · rw [hshift_sum m_s le_rfl]
            have hms_cast : (m_s : ℝ) / 4 = (s : ℝ) + 1 := by dsimp [m_s]; push_cast; ring
            rw [hms_cast]; exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hmem_pre, one_mul]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hms_cast : (m_s : ℝ) = 4 * ((s : ℝ) + 1) := by dsimp [m_s]; push_cast; ring
        rw [hms_cast]; linarith [hu.2.2]
      · rw [Set.indicator_of_notMem hu]; exact bot_le
    calc ENNReal.ofReal (Real.exp (-7 / 4) * Real.exp (-((s : ℝ) / 4)) /
            (8 * Real.sqrt Real.pi * ((s : ℝ) + 1) ^ (3 / 2 : ℝ)))
        = ENNReal.ofReal (Real.exp (-3 / 4) * Real.exp (-((s : ℝ) / 4))) *
            ENNReal.ofReal (Real.exp (-1) / (Real.sqrt Real.pi * (m_s : ℝ) ^ (3 / 2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hms_pow : (m_s : ℝ) ^ (3 / 2 : ℝ) = 8 * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) := by
            have hms_eq : (m_s : ℝ) = 4 * ((s : ℝ) + 1) := by dsimp [m_s]; push_cast; ring
            have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            rw [hms_eq, Real.mul_rpow (by norm_num) (by positivity), h4]
          rw [hms_pow, show Real.exp (-7 / 4) = Real.exp (-3 / 4) * Real.exp (-1) by rw [← Real.exp_add]; norm_num]
          ring
      _ ≤ ENNReal.ofReal (Real.exp (-3 / 4) * Real.exp (-((s : ℝ) / 4))) * stdWalkMeasure m_s E0 := by
          gcongr; exact discrete_excursion_unit_bin_lower_bound hm_pos
      _ = ∫⁻ u, E0.indicator (fun _ => ENNReal.ofReal (Real.exp (-3 / 4) * Real.exp (-((s : ℝ) / 4)))) u
            ∂(stdWalkMeasure m_s) := (lintegral_indicator_const hE0_meas _).symm
      _ ≤ _ := lintegral_mono hpt
  -- Step 2: Concatenate `E_pre` with `E_suf` via `stdWalkMeasure_split_mp`
  set E_suf : Set (Fin n → ℝ) :=
    {z | (∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j) ∧ x + walkSum z n ∈ Ico y (y + 1)}
  have hEsuf_meas : MeasurableSet E_suf :=
    (measurableSet_all_pos n x).inter (measurableSet_Ico.preimage (measurable_const.add (measurable_walkSum n)))
  set Big : Set (Fin N → ℝ) :=
    {v | (∀ m ∈ Finset.Icc 1 N, 0 < walkSum v m) ∧ walkSum v N ∈ Ico y (y + 3)}
  have hBig_meas : MeasurableSet Big := by
    have h1 : MeasurableSet {v : Fin N → ℝ | ∀ m ∈ Finset.Icc 1 N, 0 < walkSum v m} := by
      have heq : {v : Fin N → ℝ | ∀ m ∈ Finset.Icc 1 N, 0 < walkSum v m} =
          {v : Fin N → ℝ | ∀ m ∈ Finset.Icc 1 N, 0 < (0 : ℝ) + walkSum v m} := by ext v; simp
      rw [heq]; exact measurableSet_all_pos N 0
    exact h1.inter (measurableSet_Ico.preimage (measurable_walkSum N))
  have hmN : m_s ≤ N := by omega
  have hNsub : N - m_s = n := by omega
  set ec : (Fin (N - m_s) → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (finCongr hNsub)
  set e : (Fin m_s → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin N → ℝ) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) ec.symm).trans (splitMeasEquiv (K := N) (k := m_s) hmN)
  have hsum_ec : ∀ (z : Fin n → ℝ) (j : ℕ), walkSum (ec.symm z) j = walkSum z j := by
    intro z j; unfold walkSum
    refine Fintype.sum_equiv (finCongr hNsub) _ _ fun i => ?_
    have hv : ec.symm z i = z (finCongr hNsub i) := by
      change (Equiv.piCongrLeft (fun _ : Fin n => ℝ) (finCongr hNsub)).symm z i = _
      simp [Equiv.piCongrLeft_symm_apply]
    rw [hv]; simp
  have hsub_prod : E_pre ×ˢ E_suf ⊆ e ⁻¹' Big := by
    rintro ⟨w, z⟩ ⟨hw, hz⟩
    refine ⟨fun m hm => ?_, ?_⟩
    · have hm' := Finset.mem_Icc.mp hm
      by_cases hle : m ≤ m_s
      · change 0 < walkSum (splitMeasEquiv hmN (w, ec.symm z)) m
        rw [walkSum_split_le hmN w (ec.symm z) hle]
        exact hw.1 m (Finset.mem_Icc.mpr ⟨hm'.1, hle⟩)
      · push Not at hle
        have hj_in : m - m_s ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        change 0 < walkSum (splitMeasEquiv hmN (w, ec.symm z)) m
        have hadd := walkSum_split_add hmN w (ec.symm z) (m - m_s)
        rw [show m_s + (m - m_s) = m by omega] at hadd
        rw [hadd, hsum_ec z (m - m_s)]
        linarith [hw.2.1, hz.1 (m - m_s) hj_in]
    · change walkSum (splitMeasEquiv hmN (w, ec.symm z)) N ∈ Ico y (y + 3)
      have hadd := walkSum_split_add hmN w (ec.symm z) n
      rw [show m_s + n = N by rfl] at hadd
      rw [hadd, hsum_ec z n]
      exact ⟨by linarith [hw.2.1, hz.2.1], by linarith [hw.2.2, hz.2.2]⟩
  have hprod_le : stdWalkMeasure m_s E_pre * stdWalkMeasure n E_suf ≤ stdWalkMeasure N Big := by
    have hmp_split := stdWalkMeasure_split_mp (K := N) (k := m_s) hmN
    have hmp_c : MeasurePreserving ec (stdWalkMeasure (N - m_s)) (stdWalkMeasure n) := by
      unfold ec stdWalkMeasure walkMeasure
      exact measurePreserving_piCongrLeft (fun _ : Fin n => gaussianReal 0 (1 / 2 : ℝ≥0)) (finCongr hNsub)
    have hmp_e : MeasurePreserving e ((stdWalkMeasure m_s).prod (stdWalkMeasure n)) (stdWalkMeasure N) :=
      hmp_split.comp ((MeasurePreserving.id _).prod hmp_c.symm)
    rw [← Measure.prod_prod, ← hmp_e.measure_preimage hBig_meas.nullMeasurableSet]
    exact measure_mono hsub_prod
  -- Step 3: Upper bound `P(Big)` by 3 applications of `ballot_tail_pos_direction`
  have hBig_ub : stdWalkMeasure N Big ≤
      ENNReal.ofReal (192 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) *
        Real.exp (-y ^ 2 / (N : ℝ))) := by
    have hcov : Big ⊆
        {v | (∀ m ∈ Finset.Icc 1 N, 0 < walkSum v m) ∧ walkSum v N ∈ Ico y (y + 1)} ∪
        ({v | (∀ m ∈ Finset.Icc 1 N, 0 < walkSum v m) ∧ walkSum v N ∈ Ico (y + 1) (y + 2)} ∪
         {v | (∀ m ∈ Finset.Icc 1 N, 0 < walkSum v m) ∧ walkSum v N ∈ Ico (y + 2) (y + 3)}) := by
      intro v ⟨hpos, hlo, hhi⟩
      by_cases h1 : walkSum v N < y + 1
      · exact Or.inl ⟨hpos, hlo, h1⟩
      · by_cases h2 : walkSum v N < y + 2
        · exact Or.inr (Or.inl ⟨hpos, by linarith, h2⟩)
        · exact Or.inr (Or.inr ⟨hpos, by linarith, hhi⟩)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb0 := ballot_tail_pos_direction hN_ge hy
    have hb1 := ballot_tail_pos_direction hN_ge (show 0 ≤ y + 1 by linarith)
    rw [show y + 1 + 1 = y + 2 by ring] at hb1
    have hb2 := ballot_tail_pos_direction hN_ge (show 0 ≤ y + 2 by linarith)
    rw [show y + 2 + 1 = y + 3 by ring] at hb2
    have hle0 : 64 * ((y + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ)) ≤
        64 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ)) := by
      gcongr; linarith
    have hle1 : 64 * (((y + 1) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-(y + 1) ^ 2 / (N : ℝ)) ≤
        64 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by norm_num))
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) hN_pos.le)) (Real.exp_pos _).le (by positivity)
    have hle2 : 64 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-(y + 2) ^ 2 / (N : ℝ)) ≤
        64 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ)) := by
      refine mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) hN_pos.le)) (by positivity)
    calc stdWalkMeasure N Big
        ≤ stdWalkMeasure N _ := measure_mono hcov
      _ ≤ stdWalkMeasure N _ + (stdWalkMeasure N _ + stdWalkMeasure N _) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ ENNReal.ofReal (64 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ))) +
          (ENNReal.ofReal (64 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ))) +
           ENNReal.ofReal (64 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ)))) :=
          add_le_add (hb0.trans (ENNReal.ofReal_le_ofReal hle0))
            (add_le_add (hb1.trans (ENNReal.ofReal_le_ofReal hle1)) (hb2.trans (ENNReal.ofReal_le_ofReal hle2)))
      _ = ENNReal.ofReal (192 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) *
            Real.exp (-y ^ 2 / (N : ℝ))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- Step 4: Divide `P(Big)` by `P(E_pre)`
  set p_lb : ℝ := Real.exp (-7 / 4) * Real.exp (-((s : ℝ) / 4)) / (8 * Real.sqrt Real.pi * ((s : ℝ) + 1) ^ (3 / 2 : ℝ))
  have hp_pos : 0 < p_lb := by dsimp [p_lb]; positivity
  have hmul : ENNReal.ofReal p_lb * stdWalkMeasure n E_suf ≤
      ENNReal.ofReal (192 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) *
        Real.exp (-y ^ 2 / (N : ℝ))) :=
    (mul_le_mul_left hEpre_lb _).trans (hprod_le.trans hBig_ub)
  have hdiv : stdWalkMeasure n E_suf ≤
      ENNReal.ofReal (192 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) *
        Real.exp (-y ^ 2 / (N : ℝ)) / p_lb) := by
    rw [ENNReal.ofReal_div_of_pos hp_pos]
    exact ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hp_pos).ne') (Or.inl ENNReal.ofReal_ne_top) |>.mpr
      (by rwa [mul_comm])
  refine hdiv.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← hN_eq]
  have hconst : 192 * (8 * Real.sqrt Real.pi * Real.exp (7 / 4)) ≤ 60000 := by
    have hpi : Real.sqrt Real.pi ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    have he74 : Real.exp (7 / 4 : ℝ) ≤ 9 := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp (7 / 4 : ℝ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
        _ = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
        _ = 9 := by norm_num
    nlinarith [Real.sqrt_nonneg Real.pi, Real.exp_pos (7 / 4 : ℝ)]
  have hrew : 192 * (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ)) / p_lb =
      (192 * (8 * Real.sqrt Real.pi * Real.exp (7 / 4))) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.exp ((s : ℝ) / 4) *
        (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ)) := by
    dsimp only [p_lb]
    rw [div_div_eq_mul_div, div_eq_mul_inv, mul_inv,
      show (-7 : ℝ) / 4 = -(7 / 4) by norm_num, Real.exp_neg, Real.exp_neg, inv_inv, inv_inv]
    ring
  rw [hrew]
  have hfac_nn : 0 ≤ ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.exp ((s : ℝ) / 4) *
      (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ)) := by positivity
  calc (192 * (8 * Real.sqrt Real.pi * Real.exp (7 / 4))) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.exp ((s : ℝ) / 4) *
          (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ))
      = (192 * (8 * Real.sqrt Real.pi * Real.exp (7 / 4))) * (((s : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.exp ((s : ℝ) / 4) *
          (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ))) := by ring
    _ ≤ 60000 * (((s : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.exp ((s : ℝ) / 4) *
          (((y + 2) + Real.sqrt (N : ℝ)) / ((N : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hconst hfac_nn
    _ = _ := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `JointBallotShifted`: exercises
`discrete_excursion_unit_bin_lower_bound` at `k = 4` and
`discrete_ballot_shifted_start_tail_bound` at `n = 10`, `x = 1`, `y = 2`. -/
example :
    ENNReal.ofReal (Real.exp (-1) / (Real.sqrt Real.pi * ((4 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) ≤
      stdWalkMeasure 4 {z | (∀ m ∈ Finset.Icc 1 4, 0 < walkSum z m) ∧ walkSum z 4 ∈ Ioc 0 1} ∧
    stdWalkMeasure 10 {z | (∀ j ∈ Finset.Icc 1 10, 0 < (1 : ℝ) + walkSum z j) ∧
        (1 : ℝ) + walkSum z 10 ∈ Ico 2 (2 + 1)} ≤
      ENNReal.ofReal (60000 * ((⌊(1 : ℝ)⌋₊ : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.exp ((⌊(1 : ℝ)⌋₊ : ℝ) / 4) *
        (((2 + 2) + Real.sqrt ((10 + 4 * (⌊(1 : ℝ)⌋₊ + 1) : ℕ) : ℝ)) /
          (((10 + 4 * (⌊(1 : ℝ)⌋₊ + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
        Real.exp (-(2 : ℝ) ^ 2 / ((10 + 4 * (⌊(1 : ℝ)⌋₊ + 1) : ℕ) : ℝ))) :=
  ⟨discrete_excursion_unit_bin_lower_bound (k := 4) (by decide),
   discrete_ballot_shifted_start_tail_bound (n := 10) (x := (1 : ℝ)) (y := (2 : ℝ))
     (by decide) zero_le_one (by norm_num)⟩

end BallotBessel.OmniSqrt2
