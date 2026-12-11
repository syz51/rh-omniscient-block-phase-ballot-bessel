/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Real.Pi.Bounds
import BallotBessel.ProbEngine.GaussianWalkCore

set_option autoImplicit false

/-!
# Discrete Gaussian Girsanov Tilt & Lévy Reflection (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) core probabilistic tools built on `GaussianWalkCore`:

1. Exact discrete Girsanov Radon–Nikodym identity `walkMeasure_girsanov_tilt` and
   `stdWalkMeasure_girsanov_tilt` (`z ↦ z - μ` tilts `stdWalkMeasure K` by
   `exp(-2 μ S_K(z) - K μ²)`);
2. Genuine discrete Lévy reflection inequality `levy_reflection_inequality`
   (`P(max_{0 ≤ j ≤ k} S_j ≥ a) ≤ 2 P(S_k ≥ a)`);
3. Expected running-maximum bound `lintegral_walkMax_le_sqrt`
   (`E[max_{0 ≤ j ≤ k} S_j] ≤ √k`).
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-- 1D Gaussian Girsanov tilt in `lintegral`: shifting `z ↦ z - μ` multiplies the density of
`N(0, v)` by `exp(-μ z / v - μ² / (2 v))`. -/
lemma lintegral_gaussianReal_sub_const {v : ℝ≥0} (hv : v ≠ 0) (μ : ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g (z - μ) ∂(gaussianReal 0 v) =
      ∫⁻ z, g z * ENNReal.ofReal (Real.exp (-μ * z / (v : ℝ) - μ ^ 2 / (2 * (v : ℝ))))
        ∂(gaussianReal 0 v) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianReal_of_var_ne_zero 0 hv]
  have h1 := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
    (f := gaussianPDF 0 v) (g := fun z => g (z - μ))
    (measurable_gaussianPDF 0 v).aemeasurable
    (hg.comp (measurable_id.sub measurable_const)).aemeasurable
  have h2 := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
    (f := gaussianPDF 0 v)
    (g := fun z => g z * ENNReal.ofReal (Real.exp (-μ * z / (v : ℝ) - μ ^ 2 / (2 * (v : ℝ)))))
    (measurable_gaussianPDF 0 v).aemeasurable
    (hg.mul (ENNReal.measurable_ofReal.comp (by fun_prop))).aemeasurable
  rw [h1, h2]
  change ∫⁻ z, gaussianPDF 0 v z * g (z - μ) =
    ∫⁻ z, gaussianPDF 0 v z * (g z * ENNReal.ofReal (Real.exp (-μ * z / (v : ℝ) - μ ^ 2 / (2 * (v : ℝ)))))
  have hshift := lintegral_sub_right_eq_self (μ := volume)
    (fun z => gaussianPDF 0 v z * g (z - μ)) (-μ)
  rw [← hshift]
  refine lintegral_congr fun z => ?_
  have hsub : z - -μ - μ = z := by ring
  have hadd : z - -μ = z + μ := by ring
  rw [hsub, hadd]
  have hpdf : gaussianPDF 0 v (z + μ) =
      gaussianPDF 0 v z * ENNReal.ofReal (Real.exp (-μ * z / (v : ℝ) - μ ^ 2 / (2 * (v : ℝ)))) := by
    simp only [gaussianPDF, gaussianPDFReal_def]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹), ← Real.exp_add]
    congr 1; congr 1
    field_simp [hvpos.ne']
    ring
  rw [hpdf]
  ring

/-- **Exact Discrete Girsanov Change-of-Measure Theorem (`walkMeasure_girsanov_tilt`):**
For constant variance `v > 0`, any drift `μ : ℝ`, and any measurable `f : (Fin K → ℝ) → ℝ≥0∞`:
`∫⁻ z, f (fun j => z j - μ) ∂walkMeasure = ∫⁻ z, f z * exp(-μ S_K(z) / v - K μ² / (2 v)) ∂walkMeasure`. -/
theorem walkMeasure_girsanov_tilt {K : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (μ : ℝ)
    {f : (Fin K → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (fun j => z j - μ) ∂(walkMeasure fun _ : Fin K => v) =
      ∫⁻ z, f z * ENNReal.ofReal
          (Real.exp (-μ * walkSum z K / (v : ℝ) - (K : ℝ) * μ ^ 2 / (2 * (v : ℝ))))
        ∂(walkMeasure fun _ : Fin K => v) := by
  induction K with
  | zero =>
    have hsub : (fun z : Fin 0 → ℝ => f (fun j => z j - μ)) = f := by
      ext z; congr 1; ext j; exact Fin.elim0 j
    simp [hsub, walkSum_eq_sum]
  | succ K ih =>
    have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    set μ_pi := walkMeasure (fun _ : Fin (K + 1) => v)
    set μ_K := walkMeasure (fun _ : Fin K => v)
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) 0).symm
    have hmp : MeasurePreserving e ((gaussianReal 0 v).prod μ_K) μ_pi := by
      simpa [e, μ_pi, μ_K, walkMeasure] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) => gaussianReal 0 v) 0).symm
    have hm_lhs : Measurable (fun z : Fin (K + 1) → ℝ => f (fun j => z j - μ)) :=
      hf.comp (measurable_pi_iff.mpr fun j => (measurable_pi_apply j).sub measurable_const)
    have hm_rhs : Measurable (fun z : Fin (K + 1) → ℝ =>
        f z * ENNReal.ofReal (Real.exp (-μ * walkSum z (K + 1) / (v : ℝ) -
          ((K + 1 : ℕ) : ℝ) * μ ^ 2 / (2 * (v : ℝ))))) :=
      hf.mul (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (((measurable_const.mul (measurable_walkSum (K + 1))).div_const _).sub measurable_const)))
    have hcomp_lhs := hmp.lintegral_comp_emb e.measurableEmbedding (fun z : Fin (K + 1) → ℝ => f (fun j => z j - μ))
    have hcomp_rhs := hmp.lintegral_comp_emb e.measurableEmbedding (fun z : Fin (K + 1) → ℝ => f z * ENNReal.ofReal
      (Real.exp (-μ * walkSum z (K + 1) / (v : ℝ) - ((K + 1 : ℕ) : ℝ) * μ ^ 2 / (2 * (v : ℝ)))))
    rw [← hcomp_lhs, ← hcomp_rhs]
    rw [lintegral_prod (f := fun a : ℝ × (Fin K → ℝ) => f fun j => e a j - μ)
      (hm_lhs.comp e.measurable).aemeasurable]
    rw [lintegral_prod (f := fun a : ℝ × (Fin K → ℝ) =>
        f (e a) * ENNReal.ofReal (Real.exp (-μ * walkSum (e a) (K + 1) / (v : ℝ) -
          ((K + 1 : ℕ) : ℝ) * μ ^ 2 / (2 * (v : ℝ)))))
      (hm_rhs.comp e.measurable).aemeasurable]
    have hcons_sub : ∀ (x : ℝ) (y : Fin K → ℝ),
        (fun j : Fin (K + 1) => e (x, y) j - μ) = e (x - μ, fun j => y j - μ) := by
      intro x y; ext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [e]
    simp_rw [hcons_sub]
    have hinner : ∀ x : ℝ,
        ∫⁻ y, f (e (x - μ, fun j => y j - μ)) ∂μ_K =
          ∫⁻ y, f (e (x - μ, y)) * ENNReal.ofReal
              (Real.exp (-μ * walkSum y K / (v : ℝ) - (K : ℝ) * μ ^ 2 / (2 * (v : ℝ)))) ∂μ_K := by
      intro x
      exact ih (hf.comp (e.measurable.comp (measurable_const.prodMk measurable_id)))
    simp_rw [hinner]
    have hswap1 : ∫⁻ x, (∫⁻ y, f (e (x - μ, y)) * ENNReal.ofReal
          (Real.exp (-μ * walkSum y K / (v : ℝ) - (K : ℝ) * μ ^ 2 / (2 * (v : ℝ)))) ∂μ_K)
        ∂(gaussianReal 0 v) =
      ∫⁻ y, (∫⁻ x, f (e (x - μ, y)) * ENNReal.ofReal
          (Real.exp (-μ * walkSum y K / (v : ℝ) - (K : ℝ) * μ ^ 2 / (2 * (v : ℝ))))
        ∂(gaussianReal 0 v)) ∂μ_K := by
      refine lintegral_lintegral_swap ?_
      have hm1 : Measurable (fun p : ℝ × (Fin K → ℝ) => f (e (p.1 - μ, p.2))) :=
        hf.comp (e.measurable.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd))
      have hm2 : Measurable (fun p : ℝ × (Fin K → ℝ) => ENNReal.ofReal
          (Real.exp (-μ * walkSum p.2 K / (v : ℝ) - (K : ℝ) * μ ^ 2 / (2 * (v : ℝ))))) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          ((((measurable_const.mul ((measurable_walkSum K).comp measurable_snd)).div_const _).sub measurable_const)))
      exact (hm1.mul hm2).aemeasurable
    rw [hswap1]
    have houter : ∀ y : Fin K → ℝ,
        ∫⁻ x, f (e (x - μ, y)) * ENNReal.ofReal
            (Real.exp (-μ * walkSum y K / (v : ℝ) - (K : ℝ) * μ ^ 2 / (2 * (v : ℝ))))
          ∂(gaussianReal 0 v) =
        ∫⁻ x, f (e (x, y)) * ENNReal.ofReal
            (Real.exp (-μ * walkSum (e (x, y)) (K + 1) / (v : ℝ) -
              ((K + 1 : ℕ) : ℝ) * μ ^ 2 / (2 * (v : ℝ))))
          ∂(gaussianReal 0 v) := by
      intro y
      set w_y := ENNReal.ofReal (Real.exp (-μ * walkSum y K / (v : ℝ) - (K : ℝ) * μ ^ 2 / (2 * (v : ℝ))))
      have hmx1 : Measurable (fun x : ℝ => f (e (x - μ, y))) :=
        hf.comp (e.measurable.comp ((measurable_id.sub measurable_const).prodMk measurable_const))
      have hmx2 : Measurable (fun x : ℝ => f (e (x, y))) :=
        hf.comp (e.measurable.comp (measurable_id.prodMk measurable_const))
      rw [lintegral_mul_const (f := fun x : ℝ => f (e (x - μ, y))) w_y hmx1]
      rw [lintegral_gaussianReal_sub_const hv μ (g := fun x : ℝ => f (e (x, y))) hmx2]
      rw [← lintegral_mul_const (f := fun x : ℝ => f (e (x, y)) *
        ENNReal.ofReal (Real.exp (-μ * x / (v : ℝ) - μ ^ 2 / (2 * (v : ℝ))))) w_y
        (hmx2.mul (ENNReal.measurable_ofReal.comp (by fun_prop)))]
      refine lintegral_congr fun x => ?_
      rw [mul_assoc]
      congr 1
      dsimp [w_y]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      have hsum_e : walkSum (e (x, y)) (K + 1) = x + walkSum y K := by
        rw [walkSum_eq_sum, walkSum_eq_sum, Fin.sum_univ_succ]
        simp [e]
      rw [hsum_e]
      push_cast
      field_simp [hvpos.ne']
      ring
    simp_rw [houter]
    symm
    exact lintegral_lintegral_swap (hm_rhs.comp e.measurable).aemeasurable

/-- Specialization of `walkMeasure_girsanov_tilt` to `stdWalkMeasure K` (`v = 1/2`):
shifting `z ↦ z - μ` gives Radon–Nikodym weight `exp(-2 μ S_K(z) - K μ²)`. -/
theorem stdWalkMeasure_girsanov_tilt {K : ℕ} (μ : ℝ)
    {f : (Fin K → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (fun j => z j - μ) ∂(stdWalkMeasure K) =
      ∫⁻ z, f z * ENNReal.ofReal (Real.exp (-2 * μ * walkSum z K - (K : ℝ) * μ ^ 2))
        ∂(stdWalkMeasure K) := by
  have h := walkMeasure_girsanov_tilt (K := K) (v := (1 / 2 : ℝ≥0)) (by norm_num) μ hf
  unfold stdWalkMeasure
  rw [h]
  refine lintegral_congr fun z => ?_
  congr 3
  have hv : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
  rw [hv]; ring

/-- **Lévy Reflection Inequality** for `stdWalkMeasure K`:
for every `a > 0` and `k ≤ K`, `P(max_{0 ≤ j ≤ k} S_j ≥ a) ≤ 2 * P(S_k ≥ a)`. -/
theorem levy_reflection_inequality {K k : ℕ} (_hk : k ≤ K) {a : ℝ} (ha : 0 < a) :
    stdWalkMeasure K {z | a ≤ walkMax 0 z k} ≤
      2 * stdWalkMeasure K {z | a ≤ walkSum z k} := by
  set E : ℕ → Set (Fin K → ℝ) := fun m =>
    {z | (∀ j < m, walkSum z j < a) ∧ a ≤ walkSum z m}
  have hE_meas : ∀ m, MeasurableSet (E m) := by
    intro m
    have h1 : MeasurableSet {z : Fin K → ℝ | ∀ j ∈ Finset.range m, walkSum z j < a} := by
      have heq : {z : Fin K → ℝ | ∀ j ∈ Finset.range m, walkSum z j < a} =
          ⋂ j ∈ (↑(Finset.range m) : Set ℕ), {z : Fin K → ℝ | walkSum z j < a} := by
        ext z; simp
      rw [heq]
      exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range m)) fun j _ =>
        measurableSet_lt (measurable_walkSum j) measurable_const
    have h1' : {z : Fin K → ℝ | ∀ j < m, walkSum z j < a} =
        {z : Fin K → ℝ | ∀ j ∈ Finset.range m, walkSum z j < a} := by
      ext z; simp [Finset.mem_range]
    rw [show E m = {z | ∀ j < m, walkSum z j < a} ∩ {z | a ≤ walkSum z m} from rfl, h1']
    exact h1.inter (measurableSet_le measurable_const (measurable_walkSum m))
  have hcover : {z : Fin K → ℝ | a ≤ walkMax 0 z k} ⊆ ⋃ m ∈ Finset.Icc 1 k, E m := by
    intro z hz
    have hex : ∃ m ≤ k, a ≤ walkSum z m := by
      by_contra hno
      push Not at hno
      have hlt : walkMax 0 z k < a := by
        unfold walkMax
        rw [Finset.sup'_lt_iff]
        intro j hj
        simpa [driftedWalk] using hno j (by have := Finset.mem_range.mp hj; omega)
      have hz' : a ≤ walkMax 0 z k := hz
      linarith
    classical
    let m := Nat.find hex
    have hm_spec : m ≤ k ∧ a ≤ walkSum z m := Nat.find_spec hex
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have : a ≤ walkSum z 0 := hm0 ▸ hm_spec.2
      rw [walkSum_zero] at this; linarith
    refine mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_spec.1⟩, ?_, hm_spec.2⟩
    intro j hj
    have hnot := Nat.find_min hex hj
    push Not at hnot
    exact hnot (le_trans (le_of_lt hj) hm_spec.1)
  have hdisj : PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) E := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h2.1 m₁ hlt, h1.2]
    · linarith [h1.1 m₂ hgt, h2.2]
  have hrefl : ∀ m ∈ Finset.Icc 1 k,
      stdWalkMeasure K (E m) ≤ 2 * stdWalkMeasure K (E m ∩ {z | a ≤ walkSum z k}) := by
    intro m hm
    have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
    let refl : (Fin K → ℝ) → (Fin K → ℝ) := fun z j => if decide (m ≤ j.val) then -z j else z j
    have hmp : MeasurePreserving refl (stdWalkMeasure K) (stdWalkMeasure K) :=
      stdWalkMeasure_map_sign (K := K) (fun j => decide (m ≤ j.val))
    have hsum_le : ∀ z (j : ℕ), j ≤ m → walkSum (refl z) j = walkSum z j := by
      intro z j hj; unfold walkSum; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < j
      · have hnot : ¬ (m ≤ i.val) := by omega
        simp [hi, refl, hnot]
      · simp [hi]
    have hsum_k : ∀ z, walkSum (refl z) k = 2 * walkSum z m - walkSum z k := by
      intro z; unfold walkSum
      have h1 : ∀ i : Fin K,
          (if i.val < k then refl z i else 0) =
            2 * (if i.val < m then z i else 0) - (if i.val < k then z i else 0) := by
        intro i
        by_cases him : i.val < m
        · have hik : i.val < k := lt_of_lt_of_le him hmk
          have hnot : ¬ (m ≤ i.val) := by omega
          simp [him, hik, refl, hnot]; ring
        · have hge : m ≤ i.val := not_lt.mp him
          by_cases hik : i.val < k
          · simp [him, hik, refl, hge]
          · simp [him, hik]
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsub : E m ⊆ (E m ∩ {z | a ≤ walkSum z k}) ∪ (refl ⁻¹' (E m ∩ {z | a ≤ walkSum z k})) := by
      intro z hz
      by_cases hzk : a ≤ walkSum z k
      · exact Or.inl ⟨hz, hzk⟩
      · right
        refine ⟨⟨fun j hj => ?_, ?_⟩, ?_⟩
        · rw [hsum_le z j (le_of_lt hj)]; exact hz.1 j hj
        · rw [hsum_le z m le_rfl]; exact hz.2
        · show a ≤ walkSum (refl z) k
          rw [hsum_k z]; linarith [hz.2]
    have hmeas_int : MeasurableSet (E m ∩ {z | a ≤ walkSum z k}) :=
      (hE_meas m).inter (measurableSet_le measurable_const (measurable_walkSum k))
    calc stdWalkMeasure K (E m)
        ≤ stdWalkMeasure K ((E m ∩ {z | a ≤ walkSum z k}) ∪
            (refl ⁻¹' (E m ∩ {z | a ≤ walkSum z k}))) := measure_mono hsub
      _ ≤ stdWalkMeasure K (E m ∩ {z | a ≤ walkSum z k}) +
            stdWalkMeasure K (refl ⁻¹' (E m ∩ {z | a ≤ walkSum z k})) := measure_union_le _ _
      _ = 2 * stdWalkMeasure K (E m ∩ {z | a ≤ walkSum z k}) := by
          rw [hmp.measure_preimage hmeas_int.nullMeasurableSet, two_mul]
  calc stdWalkMeasure K {z | a ≤ walkMax 0 z k}
      ≤ stdWalkMeasure K (⋃ m ∈ Finset.Icc 1 k, E m) := measure_mono hcover
    _ = ∑ m ∈ Finset.Icc 1 k, stdWalkMeasure K (E m) :=
        measure_biUnion_finset hdisj (fun m _ => hE_meas m)
    _ ≤ ∑ m ∈ Finset.Icc 1 k, 2 * stdWalkMeasure K (E m ∩ {z | a ≤ walkSum z k}) :=
        Finset.sum_le_sum hrefl
    _ = 2 * ∑ m ∈ Finset.Icc 1 k, stdWalkMeasure K (E m ∩ {z | a ≤ walkSum z k}) := by
        rw [Finset.mul_sum]
    _ = 2 * stdWalkMeasure K (⋃ m ∈ Finset.Icc 1 k, (E m ∩ {z | a ≤ walkSum z k})) := by
        congr 1
        symm
        refine measure_biUnion_finset ?_ fun m _ =>
          (hE_meas m).inter (measurableSet_le measurable_const (measurable_walkSum k))
        intro m₁ h1 m₂ h2 hne
        exact (hdisj h1 h2 hne).mono Set.inter_subset_left Set.inter_subset_left
    _ ≤ 2 * stdWalkMeasure K {z | a ≤ walkSum z k} := by
        gcongr
        exact Set.iUnion₂_subset fun _ _ => Set.inter_subset_right

/-- Expected running maximum bound under `stdWalkMeasure K`:
`∫⁻ z, ofReal (walkMax 0 z k) ∂stdWalkMeasure K ≤ ofReal (√k)` for all `k ≤ K`. -/
theorem lintegral_walkMax_le_sqrt {K k : ℕ} (hk : k ≤ K) :
    ∫⁻ z, ENNReal.ofReal (walkMax 0 z k) ∂(stdWalkMeasure K) ≤ ENNReal.ofReal (Real.sqrt (k : ℝ)) := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : ∀ z : Fin K → ℝ, walkMax 0 z 0 = 0 := fun z => by
      simp [walkMax, driftedWalk, walkSum_zero]
    simp [h0]
  have hpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hanti_tail : Antitone (fun t : ℝ => stdWalkMeasure K {z | t ≤ walkSum z k}) :=
    fun t₁ t₂ hle => measure_mono fun z hz => le_trans hle hz
  have hmeas_tail : Measurable (fun t : ℝ => stdWalkMeasure K {z | t ≤ walkSum z k}) :=
    hanti_tail.measurable
  rw [lintegral_eq_lintegral_meas_le (stdWalkMeasure K)
    (ae_of_all _ fun z => walkMax_nonneg 0 z k) (measurable_walkMax 0 k).aemeasurable]
  have hmono : ∫⁻ t in Ioi (0 : ℝ), stdWalkMeasure K {z | t ≤ walkMax 0 z k} ≤
      ∫⁻ t in Ioi (0 : ℝ), 2 * stdWalkMeasure K {z | t ≤ walkSum z k} :=
    setLIntegral_mono' measurableSet_Ioi fun t ht => levy_reflection_inequality hk ht
  have h2pos : ∫⁻ t in Ioi (0 : ℝ), 2 * stdWalkMeasure K {z | t ≤ walkSum z k} =
      2 * ∫⁻ z, ENNReal.ofReal (max 0 (walkSum z k)) ∂(stdWalkMeasure K) := by
    rw [lintegral_const_mul _ hmeas_tail]
    congr 1
    rw [lintegral_eq_lintegral_meas_le (stdWalkMeasure K)
      (ae_of_all _ fun _ => le_max_left 0 _)
      (measurable_const.max (measurable_walkSum k)).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    congr 1; ext z
    simp only [Set.mem_ofPred_eq, le_max_iff]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · linarith [mem_Ioi.mp ht]
      · exact h
  refine le_trans hmono ?_
  rw [h2pos]
  have hlaw := stdWalkSum_hasLaw hk
  have hpos_int : ∫⁻ z, ENNReal.ofReal (max 0 (walkSum z k)) ∂(stdWalkMeasure K) =
      ∫⁻ x, ENNReal.ofReal (max 0 x) ∂(gaussianReal 0 ((k : ℝ≥0) / 2)) := by
    rw [← hlaw.map_eq]
    exact (lintegral_map (μ := stdWalkMeasure K)
      (f := fun x : ℝ => ENNReal.ofReal (max 0 x))
      (g := fun z : Fin K → ℝ => walkSum z k)
      (ENNReal.measurable_ofReal.comp (measurable_const.max measurable_id))
      (measurable_walkSum k)).symm
  rw [hpos_int]
  have hv_ne : ((k : ℝ≥0) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hk0) (by norm_num)
  have hgauss_pos : ∫⁻ x, ENNReal.ofReal (max 0 x) ∂(gaussianReal 0 ((k : ℝ≥0) / 2)) =
      ENNReal.ofReal (Real.sqrt (k : ℝ) / (2 * Real.sqrt Real.pi)) := by
    rw [gaussianReal_of_var_ne_zero 0 hv_ne]
    rw [lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
      (f := gaussianPDF 0 ((k : ℝ≥0) / 2)) (g := fun x : ℝ => ENNReal.ofReal (max 0 x))
      (measurable_gaussianPDF 0 _).aemeasurable
      (ENNReal.measurable_ofReal.comp (measurable_const.max measurable_id)).aemeasurable]
    have hsplit : ∫⁻ x, gaussianPDF 0 ((k : ℝ≥0) / 2) x * ENNReal.ofReal (max 0 x) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 ((k : ℝ≥0) / 2) x * x) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x => ?_
      by_cases hx : 0 < x
      · simp [Set.indicator_of_mem (mem_Ioi.mpr hx), max_eq_right hx.le,
          gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      · have hle : x ≤ 0 := not_lt.mp hx
        simp [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx), max_eq_left hle]
    change ∫⁻ x, gaussianPDF 0 ((k : ℝ≥0) / 2) x * ENNReal.ofReal (max 0 x) = _
    rw [hsplit]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hpos
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -((Real.sqrt (k : ℝ) / (2 * Real.sqrt Real.pi)) *
          Real.exp (-t ^ 2 / (k : ℝ))))
          (gaussianPDFReal 0 ((k : ℝ≥0) / 2) x * x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => -t ^ 2 / (k : ℝ)) (-2 * x / (k : ℝ)) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        convert (hp.neg).div_const (k : ℝ) using 1; ring
      have hd2 := (hd1.exp.const_mul (Real.sqrt (k : ℝ) / (2 * Real.sqrt Real.pi))).neg
      convert hd2 using 1
      rw [gaussianPDFReal_def]
      have hv_coe : (((k : ℝ≥0) / 2 : ℝ≥0) : ℝ) = (k : ℝ) / 2 := by simp
      rw [hv_coe]
      have hrt : Real.sqrt (2 * Real.pi * ((k : ℝ) / 2)) = Real.sqrt Real.pi * Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
      rw [hrt]
      dsimp only
      have hexp_eq : -(x - 0) ^ 2 / (2 * ((k : ℝ) / 2)) = -x ^ 2 / (k : ℝ) := by ring
      rw [hexp_eq]
      have hksq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      field_simp [hk_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hk_pos).ne']
      rw [hksq]; ring
    have htend : Tendsto (fun t : ℝ => -((Real.sqrt (k : ℝ) / (2 * Real.sqrt Real.pi)) *
        Real.exp (-t ^ 2 / (k : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -t ^ 2 / (k : ℝ)) atTop atBot := by
        have hsq := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hk_pos
        simpa [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hsq
      simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul _).neg
    have hint : IntegrableOn (fun x => gaussianPDFReal 0 ((k : ℝ≥0) / 2) x * x) (Ioi 0) := by
      have hdom := (integrable_abs_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / (k : ℝ) by positivity)).const_mul
        (Real.sqrt (2 * Real.pi * (((k : ℝ≥0) / 2 : ℝ≥0) : ℝ)))⁻¹
      refine hdom.integrableOn.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact ((measurable_gaussianPDFReal 0 _).mul measurable_id).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
          gaussianPDFReal_def]
        have hv_coe : (((k : ℝ≥0) / 2 : ℝ≥0) : ℝ) = (k : ℝ) / 2 := by simp
        rw [hv_coe]
        dsimp only
        have hexp_eq : -(x - 0) ^ 2 / (2 * ((k : ℝ) / 2)) = -(1 / (k : ℝ)) * x ^ 2 := by ring
        rw [hexp_eq]; apply le_of_eq; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        mul_nonneg (gaussianPDFReal_nonneg _ _ _) (le_of_lt hx))]
    congr 1
    simpa using hftc
  rw [hgauss_pos, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hpi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  have h2 : 2 * (Real.sqrt (k : ℝ) / (2 * Real.sqrt Real.pi)) =
      Real.sqrt (k : ℝ) / Real.sqrt Real.pi := by field_simp
  rw [h2]
  exact div_le_self (Real.sqrt_nonneg _) hpi

/-- Concrete non-vacuity witness for `GaussianWalkGirsanov`: at `K = 2`, Lévy reflection bounds
`P(max S_j ≥ 1) ≤ 2 P(S_2 ≥ 1)`, the expected running maximum is `≤ √2`, and the Girsanov tilt
of the constant function `1` integrates to `1`. -/
example :
    stdWalkMeasure 2 {z | (1 : ℝ) ≤ walkMax 0 z 2} ≤ 2 * stdWalkMeasure 2 {z | (1 : ℝ) ≤ walkSum z 2}
    ∧ ∫⁻ z, ENNReal.ofReal (walkMax 0 z 2) ∂(stdWalkMeasure 2) ≤ ENNReal.ofReal (Real.sqrt 2)
    ∧ ∫⁻ z, ENNReal.ofReal (Real.exp (-2 * 1 * walkSum z 2 - (2 : ℝ) * 1 ^ 2)) ∂(stdWalkMeasure 2) = 1 := by
  have h1 := levy_reflection_inequality (K := 2) (k := 2) le_rfl (show (0 : ℝ) < 1 by norm_num)
  have h2 := lintegral_walkMax_le_sqrt (K := 2) (k := 2) le_rfl
  have h3 := (stdWalkMeasure_girsanov_tilt (K := 2) (μ := 1) (f := fun _ => (1 : ℝ≥0∞)) measurable_const).symm
  simp only [one_mul, lintegral_const, measure_univ] at h3
  exact ⟨h1, by simpa using h2, h3⟩

end BallotBessel.ProbEngine
