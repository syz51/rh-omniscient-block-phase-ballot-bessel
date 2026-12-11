/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.LastExitPieces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Depth-`m` Last-Exit `k_last = k` Gaussian Master Bound

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Combines `KolmogorovSmoothing` and `LastExitPieces` to prove `gaussian_last_exit_depth_m_sum_bound`:
for every `K ≥ 10 ^ 7`, `M_cut : ℕ`, and `y₀ ≥ √(2 K) + 42`,
`∑_{m=0}^{M_cut} (m + 1)² e^{-2m} ∑_{k=1}^K e^k ∫ z, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)`
`≤ (2 ^ 110 * exp 168) * (M_cut + 90) ^ 13 * (log (K + 2)) ^ 4 * (√K exp(-(y₀ - 42)² / K) + 1 / K)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real Finset MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine
  (stdWalkMeasure walkSum driftedWalk walkMax walkSum_zero walkMax_ge
   measurable_walkSum measurable_driftedWalk stdWalkMeasure_split_mp
   splitMeasEquiv walkSum_split_le walkSum_split_add sum_inv_three_halves_le)

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma lintegral_sum_finset {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_lastExitHat_le_split {K k m : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {y : ℝ} (hy : 0 < y) :
    let occ_pre : ∀ kStar, (Fin kStar → ℝ) → ℝ := fun kStar z₁ =>
      (((Finset.range (kStar + 1)).filter (fun j => driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z₁ j)).card : ℝ)
    let E_dr : ∀ kStar, Set (Fin kStar → ℝ) := fun kStar =>
      {z₁ | (∀ j ∈ Finset.range kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar) ∧ y ≤ driftedWalk 1 z₁ kStar}
    let occ_post : ∀ s, (Fin s → ℝ) → ℝ := fun s z₂ =>
      (((Finset.Icc 1 s).filter (fun j => -((m : ℝ) + 83) ≤ driftedWalk 1 z₂ j)).card : ℝ)
    let E_post : ∀ s, Set (Fin s → ℝ) := fun s =>
      {z₂ | (∀ j ∈ Finset.Icc 1 s, driftedWalk 1 z₂ j < 1) ∧ -((m : ℝ) + 83) ≤ driftedWalk 1 z₂ s}
    ENNReal.ofReal (Real.exp (k : ℝ)) *
      ∫⁻ z, ENNReal.ofReal (lastExitHat K k m (y + 42) z) ∂(stdWalkMeasure K) ≤
      ∑ kStar ∈ Finset.Icc 1 k,
        (ENNReal.ofReal (Real.exp (kStar : ℝ)) *
          ∫⁻ z₁, (E_dr kStar).indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre kStar z₁) ^ 2)) z₁
            ∂(stdWalkMeasure kStar)) *
        (if kStar = k then (1 : ℝ≥0∞)
         else ENNReal.ofReal 4 * (ENNReal.ofReal (Real.exp ((k - kStar : ℕ) : ℝ)) *
          ∫⁻ z₂, (E_post (k - kStar)).indicator (fun z₂ => ENNReal.ofReal ((occ_post (k - kStar) z₂) ^ 2)) z₂
            ∂(stdWalkMeasure (k - kStar)))) := by
  intro occ_pre E_dr occ_post E_post
  -- Pointwise decomposition by first maximizer `kStar ∈ Icc 1 k` of `driftedWalk 1 z` on `range (k + 1)`
  let A : ℕ → Set (Fin K → ℝ) := fun kStar =>
    {z | (∀ j ∈ Finset.range kStar, driftedWalk 1 z j < driftedWalk 1 z kStar) ∧
         (∀ j ∈ Finset.range (k + 1), driftedWalk 1 z j ≤ driftedWalk 1 z kStar) ∧
         y ≤ driftedWalk 1 z kStar ∧
         driftedWalk 1 z kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z k}
  have hA_meas : ∀ kStar : ℕ, MeasurableSet (A kStar) := fun kStar => by
    have hA_eq : A kStar =
        ((⋂ j ∈ Finset.range kStar, {z : Fin K → ℝ | driftedWalk 1 z j < driftedWalk 1 z kStar}) ∩
         (⋂ j ∈ Finset.range (k + 1), {z : Fin K → ℝ | driftedWalk 1 z j ≤ driftedWalk 1 z kStar})) ∩
        ({z : Fin K → ℝ | y ≤ driftedWalk 1 z kStar} ∩
         {z : Fin K → ℝ | driftedWalk 1 z kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z k}) := by
      ext z; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]; tauto
    rw [hA_eq]
    exact ((Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)).inter
      (Finset.measurableSet_biInter _ fun j _ => measurableSet_le (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar))).inter
      ((measurableSet_le measurable_const (measurable_driftedWalk 1 kStar)).inter
        (measurableSet_le ((measurable_driftedWalk 1 kStar).sub measurable_const) (measurable_driftedWalk 1 k)))
  have hpt : ∀ z : Fin K → ℝ,
      ENNReal.ofReal (lastExitHat K k m (y + 42) z) ≤
      ∑ kStar ∈ Finset.Icc 1 k, (A kStar).indicator
        (fun z => ENNReal.ofReal (lastExitHat K k m (y + 42) z)) z := fun z => by
    unfold lastExitHat; rw [show y + 42 - 42 = y by ring]
    by_cases hc : y ≤ walkMax 1 z k ∧ walkMax 1 z k - ((m : ℝ) + 83) ≤ driftedWalk 1 z k
    · -- Existence of first maximizer `kStar ∈ Icc 1 k`
      have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
      obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (Finset.range (k + 1)) (fun j => driftedWalk 1 z j) hne
      have hmax_eq : driftedWalk 1 z j₀ = walkMax 1 z k := by
        apply le_antisymm (walkMax_ge 1 z (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem)))
        exact (BallotBessel.ProbEngine.walkMax_le_iff 1 z k (driftedWalk 1 z j₀)).mpr
          fun j hj => hj₀_max j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      have hex : ∃ n : ℕ, n ≤ k ∧ driftedWalk 1 z n = walkMax 1 z k :=
        ⟨j₀, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem), hmax_eq⟩
      let kStar := Nat.find hex
      have hkS_spec := Nat.find_spec hex
      have hkS_ge1 : 1 ≤ kStar := by
        by_contra h0; have heq : kStar = 0 := by omega
        have hval : driftedWalk 1 z kStar = walkMax 1 z k := hkS_spec.2
        rw [heq] at hval
        have h0eq : driftedWalk 1 z 0 = 0 := by unfold driftedWalk; simp [walkSum_zero]
        linarith [hc.1]
      have hzA : z ∈ A kStar := by
        refine ⟨fun j hj => ?_, fun j hj => ?_, hkS_spec.2.symm ▸ hc.1, hkS_spec.2.symm ▸ hc.2⟩
        · have hjlt := Finset.mem_range.mp hj
          have hle : driftedWalk 1 z j ≤ walkMax 1 z k := walkMax_ge 1 z (by omega)
          have hne' : driftedWalk 1 z j ≠ walkMax 1 z k := fun heq =>
            Nat.find_min hex hjlt ⟨by omega, heq⟩
          rw [hkS_spec.2]; exact lt_of_le_of_ne hle hne'
        · rw [hkS_spec.2]; exact walkMax_ge 1 z (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hmem : kStar ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hkS_ge1, hkS_spec.1⟩
      have hle_sum := Finset.single_le_sum (f := fun r => (A r).indicator
        (fun z => ENNReal.ofReal (if y ≤ walkMax 1 z k ∧ walkMax 1 z k - ((m : ℝ) + 83) ≤ driftedWalk 1 z k then
          Real.exp (2 * walkMax 1 z k) *
            (((Finset.range (k + 1)).filter (fun j => walkMax 1 z k - ((m : ℝ) + 83) ≤ driftedWalk 1 z j)).card : ℝ) ^ 2 else 0)) z)
        (fun _ _ => bot_le) hmem
      rwa [Set.indicator_of_mem hzA] at hle_sum
    · simp only [hc, ↓reduceIte, ENNReal.ofReal_zero]; exact bot_le
  have hpiece : ∀ kStar ∈ Finset.Icc 1 k,
      ENNReal.ofReal (Real.exp (k : ℝ)) *
        ∫⁻ z, (A kStar).indicator (fun z => ENNReal.ofReal (lastExitHat K k m (y + 42) z)) z ∂(stdWalkMeasure K) ≤
      (ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z₁, (E_dr kStar).indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre kStar z₁) ^ 2)) z₁
          ∂(stdWalkMeasure kStar)) *
      (if kStar = k then (1 : ℝ≥0∞)
       else ENNReal.ofReal 4 * (ENNReal.ofReal (Real.exp ((k - kStar : ℕ) : ℝ)) *
        ∫⁻ z₂, (E_post (k - kStar)).indicator (fun z₂ => ENNReal.ofReal ((occ_post (k - kStar) z₂) ^ 2)) z₂
          ∂(stdWalkMeasure (k - kStar)))) := fun kStar hkStar => by
    have hkS1 : 1 ≤ kStar := (Finset.mem_Icc.mp hkStar).1
    have hkSk : kStar ≤ k := (Finset.mem_Icc.mp hkStar).2
    have hkSK : kStar ≤ K := le_trans hkSk hkK
    set s : ℕ := k - kStar
    have hsK : s ≤ K - kStar := by omega
    have hmp1 := stdWalkMeasure_split_mp (K := K) (k := kStar) hkSK
    set e1 := splitMeasEquiv (K := K) (k := kStar) hkSK
    have hmp2 := stdWalkMeasure_split_mp (K := K - kStar) (k := s) hsK
    set e2 := splitMeasEquiv (K := K - kStar) (k := s) hsK
    rw [← hmp1.lintegral_comp_emb e1.measurableEmbedding]
    have hmeas_prod : Measurable (fun p : (Fin kStar → ℝ) × (Fin (K - kStar) → ℝ) =>
        (A kStar).indicator (fun z => ENNReal.ofReal (lastExitHat K k m (y + 42) z)) (e1 p)) :=
      ((ENNReal.measurable_ofReal.comp (measurable_lastExitHat K k m (y + 42))).indicator (hA_meas kStar)).comp e1.measurable
    rw [lintegral_prod _ hmeas_prod.aemeasurable]
    -- For each `z₁`, integrate over `z_rest = e2 (z₂, z₃)`
    have hinner : ∀ z₁ : Fin kStar → ℝ,
        ∫⁻ z_rest, (A kStar).indicator (fun z => ENNReal.ofReal (lastExitHat K k m (y + 42) z)) (e1 (z₁, z_rest))
          ∂(stdWalkMeasure (K - kStar)) ≤
        (E_dr kStar).indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre kStar z₁) ^ 2)) z₁ *
        (if kStar = k then (1 : ℝ≥0∞)
         else ENNReal.ofReal 4 *
          ∫⁻ z₂, (E_post s).indicator (fun z₂ => ENNReal.ofReal ((occ_post s z₂) ^ 2)) z₂ ∂(stdWalkMeasure s)) := fun z₁ => by
      rw [← hmp2.lintegral_comp_emb e2.measurableEmbedding]
      have hmeas_p2 : Measurable (fun q : (Fin s → ℝ) × (Fin (K - kStar - s) → ℝ) =>
          (A kStar).indicator (fun z => ENNReal.ofReal (lastExitHat K k m (y + 42) z)) (e1 (z₁, e2 q))) :=
        hmeas_prod.comp (measurable_const.prodMk e2.measurable)
      rw [lintegral_prod _ hmeas_p2.aemeasurable]
      have hpt_q : ∀ (z₂ : Fin s → ℝ) (z₃ : Fin (K - kStar - s) → ℝ),
          (A kStar).indicator (fun z => ENNReal.ofReal (lastExitHat K k m (y + 42) z)) (e1 (z₁, e2 (z₂, z₃))) ≤
          (E_dr kStar).indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre kStar z₁) ^ 2)) z₁ *
          (if kStar = k then (1 : ℝ≥0∞)
           else ENNReal.ofReal 4 * (E_post s).indicator (fun z₂ => ENNReal.ofReal ((occ_post s z₂) ^ 2)) z₂) := fun z₂ z₃ => by
        set z := e1 (z₁, e2 (z₂, z₃))
        by_cases hzA : z ∈ A kStar
        · rw [Set.indicator_of_mem hzA]
          have hpre_eq : ∀ j ≤ kStar, driftedWalk 1 z j = driftedWalk 1 z₁ j := fun j hj => by
            unfold driftedWalk z; rw [walkSum_split_le hkSK z₁ _ hj]
          have hpost_eq : ∀ r ≤ s, driftedWalk 1 z (kStar + r) = driftedWalk 1 z₁ kStar + driftedWalk 1 z₂ r := fun r hr => by
            unfold driftedWalk z
            rw [walkSum_split_add hkSK z₁ _ r, walkSum_split_le hsK z₂ z₃ hr]; push_cast; ring
          have hz1_E : z₁ ∈ E_dr kStar :=
            ⟨fun j hj => by rw [← hpre_eq j (le_of_lt (Finset.mem_range.mp hj)), ← hpre_eq kStar le_rfl]; exact hzA.1 j hj,
             by rw [← hpre_eq kStar le_rfl]; exact hzA.2.2.1⟩
          have hMk_eq : walkMax 1 z k = driftedWalk 1 z₁ kStar := by
            rw [← hpre_eq kStar le_rfl]
            exact le_antisymm ((BallotBessel.ProbEngine.walkMax_le_iff 1 z k _).mpr fun j hj =>
              hzA.2.1 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) (walkMax_ge 1 z hkSk)
          rw [Set.indicator_of_mem hz1_E]
          unfold lastExitHat; rw [show y + 42 - 42 = y by ring, hMk_eq]
          have hcond_ok : y ≤ driftedWalk 1 z₁ kStar ∧ driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z k :=
            ⟨hz1_E.2, by rw [← hpre_eq kStar le_rfl]; exact hzA.2.2.2⟩
          simp only [hcond_ok, and_self, ↓reduceIte]
          -- Split `occ(z) ≤ occ_pre(z₁) + occ_post(z₂)`
          by_cases heq_k : kStar = k
          · subst heq_k
            simp only [↓reduceIte, mul_one]; apply ENNReal.ofReal_le_ofReal
            have hocc_eq : ((Finset.range (kStar + 1)).filter (fun j => driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z j)).card =
                ((Finset.range (kStar + 1)).filter (fun j => driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z₁ j)).card := by
              congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
              exact and_congr_right fun hj => by rw [hpre_eq j (Nat.lt_succ_iff.mp hj)]
            dsimp only [occ_pre]; rw [hocc_eq]
          · simp only [heq_k, ↓reduceIte]
            have hs1 : 1 ≤ s := by omega
            have hz2_E : z₂ ∈ E_post s := by
              refine ⟨fun r hr => ?_, ?_⟩
              · have hr' := Finset.mem_Icc.mp hr
                have hle := hzA.2.1 (kStar + r) (Finset.mem_range.mpr (by omega))
                rw [hpost_eq r hr'.2, hpre_eq kStar le_rfl] at hle; linarith
              · have hk_eq : k = kStar + s := by omega
                have hle := hzA.2.2.2; rw [hk_eq, hpost_eq s le_rfl, hpre_eq kStar le_rfl] at hle; linarith
            rw [Set.indicator_of_mem hz2_E, ← mul_assoc,
              mul_comm (ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre kStar z₁) ^ 2)) (ENNReal.ofReal 4),
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hocc_le : (((Finset.range (k + 1)).filter (fun j => driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z j)).card : ℝ) ≤
                occ_pre kStar z₁ + occ_post s z₂ := by
              have hsub : (Finset.range (k + 1)).filter (fun j => driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z j) ⊆
                  ((Finset.range (kStar + 1)).filter (fun j => driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z₁ j)) ∪
                  ((Finset.Icc 1 s).filter (fun r => -((m : ℝ) + 83) ≤ driftedWalk 1 z₂ r)).image (fun r => kStar + r) := by
                intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
                by_cases hjk : j ≤ kStar
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [← hpre_eq j hjk]; exact hj.2⟩)
                · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - kStar, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩)
                  have h1 := hpost_eq (j - kStar) (by omega); rw [show kStar + (j - kStar) = j by omega] at h1; linarith [hj.2]
              have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
              dsimp only [occ_pre, occ_post]; exact_mod_cast hc
            have hpre1 : 1 ≤ occ_pre kStar z₁ := by
              have hm : kStar ∈ (Finset.range (kStar + 1)).filter (fun j => driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z₁ j) :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by linarith⟩
              dsimp only [occ_pre]; exact_mod_cast Finset.card_pos.mpr ⟨kStar, hm⟩
            have hpost1 : 1 ≤ occ_post s z₂ := by
              have hm : s ∈ (Finset.Icc 1 s).filter (fun r => -((m : ℝ) + 83) ≤ driftedWalk 1 z₂ r) :=
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩, hz2_E.2⟩
              dsimp only [occ_post]; exact_mod_cast Finset.card_pos.mpr ⟨s, hm⟩
            have hsq : (((Finset.range (k + 1)).filter (fun j => driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z j)).card : ℝ) ^ 2 ≤
                4 * (occ_pre kStar z₁) ^ 2 * (occ_post s z₂) ^ 2 := by
              have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hocc_le 2
              have h2 : (occ_pre kStar z₁ + occ_post s z₂) ^ 2 ≤ 4 * (occ_pre kStar z₁) ^ 2 * (occ_post s z₂) ^ 2 := by
                have h3 : (occ_pre kStar z₁ + occ_post s z₂) ^ 2 ≤ 2 * (occ_pre kStar z₁) ^ 2 + 2 * (occ_post s z₂) ^ 2 := by
                  nlinarith [sq_nonneg (occ_pre kStar z₁ - occ_post s z₂)]
                have h4 : (occ_pre kStar z₁) ^ 2 ≤ (occ_pre kStar z₁) ^ 2 * (occ_post s z₂) ^ 2 :=
                  le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
                have h5 : (occ_post s z₂) ^ 2 ≤ (occ_pre kStar z₁) ^ 2 * (occ_post s z₂) ^ 2 :=
                  le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
                linarith
              exact h1.trans h2
            calc Real.exp (2 * driftedWalk 1 z₁ kStar) *
                    (((Finset.range (k + 1)).filter (fun j => driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z j)).card : ℝ) ^ 2
                ≤ Real.exp (2 * driftedWalk 1 z₁ kStar) * (4 * (occ_pre kStar z₁) ^ 2 * (occ_post s z₂) ^ 2) :=
                  mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
              _ = 4 * (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre kStar z₁) ^ 2) * (occ_post s z₂) ^ 2 := by ring
        · rw [Set.indicator_of_notMem hzA]; exact bot_le
      calc ∫⁻ z₂, ∫⁻ z₃, _ ∂(stdWalkMeasure (K - kStar - s)) ∂(stdWalkMeasure s)
          ≤ ∫⁻ z₂, ∫⁻ _z₃, (E_dr kStar).indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre kStar z₁) ^ 2)) z₁ *
              (if kStar = k then (1 : ℝ≥0∞) else ENNReal.ofReal 4 * (E_post s).indicator (fun z₂ => ENNReal.ofReal ((occ_post s z₂) ^ 2)) z₂)
              ∂(stdWalkMeasure (K - kStar - s)) ∂(stdWalkMeasure s) := lintegral_mono fun z₂ => lintegral_mono fun z₃ => hpt_q z₂ z₃
        _ = ∫⁻ z₂, (E_dr kStar).indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre kStar z₁) ^ 2)) z₁ *
              (if kStar = k then (1 : ℝ≥0∞) else ENNReal.ofReal 4 * (E_post s).indicator (fun z₂ => ENNReal.ofReal ((occ_post s z₂) ^ 2)) z₂)
              ∂(stdWalkMeasure s) := by simp_rw [lintegral_const, measure_univ, mul_one]
        _ = _ := by
              by_cases heq_k : kStar = k
              · simp [heq_k]
              · simp only [heq_k, ↓reduceIte]
                have hm_post : Measurable (fun z₂ : Fin s → ℝ =>
                    (E_post s).indicator (fun z₂ => ENNReal.ofReal ((occ_post s z₂) ^ 2)) z₂) := by
                  have hE_m : MeasurableSet (E_post s) := by
                    have hE_eq : E_post s = (⋂ j ∈ Finset.Icc 1 s, {z₂ : Fin s → ℝ | driftedWalk 1 z₂ j < 1}) ∩
                        {z₂ : Fin s → ℝ | -((m : ℝ) + 83) ≤ driftedWalk 1 z₂ s} := by
                      ext z₂; simp only [E_post, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
                    rw [hE_eq]
                    exact (Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_driftedWalk 1 j) measurable_const).inter
                      (measurableSet_le measurable_const (measurable_driftedWalk 1 s))
                  have ho_m : Measurable (occ_post s) := by
                    have heq : occ_post s = fun z₂ => ∑ j ∈ Finset.Icc 1 s, if -((m : ℝ) + 83) ≤ driftedWalk 1 z₂ j then (1 : ℝ) else 0 := by
                      ext z₂; simp [occ_post, Finset.sum_boole]
                    rw [heq]; exact Finset.measurable_sum _ fun j _ =>
                      Measurable.ite (measurableSet_le measurable_const (measurable_driftedWalk 1 j)) measurable_const measurable_const
                  exact (ENNReal.measurable_ofReal.comp (ho_m.pow_const 2)).indicator hE_m
                simp_rw [← mul_assoc]
                rw [lintegral_const_mul _ hm_post, mul_assoc]
    have hstep := lintegral_mono (μ := stdWalkMeasure kStar) hinner
    have hEdr_m : MeasurableSet (E_dr kStar) := by
      have hE_eq : E_dr kStar = (⋂ j ∈ Finset.range kStar, {z₁ : Fin kStar → ℝ | driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar}) ∩
          {z₁ : Fin kStar → ℝ | y ≤ driftedWalk 1 z₁ kStar} := by
        ext z₁; simp only [E_dr, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [hE_eq]
      exact (Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)).inter
        (measurableSet_le measurable_const (measurable_driftedWalk 1 kStar))
    have hf_dr_meas : Measurable ((E_dr kStar).indicator
        (fun z₁ : Fin kStar → ℝ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre kStar z₁) ^ 2))) :=
      (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
        (measurable_const.mul (measurable_driftedWalk 1 kStar))).mul
        ((by
          have heq : occ_pre kStar = fun z₁ => ∑ j ∈ Finset.range (kStar + 1), if driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z₁ j then (1 : ℝ) else 0 := by
            ext z₁; simp [occ_pre, Finset.sum_boole]
          rw [heq]; exact Finset.measurable_sum _ fun j _ =>
            Measurable.ite (measurableSet_le ((measurable_driftedWalk 1 kStar).sub measurable_const) (measurable_driftedWalk 1 j)) measurable_const measurable_const
          : Measurable (occ_pre kStar)).pow_const 2))).indicator hEdr_m
    rw [lintegral_mul_const _ hf_dr_meas] at hstep
    have hexp_split : ENNReal.ofReal (Real.exp (k : ℝ)) =
        ENNReal.ofReal (Real.exp (kStar : ℝ)) * ENNReal.ofReal (Real.exp ((k - kStar : ℕ) : ℝ)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2
      have : (k : ℝ) = (kStar : ℝ) + ((k - kStar : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hkSk).symm
      exact this
    refine (mul_le_mul_of_nonneg_left hstep bot_le).trans_eq ?_
    by_cases heq_k : kStar = k
    · simp [heq_k]
    · simp only [heq_k, ↓reduceIte]; rw [hexp_split]; ring
  calc ENNReal.ofReal (Real.exp (k : ℝ)) * ∫⁻ z, ENNReal.ofReal (lastExitHat K k m (y + 42) z) ∂(stdWalkMeasure K)
      ≤ ENNReal.ofReal (Real.exp (k : ℝ)) *
          ∫⁻ z, ∑ kStar ∈ Finset.Icc 1 k, (A kStar).indicator (fun z => ENNReal.ofReal (lastExitHat K k m (y + 42) z)) z
          ∂(stdWalkMeasure K) := mul_le_mul_of_nonneg_left (lintegral_mono hpt) bot_le
    _ = ∑ kStar ∈ Finset.Icc 1 k, ENNReal.ofReal (Real.exp (k : ℝ)) *
          ∫⁻ z, (A kStar).indicator (fun z => ENNReal.ofReal (lastExitHat K k m (y + 42) z)) z ∂(stdWalkMeasure K) := by
          rw [lintegral_sum_finset (Finset.Icc 1 k)
            (fun kStar z => (A kStar).indicator (fun z => ENNReal.ofReal (lastExitHat K k m (y + 42) z)) z)
            (fun kStar _ => (ENNReal.measurable_ofReal.comp (measurable_lastExitHat K k m (y + 42))).indicator (hA_meas kStar)),
            Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum hpiece

/-- **Depth-`m` Last-Exit `k_last = k` Gaussian Master Bound (`gaussian_last_exit_depth_m_sum_bound`):**
Wires `premax_ballot_sum_le`, `premax_occ_sq_girsanov_le`, and `postmax_last_exit_occ_sq_le` so
`e^{-2 m}` cancels `e^{2(m + 84)}` identically to `e^{168}`! -/
theorem gaussian_last_exit_depth_m_sum_bound {K : ℕ} (hK : 10 ^ 7 ≤ K) (M_cut : ℕ) {y₀ : ℝ}
    (hy₀ : Real.sqrt (2 * (K : ℝ)) + 42 ≤ y₀) :
    ∑ m ∈ Finset.range (M_cut + 1),
      ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
        ∑ k ∈ Finset.Icc 1 K, Real.exp (k : ℝ) *
          (∫ z, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)) ≤
      ((2 : ℝ) ^ 110 * Real.exp 168) * ((M_cut : ℝ) + 90) ^ 13 * (Real.log ((K : ℝ) + 2)) ^ 4 *
        (Real.sqrt (K : ℝ) * Real.exp (-(y₀ - 42) ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) := by
  set y : ℝ := y₀ - 42
  have hy_ge : Real.sqrt (2 * (K : ℝ)) ≤ y := by dsimp only [y]; linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hy_ge
  have hlogK : 1 ≤ Real.log ((K : ℝ) + 2) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((K : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (by
          have h1 : (10 ^ 7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          linarith [Real.exp_one_lt_d9])
  -- Bound the inner `k = 1..K` sum for each `m ∈ range (M_cut + 1)`
  have hm_bound : ∀ m ∈ Finset.range (M_cut + 1),
      ∑ k ∈ Finset.Icc 1 K, Real.exp (k : ℝ) * (∫ z, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)) ≤
        ((2 : ℝ) ^ 108 * Real.exp (2 * ((m : ℝ) + 84))) * ((m : ℝ) + 90) ^ 10 * (Real.log ((K : ℝ) + 2)) ^ 4 *
          (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) := fun m _ => by
    set T₀ : ℝ := 40 * ((m : ℝ) + 90) ^ 2 * Real.log ((K : ℝ) + 2)
    have hT0_ge : 1 ≤ T₀ := by dsimp only [T₀]; nlinarith [hlogK, Nat.cast_nonneg (α := ℝ) m]
    -- Step 1: Bound the `ENNReal` sum over `k ∈ Icc 1 K` by swapping `(k, kStar) ↦ (kStar, s = k - kStar)`
    have henn_le : ∑ k ∈ Finset.Icc 1 K, ENNReal.ofReal (Real.exp (k : ℝ)) *
          ∫⁻ z, ENNReal.ofReal (lastExitHat K k m y₀ z) ∂(stdWalkMeasure K) ≤
        ENNReal.ofReal (((2 : ℝ) ^ 108 * Real.exp (2 * ((m : ℝ) + 84))) * ((m : ℝ) + 90) ^ 10 * (Real.log ((K : ℝ) + 2)) ^ 4 *
          (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) := by
      have hy_rew : y₀ = y + 42 := by dsimp only [y]; ring
      rw [hy_rew]
      let P_pre : ℕ → ℝ≥0∞ := fun kStar =>
        ENNReal.ofReal (Real.exp (kStar : ℝ)) *
          ∫⁻ z₁, ({z₁ : Fin kStar → ℝ | (∀ j ∈ Finset.range kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar) ∧
              y ≤ driftedWalk 1 z₁ kStar}).indicator
            (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) *
              ((((Finset.range (kStar + 1)).filter (fun j => driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z₁ j)).card : ℝ)) ^ 2)) z₁
            ∂(stdWalkMeasure kStar)
      let P_post : ℕ → ℝ≥0∞ := fun s =>
        if s = 0 then (1 : ℝ≥0∞)
        else ENNReal.ofReal 4 * (ENNReal.ofReal (Real.exp (s : ℝ)) *
          ∫⁻ z₂, ({z₂ : Fin s → ℝ | (∀ j ∈ Finset.Icc 1 s, driftedWalk 1 z₂ j < 1) ∧ -((m : ℝ) + 83) ≤ driftedWalk 1 z₂ s}).indicator
            (fun z₂ => ENNReal.ofReal ((((Finset.Icc 1 s).filter (fun j => -((m : ℝ) + 83) ≤ driftedWalk 1 z₂ j)).card : ℝ) ^ 2)) z₂
            ∂(stdWalkMeasure s))
      have hswap : ∑ k ∈ Finset.Icc 1 K, ∑ kStar ∈ Finset.Icc 1 k, P_pre kStar * P_post (k - kStar) ≤
          (∑ kStar ∈ Finset.Icc 1 K, P_pre kStar) * (∑ s ∈ Finset.range (K + 1), P_post s) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        calc ∑ k ∈ Finset.Icc 1 K, ∑ kStar ∈ Finset.Icc 1 k, P_pre kStar * P_post (k - kStar)
            = ∑ k ∈ Finset.Icc 1 K, ∑ kStar ∈ Finset.Icc 1 K, if kStar ≤ k then P_pre kStar * P_post (k - kStar) else 0 :=
              Finset.sum_congr rfl fun k hk => by
                rw [← Finset.sum_filter]; congr 1; ext kStar; simp only [Finset.mem_Icc, Finset.mem_filter]
                have hkK := (Finset.mem_Icc.mp hk).2; omega
          _ = ∑ kStar ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc 1 K, if kStar ≤ k then P_pre kStar * P_post (k - kStar) else 0 :=
              Finset.sum_comm
          _ ≤ ∑ kStar ∈ Finset.Icc 1 K, ∑ s ∈ Finset.range (K + 1), P_pre kStar * P_post s := by
              refine Finset.sum_le_sum fun kStar hkStar => ?_
              rw [← Finset.sum_filter]
              have hk1 := (Finset.mem_Icc.mp hkStar).1
              have hk2 := (Finset.mem_Icc.mp hkStar).2
              have hbij : ∑ k ∈ (Finset.Icc 1 K).filter (fun k => kStar ≤ k), P_pre kStar * P_post (k - kStar) =
                  ∑ s ∈ Finset.range (K - kStar + 1), P_pre kStar * P_post s := by
                refine Finset.sum_nbij (fun k => k - kStar) ?_ ?_ ?_ ?_
                · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
                · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
                · intro s hs; rw [Finset.mem_coe, Finset.mem_range] at hs
                  exact ⟨kStar + s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩), by simp⟩
                · intro _ _; rfl
              rw [hbij]
              exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hsum_pre : ∑ kStar ∈ Finset.Icc 1 K, P_pre kStar ≤
          ENNReal.ofReal ((2 : ℝ) ^ 72 * T₀ ^ 2 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) := by
        calc ∑ kStar ∈ Finset.Icc 1 K, P_pre kStar
            ≤ ∑ kStar ∈ Finset.Icc 1 K, (ENNReal.ofReal (T₀ ^ 2) *
                stdWalkMeasure kStar {w : Fin kStar → ℝ | (∀ r ∈ Finset.Icc 1 kStar, 0 < walkSum w r) ∧ y ≤ walkSum w kStar} +
                ENNReal.ofReal (2 / (((K : ℝ) + 1) ^ 3))) :=
              Finset.sum_le_sum fun kStar hkStar =>
                premax_occ_sq_girsanov_le (Finset.mem_Icc.mp hkStar).1 (Finset.mem_Icc.mp hkStar).2 y
          _ = ENNReal.ofReal (T₀ ^ 2) * (∑ kStar ∈ Finset.Icc 1 K,
                stdWalkMeasure kStar {w : Fin kStar → ℝ | (∀ r ∈ Finset.Icc 1 kStar, 0 < walkSum w r) ∧ y ≤ walkSum w kStar}) +
              ENNReal.ofReal ((K : ℝ) * (2 / (((K : ℝ) + 1) ^ 3))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega,
                nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
          _ ≤ ENNReal.ofReal (T₀ ^ 2) * ENNReal.ofReal ((5 / 4 : ℝ) * (2 : ℝ) ^ 71 *
                (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) +
              ENNReal.ofReal ((K : ℝ) * (2 / (((K : ℝ) + 1) ^ 3))) :=
              add_le_add (mul_le_mul_of_nonneg_left (premax_ballot_sum_le hK hy_ge) bot_le) le_rfl
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 72 * T₀ ^ 2 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hK2 : (K : ℝ) * (2 / (((K : ℝ) + 1) ^ 3)) ≤ 2 / (K : ℝ) := by
                rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hK_pos]
                nlinarith [sq_nonneg (K : ℝ)]
              have hT2 : 1 ≤ T₀ ^ 2 := by nlinarith [hT0_ge]
              have h1 : 2 / (K : ℝ) ≤ 2 * T₀ ^ 2 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) := by
                have hnn : 0 ≤ Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) := by positivity
                have h2K : 2 / (K : ℝ) = 2 * (1 / (K : ℝ)) := by ring
                rw [h2K]; nlinarith [div_pos one_pos hK_pos, hT2, hnn]
              have h2 : T₀ ^ 2 * ((5 / 4 : ℝ) * (2 : ℝ) ^ 71 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) +
                  2 * T₀ ^ 2 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) ≤
                  (2 : ℝ) ^ 72 * T₀ ^ 2 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) := by
                have hpos : 0 ≤ T₀ ^ 2 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) := by positivity
                nlinarith [show (5 / 4 : ℝ) * (2 : ℝ) ^ 71 + 2 ≤ (2 : ℝ) ^ 72 by norm_num]
              linarith
      have hsum_post : ∑ s ∈ Finset.range (K + 1), P_post s ≤
          ENNReal.ofReal (8000 * Real.exp (2 * ((m : ℝ) + 84)) * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2) := by
        rw [Finset.sum_range_succ']
        have h0 : P_post 0 = 1 := by simp [P_post]
        rw [h0]
        have htail_s : ∑ s ∈ Finset.range K, P_post (s + 1) ≤
            ENNReal.ofReal (4 * Real.exp (2 * ((m : ℝ) + 84)) *
              (540 * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2 * 3 + (K : ℝ) * (2 / (((K : ℝ) + 1) ^ 3)))) := by
          calc ∑ s ∈ Finset.range K, P_post (s + 1)
              ≤ ∑ s ∈ Finset.range K, ENNReal.ofReal (4 * Real.exp (2 * ((m : ℝ) + 84)) *
                  (540 * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2 / (((s + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) + 2 / (((K : ℝ) + 1) ^ 3))) :=
                Finset.sum_le_sum fun s hs => by
                  dsimp only [P_post]; simp only [Nat.succ_ne_zero s, ↓reduceIte]
                  have hbd := postmax_last_exit_occ_sq_le (K := K) (s := s + 1) (m := m) (Nat.succ_pos s) (Finset.mem_range.mp hs)
                  calc ENNReal.ofReal 4 * _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal _ := mul_le_mul_of_nonneg_left hbd bot_le
                    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
            _ = ENNReal.ofReal (4 * Real.exp (2 * ((m : ℝ) + 84)) *
                  (540 * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2 * (∑ s ∈ Finset.range K, (((s + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) +
                    (K : ℝ) * (2 / (((K : ℝ) + 1) ^ 3)))) := by
                rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
                congr 1; rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul]
                congr 1
            _ ≤ _ := by
                apply ENNReal.ofReal_le_ofReal
                exact mul_le_mul_of_nonneg_left (add_le_add
                  (mul_le_mul_of_nonneg_left (sum_inv_three_halves_le K) (by positivity)) le_rfl) (by positivity)
        calc (∑ s ∈ Finset.range K, P_post (s + 1)) + 1
            ≤ ENNReal.ofReal (4 * Real.exp (2 * ((m : ℝ) + 84)) *
                (540 * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2 * 3 + (K : ℝ) * (2 / (((K : ℝ) + 1) ^ 3)))) + ENNReal.ofReal 1 := by
              rw [ENNReal.ofReal_one]; exact add_le_add htail_s le_rfl
          _ ≤ ENNReal.ofReal (8000 * Real.exp (2 * ((m : ℝ) + 84)) * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2) := by
              rw [← ENNReal.ofReal_add (by positivity) zero_le_one]
              apply ENNReal.ofReal_le_ofReal
              have hK_le1 : (K : ℝ) * (2 / (((K : ℝ) + 1) ^ 3)) ≤ 1 := by
                rw [← mul_div_assoc, div_le_one (by positivity)]; nlinarith [sq_nonneg (K : ℝ)]
              have he1 : 1 ≤ Real.exp (2 * ((m : ℝ) + 84)) := Real.one_le_exp (by positivity)
              have hm1 : (1 : ℝ) ≤ ((m : ℝ) + 90) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
              have hT2 : 1 ≤ T₀ ^ 2 := by nlinarith [hT0_ge]
              nlinarith [mul_le_mul he1 hm1 zero_le_one (by positivity)]
      calc ∑ k ∈ Finset.Icc 1 K, ENNReal.ofReal (Real.exp (k : ℝ)) *
              ∫⁻ z, ENNReal.ofReal (lastExitHat K k m (y + 42) z) ∂(stdWalkMeasure K)
          ≤ ∑ k ∈ Finset.Icc 1 K, ∑ kStar ∈ Finset.Icc 1 k, P_pre kStar * P_post (k - kStar) :=
            Finset.sum_le_sum fun k hk => by
              have h := lintegral_lastExitHat_le_split (m := m) (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hy_pos
              refine h.trans_eq (Finset.sum_congr rfl fun kStar hkStar => ?_)
              dsimp only [P_pre, P_post]; congr 1
              by_cases heq : kStar = k
              · simp [heq]
              · have hne : k - kStar ≠ 0 := by have := (Finset.mem_Icc.mp hkStar).2; omega
                simp [heq, hne]
        _ ≤ (∑ kStar ∈ Finset.Icc 1 K, P_pre kStar) * (∑ s ∈ Finset.range (K + 1), P_post s) := hswap
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 72 * T₀ ^ 2 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) *
              ENNReal.ofReal (8000 * Real.exp (2 * ((m : ℝ) + 84)) * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2) :=
            mul_le_mul' hsum_pre hsum_post
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ 108 * Real.exp (2 * ((m : ℝ) + 84))) * ((m : ℝ) + 90) ^ 10 * (Real.log ((K : ℝ) + 2)) ^ 4 *
              (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hT4 : T₀ ^ 2 * T₀ ^ 2 = (40 : ℝ) ^ 4 * ((m : ℝ) + 90) ^ 8 * (Real.log ((K : ℝ) + 2)) ^ 4 := by
              dsimp only [T₀]; ring
            have hconst : (2 : ℝ) ^ 72 * 8000 * (40 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 108 := by norm_num
            have hfac_nn : 0 ≤ Real.exp (2 * ((m : ℝ) + 84)) * ((m : ℝ) + 90) ^ 10 * (Real.log ((K : ℝ) + 2)) ^ 4 *
                (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) := by positivity
            calc ((2 : ℝ) ^ 72 * T₀ ^ 2 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) *
                  (8000 * Real.exp (2 * ((m : ℝ) + 84)) * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2)
                = ((2 : ℝ) ^ 72 * 8000 * (40 : ℝ) ^ 4) * (Real.exp (2 * ((m : ℝ) + 84)) * ((m : ℝ) + 90) ^ 10 *
                    (Real.log ((K : ℝ) + 2)) ^ 4 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) := by
                  have h1 : T₀ ^ 2 * T₀ ^ 2 = (40 : ℝ) ^ 4 * ((m : ℝ) + 90) ^ 8 * (Real.log ((K : ℝ) + 2)) ^ 4 := hT4
                  linear_combination (2 : ℝ) ^ 72 * 8000 * Real.exp (2 * ((m : ℝ) + 84)) * ((m : ℝ) + 90) ^ 2 *
                    (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) * h1
              _ ≤ (2 : ℝ) ^ 108 * _ := mul_le_mul_of_nonneg_right hconst hfac_nn
              _ = _ := by ring
    -- Step 2: Convert `ENNReal` bound back to Bochner integral `∫ z, lastExitHat K k m y₀ z`
    have hfin : ∀ k ∈ Finset.Icc 1 K,
        ∫⁻ z, ENNReal.ofReal (lastExitHat K k m y₀ z) ∂(stdWalkMeasure K) ≠ ⊤ := fun k hk => by
      have h1 : ENNReal.ofReal (Real.exp (k : ℝ)) * ∫⁻ z, ENNReal.ofReal (lastExitHat K k m y₀ z) ∂(stdWalkMeasure K) < ⊤ :=
        lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => bot_le) hk).trans henn_le) ENNReal.ofReal_lt_top
      intro htop; rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at h1
      exact lt_irrefl ⊤ h1
    have hboch : ∀ k ∈ Finset.Icc 1 K,
        Real.exp (k : ℝ) * (∫ z, lastExitHat K k m y₀ z ∂(stdWalkMeasure K)) =
          (ENNReal.ofReal (Real.exp (k : ℝ)) * ∫⁻ z, ENNReal.ofReal (lastExitHat K k m y₀ z) ∂(stdWalkMeasure K)).toReal := fun k hk => by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (lastExitHat_nonneg K k m y₀))
        (measurable_lastExitHat K k m y₀).aestronglyMeasurable, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    calc ∑ k ∈ Finset.Icc 1 K, Real.exp (k : ℝ) * (∫ z, lastExitHat K k m y₀ z ∂(stdWalkMeasure K))
        = ∑ k ∈ Finset.Icc 1 K, (ENNReal.ofReal (Real.exp (k : ℝ)) *
            ∫⁻ z, ENNReal.ofReal (lastExitHat K k m y₀ z) ∂(stdWalkMeasure K)).toReal := Finset.sum_congr rfl hboch
      _ = (∑ k ∈ Finset.Icc 1 K, ENNReal.ofReal (Real.exp (k : ℝ)) *
            ∫⁻ z, ENNReal.ofReal (lastExitHat K k m y₀ z) ∂(stdWalkMeasure K)).toReal :=
          (ENNReal.toReal_sum fun k hk => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin k hk)).symm
      _ ≤ _ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn_le).trans_eq (ENNReal.toReal_ofReal (by positivity))
  -- Step 3: Multiply by `(m + 1)² * exp (-2 m)` and sum over `m = 0..M_cut`
  calc ∑ m ∈ Finset.range (M_cut + 1),
        ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
          ∑ k ∈ Finset.Icc 1 K, Real.exp (k : ℝ) * (∫ z, lastExitHat K k m y₀ z ∂(stdWalkMeasure K))
      ≤ ∑ m ∈ Finset.range (M_cut + 1),
          ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
            (((2 : ℝ) ^ 108 * Real.exp (2 * ((m : ℝ) + 84))) * ((m : ℝ) + 90) ^ 10 * (Real.log ((K : ℝ) + 2)) ^ 4 *
              (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) :=
        Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hm_bound m hm) (by positivity)
    _ ≤ ∑ _m ∈ Finset.range (M_cut + 1),
          ((2 : ℝ) ^ 108 * Real.exp 168) * ((M_cut : ℝ) + 90) ^ 12 * (Real.log ((K : ℝ) + 2)) ^ 4 *
            (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmc : (m : ℝ) ≤ (M_cut : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hexp : Real.exp (-2 * (m : ℝ)) * Real.exp (2 * ((m : ℝ) + 84)) = Real.exp 168 := by
          rw [← Real.exp_add]; congr 1; ring
        have hpoly : ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 90) ^ 10 ≤ ((M_cut : ℝ) + 90) ^ 12 := by
          have h1 : ((m : ℝ) + 1) ^ 2 ≤ ((M_cut : ℝ) + 90) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          have h2 : ((m : ℝ) + 90) ^ 10 ≤ ((M_cut : ℝ) + 90) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
          calc ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 90) ^ 10 ≤ ((M_cut : ℝ) + 90) ^ 2 * ((M_cut : ℝ) + 90) ^ 10 :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = ((M_cut : ℝ) + 90) ^ 12 := by ring
        calc ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
              (((2 : ℝ) ^ 108 * Real.exp (2 * ((m : ℝ) + 84))) * ((m : ℝ) + 90) ^ 10 * (Real.log ((K : ℝ) + 2)) ^ 4 *
                (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)))
            = ((2 : ℝ) ^ 108 * (Real.exp (-2 * (m : ℝ)) * Real.exp (2 * ((m : ℝ) + 84)))) *
                (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 90) ^ 10) * (Real.log ((K : ℝ) + 2)) ^ 4 *
                (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) := by ring
          _ = ((2 : ℝ) ^ 108 * Real.exp 168) * (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 90) ^ 10) *
                (Real.log ((K : ℝ) + 2)) ^ 4 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) := by rw [hexp]
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity)) (by positivity)
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have hM1 : ((M_cut : ℝ) + 1) * ((M_cut : ℝ) + 90) ^ 12 ≤ ((M_cut : ℝ) + 90) ^ 13 := by
          have : (M_cut : ℝ) + 1 ≤ (M_cut : ℝ) + 90 := by linarith
          calc ((M_cut : ℝ) + 1) * ((M_cut : ℝ) + 90) ^ 12 ≤ ((M_cut : ℝ) + 90) * ((M_cut : ℝ) + 90) ^ 12 :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = ((M_cut : ℝ) + 90) ^ 13 := by ring
        have hpow : (2 : ℝ) ^ 108 ≤ (2 : ℝ) ^ 110 := by norm_num
        have h1 : ((M_cut : ℝ) + 1) * (((2 : ℝ) ^ 108 * Real.exp 168) * ((M_cut : ℝ) + 90) ^ 12 *
            (Real.log ((K : ℝ) + 2)) ^ 4 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) =
          ((2 : ℝ) ^ 108 * Real.exp 168) * (((M_cut : ℝ) + 1) * ((M_cut : ℝ) + 90) ^ 12) *
            (Real.log ((K : ℝ) + 2)) ^ 4 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hM1 (by positivity) (by positivity))
          (by positivity)) (by positivity)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `LastExitGaussianBound`: exercises `gaussian_last_exit_depth_m_sum_bound`
at `K = 10 ^ 7, M_cut = 1, y₀ = 5000`. -/
example :
    ∑ m ∈ Finset.range 2, ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
        ∑ k ∈ Finset.Icc (1 : ℕ) (10 ^ 7), Real.exp (k : ℝ) *
          (∫ z, lastExitHat (10 ^ 7) k m 5000 z ∂(stdWalkMeasure (10 ^ 7))) ≤
      ((2 : ℝ) ^ 110 * Real.exp 168) * ((1 : ℝ) + 90) ^ 13 * (Real.log (((10 ^ 7 : ℕ) : ℝ) + 2)) ^ 4 *
        (Real.sqrt ((10 ^ 7 : ℕ) : ℝ) * Real.exp (-(5000 - 42 : ℝ) ^ 2 / ((10 ^ 7 : ℕ) : ℝ)) + 1 / ((10 ^ 7 : ℕ) : ℝ)) :=
  gaussian_last_exit_depth_m_sum_bound le_rfl 1 (by
    have h1 : Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ)) ≤ 4500 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith)

end BallotBessel.OmniSqrt2
