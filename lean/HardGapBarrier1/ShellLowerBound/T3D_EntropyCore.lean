/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib

set_option autoImplicit false

/-!
# Track 3D — Finite Shannon Entropy Core (`T3D_EntropyCore`)

Self-contained pure-Mathlib finite information theory for Tao's 2015 entropy decrement
argument (arXiv:1509.05422, §3):
1. Finite Shannon entropy `finEntropy`, conditional entropy `finCondEntropy`, and mutual
   information `finMutualInfo` on arbitrary `Finset` probability distributions.
2. Exact chain rule (`finEntropy_pair_eq`), non-negativity (`finEntropy_nonneg`,
   `finMutualInfo_nonneg`), subadditivity (`finEntropy_subadd`, `finCondEntropy_subadd`),
   cardinality bound (`finEntropy_le_log_card`), and injective relabeling invariance.
3. Weak uniform distribution (`finEntropy_weak_uniform`, Tao15 Lemma 3.3).
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real

/-- Valid probability mass function on a finite support `S`. -/
def IsFinPMF {α : Type*} (S : Finset α) (w : α → ℝ) : Prop :=
  (∀ a ∈ S, 0 ≤ w a) ∧ ∑ a ∈ S, w a = 1

/-- Shannon entropy `H(w) = ∑_{a ∈ S, w a ≠ 0} -w(a) log(w(a))` (natural log). -/
noncomputable def finEntropy {α : Type*} (S : Finset α) (w : α → ℝ) : ℝ :=
  ∑ a ∈ S, if w a = 0 then 0 else -(w a) * Real.log (w a)

/-- Marginal distribution of a pushforward `f : α → β` on `T`. -/
noncomputable def pushPMF {α β : Type*} (S : Finset α) (w : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ a ∈ S.filter (fun a => f a = b), w a

/-- Conditional entropy `H(f | g)` of two observables `f : α → β`, `g : α → γ` under `(S, w)`. -/
noncomputable def finCondEntropy {α β γ : Type*} (S : Finset α) (w : α → ℝ)
    (T : Finset β) (U : Finset γ) (f : α → β) (g : α → γ) : ℝ :=
  ∑ c ∈ U,
    if pushPMF S w g c = 0 then 0
    else pushPMF S w g c *
      finEntropy T (fun b => pushPMF S w (fun a => (f a, g a)) (b, c) / pushPMF S w g c)

/-- Mutual information `I(f; g) = H(f) + H(g) - H(f, g)`. -/
noncomputable def finMutualInfo {α β γ : Type*} (S : Finset α) (w : α → ℝ)
    (T : Finset β) (U : Finset γ) (f : α → β) (g : α → γ) : ℝ :=
  finEntropy T (pushPMF S w f) + finEntropy U (pushPMF S w g) -
    finEntropy (T ×ˢ U) (pushPMF S w (fun a => (f a, g a)))

/-- Each probability weight in a valid `IsFinPMF` satisfies `w a ≤ 1`. -/
lemma IsFinPMF.le_one {α : Type*} {S : Finset α} {w : α → ℝ} (hw : IsFinPMF S w)
    {a : α} (ha : a ∈ S) : w a ≤ 1 := by
  calc w a ≤ ∑ x ∈ S, w x := Finset.single_le_sum hw.1 ha
    _ = 1 := hw.2

/-- Pushforward of a valid PMF into any codomain finset containing the image is a valid PMF. -/
lemma IsFinPMF.push {α β : Type*} {S : Finset α} {w : α → ℝ} (hw : IsFinPMF S w)
    {T : Finset β} {f : α → β} (himg : ∀ a ∈ S, f a ∈ T) :
    IsFinPMF T (pushPMF S w f) := by
  refine ⟨fun b _ => Finset.sum_nonneg fun a ha => hw.1 a (Finset.mem_filter.mp ha).1, ?_⟩
  unfold pushPMF
  rw [Finset.sum_fiberwise_of_maps_to himg w]
  exact hw.2

/-- Marginal of a joint pushforward over the first coordinate equals the second pushforward. -/
lemma pushPMF_pair_sum_fst {α β γ : Type*} {S : Finset α} {w : α → ℝ}
    {T : Finset β} {f : α → β} {g : α → γ} (hf : ∀ a ∈ S, f a ∈ T) (c : γ) :
    ∑ b ∈ T, pushPMF S w (fun a => (f a, g a)) (b, c) = pushPMF S w g c := by
  unfold pushPMF
  trans (∑ b ∈ T, ∑ a ∈ (S.filter (fun a => g a = c)).filter (fun a => f a = b), w a)
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1; ext a; simp only [Finset.mem_filter, Prod.mk.injEq]; tauto
  · exact Finset.sum_fiberwise_of_maps_to (fun a ha => hf a (Finset.mem_filter.mp ha).1) w

/-- Marginal of a joint pushforward over the second coordinate equals the first pushforward. -/
lemma pushPMF_pair_sum_snd {α β γ : Type*} {S : Finset α} {w : α → ℝ}
    {U : Finset γ} {f : α → β} {g : α → γ} (hg : ∀ a ∈ S, g a ∈ U) (b : β) :
    ∑ c ∈ U, pushPMF S w (fun a => (f a, g a)) (b, c) = pushPMF S w f b := by
  unfold pushPMF
  trans (∑ c ∈ U, ∑ a ∈ (S.filter (fun a => f a = b)).filter (fun a => g a = c), w a)
  · refine Finset.sum_congr rfl fun c _ => ?_
    congr 1; ext a; simp only [Finset.mem_filter, Prod.mk.injEq]; tauto
  · exact Finset.sum_fiberwise_of_maps_to (fun a ha => hg a (Finset.mem_filter.mp ha).1) w

/-- Non-negativity of Shannon entropy: `0 ≤ H(w)`. -/
lemma finEntropy_nonneg {α : Type*} {S : Finset α} {w : α → ℝ} (hw : IsFinPMF S w) :
    0 ≤ finEntropy S w := by
  unfold finEntropy
  refine Finset.sum_nonneg fun a ha => ?_
  by_cases h0 : w a = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < w a := lt_of_le_of_ne (hw.1 a ha) (Ne.symm h0)
    have hle1 : w a ≤ 1 := hw.le_one ha
    have hlog : Real.log (w a) ≤ 0 := Real.log_nonpos hpos.le hle1
    nlinarith

/-- Cardinality upper bound on Shannon entropy: `H(w) ≤ log |S|` (for nonempty `S`). -/
lemma finEntropy_le_log_card {α : Type*} {S : Finset α} {w : α → ℝ} (hw : IsFinPMF S w)
    (hS : S.Nonempty) : finEntropy S w ≤ Real.log (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hdiff : finEntropy S w - Real.log (S.card : ℝ) ≤ 0 := by
    have h1 : Real.log (S.card : ℝ) = ∑ a ∈ S, w a * Real.log (S.card : ℝ) := by
      rw [← Finset.sum_mul, hw.2, one_mul]
    rw [h1]; unfold finEntropy; rw [← Finset.sum_sub_distrib]
    have hpt : ∀ a ∈ S,
        (if w a = 0 then 0 else -(w a) * Real.log (w a)) - w a * Real.log (S.card : ℝ) ≤
          1 / (S.card : ℝ) - w a := fun a ha => by
      by_cases h0 : w a = 0
      · simp only [h0, ↓reduceIte, zero_mul, sub_zero]; positivity
      · simp only [h0, ↓reduceIte]
        have hpos : 0 < w a := lt_of_le_of_ne (hw.1 a ha) (Ne.symm h0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hcard_pos hpos))
        have hrew : Real.log (1 / ((S.card : ℝ) * w a)) = -Real.log (w a) - Real.log (S.card : ℝ) := by
          rw [one_div, Real.log_inv, Real.log_mul hcard_pos.ne' hpos.ne']; ring
        rw [hrew] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hrhs : w a * (1 / ((S.card : ℝ) * w a) - 1) = 1 / (S.card : ℝ) - w a := by
          rw [mul_sub, mul_one, mul_one_div, mul_comm (S.card : ℝ), div_mul_eq_div_div, div_self hpos.ne']
        linarith
    calc ∑ a ∈ S, ((if w a = 0 then 0 else -(w a) * Real.log (w a)) - w a * Real.log (S.card : ℝ))
        ≤ ∑ a ∈ S, (1 / (S.card : ℝ) - w a) := Finset.sum_le_sum hpt
      _ = ∑ _a ∈ S, (1 / (S.card : ℝ)) - ∑ a ∈ S, w a := Finset.sum_sub_distrib _ _
      _ = (S.card : ℝ) * (1 / (S.card : ℝ)) - 1 := by rw [Finset.sum_const, nsmul_eq_mul, hw.2]
      _ = 0 := by rw [mul_one_div_cancel hcard_pos.ne', sub_self]
  linarith

/-- Chain rule: `H(f, g) = H(g) + H(f | g)`. -/
lemma finEntropy_pair_eq {α β γ : Type*} {S : Finset α} {w : α → ℝ} (hw : IsFinPMF S w)
    {T : Finset β} {U : Finset γ} {f : α → β} {g : α → γ}
    (hf : ∀ a ∈ S, f a ∈ T) (hg : ∀ a ∈ S, g a ∈ U) :
    finEntropy (T ×ˢ U) (pushPMF S w (fun a => (f a, g a))) =
      finEntropy U (pushPMF S w g) + finCondEntropy S w T U f g := by
  unfold finEntropy finCondEntropy
  rw [Finset.sum_product_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  set pc := pushPMF S w g c
  have hpc_nn : 0 ≤ pc := (hw.push hg).1 c hc
  by_cases hpc0 : pc = 0
  · simp only [hpc0, ↓reduceIte, zero_add]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hnn : 0 ≤ pushPMF S w (fun a => (f a, g a)) (b, c) :=
      (hw.push (fun a ha => Finset.mem_product.mpr ⟨hf a ha, hg a ha⟩)).1 (b, c)
        (Finset.mem_product.mpr ⟨hb, hc⟩)
    have hle : pushPMF S w (fun a => (f a, g a)) (b, c) ≤ pc := by
      dsimp only [pc]; rw [← pushPMF_pair_sum_fst hf c]
      exact Finset.single_le_sum (fun b' hb' =>
        (hw.push (fun a ha => Finset.mem_product.mpr ⟨hf a ha, hg a ha⟩)).1 (b', c)
          (Finset.mem_product.mpr ⟨hb', hc⟩)) hb
    have hp0 : pushPMF S w (fun a => (f a, g a)) (b, c) = 0 := le_antisymm (by linarith) hnn
    simp only [hp0, ↓reduceIte]
  · simp only [hpc0, ↓reduceIte]
    unfold finEntropy
    rw [Finset.mul_sum]
    have hpc_sum : -pc * Real.log pc =
        ∑ b ∈ T, -(pushPMF S w (fun a => (f a, g a)) (b, c)) * Real.log pc := by
      have h1 : ∑ b ∈ T, -(pushPMF S w (fun a => (f a, g a)) (b, c)) * Real.log pc =
          -(∑ b ∈ T, pushPMF S w (fun a => (f a, g a)) (b, c)) * Real.log pc := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      rw [h1, pushPMF_pair_sum_fst hf c]
    rw [hpc_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    dsimp only
    by_cases hpbc0 : pushPMF S w (fun a => (f a, g a)) (b, c) = 0
    · simp only [hpbc0, ↓reduceIte, zero_div, neg_zero, zero_mul, mul_zero, add_zero]
    · have hdiv_ne : pushPMF S w (fun a => (f a, g a)) (b, c) / pc ≠ 0 := div_ne_zero hpbc0 hpc0
      simp only [hpbc0, hdiv_ne, ↓reduceIte, Real.log_div hpbc0 hpc0]
      field_simp [hpc0]; ring

/-- Non-negativity of mutual information: `0 ≤ I(f; g)`. -/
lemma finMutualInfo_nonneg {α β γ : Type*} {S : Finset α} {w : α → ℝ} (hw : IsFinPMF S w)
    {T : Finset β} {U : Finset γ} {f : α → β} {g : α → γ}
    (hf : ∀ a ∈ S, f a ∈ T) (hg : ∀ a ∈ S, g a ∈ U) :
    0 ≤ finMutualInfo S w T U f g := by
  unfold finMutualInfo finEntropy
  have h1 : ∑ b ∈ T, (if pushPMF S w f b = 0 then 0 else -pushPMF S w f b * Real.log (pushPMF S w f b)) =
      ∑ x ∈ T ×ˢ U,
        if pushPMF S w (fun a => (f a, g a)) x = 0 then 0
        else -pushPMF S w (fun a => (f a, g a)) x * Real.log (pushPMF S w f x.1) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun b hb => ?_
    set pb := pushPMF S w f b
    by_cases hpb0 : pb = 0
    · simp only [hpb0, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun c hc => ?_
      have hnn : 0 ≤ pushPMF S w (fun a => (f a, g a)) (b, c) :=
        (hw.push (fun a ha => Finset.mem_product.mpr ⟨hf a ha, hg a ha⟩)).1 (b, c)
          (Finset.mem_product.mpr ⟨hb, hc⟩)
      have hle : pushPMF S w (fun a => (f a, g a)) (b, c) ≤ pb := by
        dsimp only [pb]; rw [← pushPMF_pair_sum_snd hg b]
        exact Finset.single_le_sum (fun c' hc' =>
          (hw.push (fun a ha => Finset.mem_product.mpr ⟨hf a ha, hg a ha⟩)).1 (b, c')
            (Finset.mem_product.mpr ⟨hb, hc'⟩)) hc
      have hp0 : pushPMF S w (fun a => (f a, g a)) (b, c) = 0 := le_antisymm (by linarith) hnn
      simp only [hp0, ↓reduceIte]
    · simp only [hpb0, ↓reduceIte]
      have hrew : ∑ c ∈ U, (if pushPMF S w (fun a => (f a, g a)) (b, c) = 0 then 0
            else -pushPMF S w (fun a => (f a, g a)) (b, c) * Real.log pb) =
          -(∑ c ∈ U, pushPMF S w (fun a => (f a, g a)) (b, c)) * Real.log pb := by
        rw [← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => by split_ifs with h <;> simp [h]
      rw [hrew, pushPMF_pair_sum_snd hg b]
  have h2 : ∑ c ∈ U, (if pushPMF S w g c = 0 then 0 else -pushPMF S w g c * Real.log (pushPMF S w g c)) =
      ∑ x ∈ T ×ˢ U,
        if pushPMF S w (fun a => (f a, g a)) x = 0 then 0
        else -pushPMF S w (fun a => (f a, g a)) x * Real.log (pushPMF S w g x.2) := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun c hc => ?_
    set pc := pushPMF S w g c
    by_cases hpc0 : pc = 0
    · simp only [hpc0, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun b hb => ?_
      have hnn : 0 ≤ pushPMF S w (fun a => (f a, g a)) (b, c) :=
        (hw.push (fun a ha => Finset.mem_product.mpr ⟨hf a ha, hg a ha⟩)).1 (b, c)
          (Finset.mem_product.mpr ⟨hb, hc⟩)
      have hle : pushPMF S w (fun a => (f a, g a)) (b, c) ≤ pc := by
        dsimp only [pc]; rw [← pushPMF_pair_sum_fst hf c]
        exact Finset.single_le_sum (fun b' hb' =>
          (hw.push (fun a ha => Finset.mem_product.mpr ⟨hf a ha, hg a ha⟩)).1 (b', c)
            (Finset.mem_product.mpr ⟨hb', hc⟩)) hb
      have hp0 : pushPMF S w (fun a => (f a, g a)) (b, c) = 0 := le_antisymm (by linarith) hnn
      simp only [hp0, ↓reduceIte]
    · simp only [hpc0, ↓reduceIte]
      have hrew : ∑ b ∈ T, (if pushPMF S w (fun a => (f a, g a)) (b, c) = 0 then 0
            else -pushPMF S w (fun a => (f a, g a)) (b, c) * Real.log pc) =
          -(∑ b ∈ T, pushPMF S w (fun a => (f a, g a)) (b, c)) * Real.log pc := by
        rw [← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by split_ifs with h <;> simp [h]
      rw [hrew, pushPMF_pair_sum_fst hf c]
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hpt : ∀ x ∈ T ×ˢ U,
      pushPMF S w (fun a => (f a, g a)) x - pushPMF S w f x.1 * pushPMF S w g x.2 ≤
        (if pushPMF S w (fun a => (f a, g a)) x = 0 then 0
         else -pushPMF S w (fun a => (f a, g a)) x * Real.log (pushPMF S w f x.1)) +
        (if pushPMF S w (fun a => (f a, g a)) x = 0 then 0
         else -pushPMF S w (fun a => (f a, g a)) x * Real.log (pushPMF S w g x.2)) -
        (if pushPMF S w (fun a => (f a, g a)) x = 0 then 0
         else -pushPMF S w (fun a => (f a, g a)) x * Real.log (pushPMF S w (fun a => (f a, g a)) x)) := by
    intro x hx
    rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
    set pxy := pushPMF S w (fun a => (f a, g a)) x
    set px := pushPMF S w f x.1
    set py := pushPMF S w g x.2
    have hpx_nn : 0 ≤ px := (hw.push hf).1 x.1 hx1
    have hpy_nn : 0 ≤ py := (hw.push hg).1 x.2 hx2
    by_cases h0 : pxy = 0
    · simp only [h0, ↓reduceIte, zero_add, sub_zero, zero_sub]
      nlinarith
    · simp only [h0, ↓reduceIte]
      have hpxy_pos : 0 < pxy := lt_of_le_of_ne
        ((hw.push (fun a ha => Finset.mem_product.mpr ⟨hf a ha, hg a ha⟩)).1 x hx) (Ne.symm h0)
      have hpx_pos : 0 < px := lt_of_lt_of_le hpxy_pos (by
        dsimp only [px, pxy]; rw [← pushPMF_pair_sum_snd hg x.1]
        exact Finset.single_le_sum (fun c hc =>
          (hw.push (fun a ha => Finset.mem_product.mpr ⟨hf a ha, hg a ha⟩)).1 (x.1, c)
            (Finset.mem_product.mpr ⟨hx1, hc⟩)) hx2)
      have hpy_pos : 0 < py := lt_of_lt_of_le hpxy_pos (by
        dsimp only [py, pxy]; rw [← pushPMF_pair_sum_fst hf x.2]
        exact Finset.single_le_sum (fun b hb =>
          (hw.push (fun a ha => Finset.mem_product.mpr ⟨hf a ha, hg a ha⟩)).1 (b, x.2)
            (Finset.mem_product.mpr ⟨hb, hx2⟩)) hx1)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hpx_pos hpy_pos) hpxy_pos)
      rw [Real.log_div (mul_pos hpx_pos hpy_pos).ne' hpxy_pos.ne',
        Real.log_mul hpx_pos.ne' hpy_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpxy_pos.le
      have hrhs : pxy * (px * py / pxy - 1) = px * py - pxy := by field_simp [hpxy_pos.ne']
      linarith
  have hsum_zero : ∑ x ∈ T ×ˢ U, (pushPMF S w (fun a => (f a, g a)) x -
      pushPMF S w f x.1 * pushPMF S w g x.2) = 0 := by
    rw [Finset.sum_sub_distrib,
      (hw.push (fun a ha => Finset.mem_product.mpr ⟨hf a ha, hg a ha⟩)).2]
    have hprod : ∑ x ∈ T ×ˢ U, pushPMF S w f x.1 * pushPMF S w g x.2 =
        (∑ b ∈ T, pushPMF S w f b) * (∑ c ∈ U, pushPMF S w g c) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact (Finset.mul_sum U (fun c => pushPMF S w g c) (pushPMF S w f b)).symm
    rw [hprod, (hw.push hf).2, (hw.push hg).2, mul_one, sub_self]
  linarith [Finset.sum_le_sum hpt]

/-- Subadditivity of Shannon entropy: `H(f, g) ≤ H(f) + H(g)`. -/
lemma finEntropy_subadd {α β γ : Type*} {S : Finset α} {w : α → ℝ} (hw : IsFinPMF S w)
    {T : Finset β} {U : Finset γ} {f : α → β} {g : α → γ}
    (hf : ∀ a ∈ S, f a ∈ T) (hg : ∀ a ∈ S, g a ∈ U) :
    finEntropy (T ×ˢ U) (pushPMF S w (fun a => (f a, g a))) ≤
      finEntropy T (pushPMF S w f) + finEntropy U (pushPMF S w g) := by
  have := finMutualInfo_nonneg hw hf hg
  unfold finMutualInfo at this; linarith

/-- Conditioning reduces entropy: `H(f | g) ≤ H(f)`. -/
lemma finCondEntropy_le {α β γ : Type*} {S : Finset α} {w : α → ℝ} (hw : IsFinPMF S w)
    {T : Finset β} {U : Finset γ} {f : α → β} {g : α → γ}
    (hf : ∀ a ∈ S, f a ∈ T) (hg : ∀ a ∈ S, g a ∈ U) :
    finCondEntropy S w T U f g ≤ finEntropy T (pushPMF S w f) := by
  linarith [finEntropy_pair_eq hw hf hg, finEntropy_subadd hw hf hg]

/-- Relative subadditivity: `H((f, g) | h) ≤ H(f | h) + H(g | h)`. -/
lemma finCondEntropy_subadd {α β γ δ : Type*} {S : Finset α} {w : α → ℝ} (hw : IsFinPMF S w)
    {T : Finset β} {U : Finset γ} {V : Finset δ} {f : α → β} {g : α → γ} {h : α → δ}
    (hf : ∀ a ∈ S, f a ∈ T) (hg : ∀ a ∈ S, g a ∈ U) (hh : ∀ a ∈ S, h a ∈ V) :
    finCondEntropy S w (T ×ˢ U) V (fun a => (f a, g a)) h ≤
      finCondEntropy S w T V f h + finCondEntropy S w U V g h := by
  unfold finCondEntropy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  set pd := pushPMF S w h d
  by_cases hpd0 : pd = 0
  · simp [hpd0]
  · simp only [hpd0, ↓reduceIte]
    have hpd_pos : 0 < pd := lt_of_le_of_ne ((hw.push hh).1 d hd) (Ne.symm hpd0)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hpd_pos.le
    let Sd := S.filter (fun a => h a = d)
    let wd : α → ℝ := fun a => w a / pd
    have hwd : IsFinPMF Sd wd := by
      refine ⟨fun a ha => div_nonneg (hw.1 a (Finset.mem_filter.mp ha).1) hpd_pos.le, ?_⟩
      dsimp only [wd, Sd]
      rw [← Finset.sum_div]
      exact div_self hpd0
    have hsub := finEntropy_subadd hwd (f := f) (g := g)
      (fun a ha => hf a (Finset.mem_filter.mp ha).1)
      (fun a ha => hg a (Finset.mem_filter.mp ha).1)
    have hfg : pushPMF Sd wd (fun a => (f a, g a)) =
        fun bc => pushPMF S w (fun a => ((f a, g a), h a)) (bc, d) / pd := by
      ext ⟨b, c⟩; unfold pushPMF; dsimp only [wd, Sd]
      rw [← Finset.sum_div]; congr 1; congr 1; ext a
      simp only [Finset.mem_filter, Prod.mk.injEq]; tauto
    have hf' : pushPMF Sd wd f = fun b => pushPMF S w (fun a => (f a, h a)) (b, d) / pd := by
      ext b; unfold pushPMF; dsimp only [wd, Sd]
      rw [← Finset.sum_div]; congr 1; congr 1; ext a
      simp only [Finset.mem_filter, Prod.mk.injEq]; tauto
    have hg' : pushPMF Sd wd g = fun c => pushPMF S w (fun a => (g a, h a)) (c, d) / pd := by
      ext c; unfold pushPMF; dsimp only [wd, Sd]
      rw [← Finset.sum_div]; congr 1; congr 1; ext a
      simp only [Finset.mem_filter, Prod.mk.injEq]; tauto
    rwa [hfg, hf', hg'] at hsub

/-- Entropy invariance under injective relabeling of an observable. -/
lemma finEntropy_push_comp_inj {α β γ : Type*} {S : Finset α} {w : α → ℝ}
    {T : Finset β} {U : Finset γ} {f : α → β} {φ : β → γ}
    (hf : ∀ a ∈ S, f a ∈ T) (hφ_maps : ∀ b ∈ T, φ b ∈ U)
    (hφ_inj : Set.InjOn φ T) :
    finEntropy U (pushPMF S w (fun a => φ (f a))) = finEntropy T (pushPMF S w f) := by
  unfold finEntropy
  have hsub : T.image φ ⊆ U := fun c hc => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc; exact hφ_maps b hb
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hpmf : pushPMF S w (fun a => φ (f a)) (φ b) = pushPMF S w f b := by
      unfold pushPMF; congr 1; ext a
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨ha, h⟩ => ⟨ha, hφ_inj (hf a ha) hb h⟩, fun ⟨ha, h⟩ => ⟨ha, h ▸ rfl⟩⟩
    rw [hpmf]
  · intro c _ hnot
    have hzero : pushPMF S w (fun a => φ (f a)) c = 0 := by
      unfold pushPMF
      refine Finset.sum_eq_zero fun a ha => ?_
      exfalso; apply hnot
      exact Finset.mem_image.mpr ⟨f a, hf a (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
    simp [hzero]

/-- **Weak Uniform Distribution (`finEntropy_weak_uniform`, Tao15 Lemma 3.3):**
If a PMF `q` on a finite set `Y` satisfies `H(q) ≥ log |Y| - η`, and `E ⊆ Y` has
`|E| ≤ exp(-Δ) * |Y|` (`Δ > 0`), then `∑_{y ∈ E} q(y) ≤ (η + log 2) / Δ`. -/
theorem finEntropy_weak_uniform {α : Type*} {Y E : Finset α} {q : α → ℝ}
    (hq : IsFinPMF Y q) (hEY : E ⊆ Y) (hY : Y.Nonempty)
    {η Δ : ℝ} (hΔ : 0 < Δ)
    (hH : Real.log (Y.card : ℝ) - η ≤ finEntropy Y q)
    (hE_card : (E.card : ℝ) ≤ Real.exp (-Δ) * (Y.card : ℝ)) :
    ∑ y ∈ E, q y ≤ (η + Real.log 2) / Δ := by
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  set pE : ℝ := ∑ y ∈ E, q y
  have hpE_nn : 0 ≤ pE := Finset.sum_nonneg fun y hy => hq.1 y (hEY hy)
  have hcomp_sum : ∑ y ∈ Y \ E, q y = 1 - pE := by
    have h := Finset.sum_sdiff hEY (f := q)
    linarith [hq.2]
  have hpE_le1 : pE ≤ 1 := by
    have hnn : 0 ≤ ∑ y ∈ Y \ E, q y := Finset.sum_nonneg fun y hy => hq.1 y (Finset.sdiff_subset hy)
    linarith
  by_cases hpE0 : pE = 0
  · rw [hpE0]; refine div_nonneg ?_ hΔ.le
    have hH_le := finEntropy_le_log_card hq hY
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hpE_pos : 0 < pE := lt_of_le_of_ne hpE_nn (Ne.symm hpE0)
  have hE_ne : E.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [pE, h] at hpE0
  have hsplit : finEntropy Y q =
      (∑ y ∈ E, if q y = 0 then 0 else -(q y) * Real.log (q y)) +
        ∑ y ∈ Y \ E, if q y = 0 then 0 else -(q y) * Real.log (q y) := by
    unfold finEntropy
    rw [← Finset.sum_sdiff hEY, add_comm]
  have hE_part : (∑ y ∈ E, if q y = 0 then 0 else -(q y) * Real.log (q y)) ≤
      pE * Real.log (E.card : ℝ) - pE * Real.log pE := by
    have hpmfE : IsFinPMF E (fun y => q y / pE) :=
      ⟨fun y hy => div_nonneg (hq.1 y (hEY hy)) hpE_pos.le, by rw [← Finset.sum_div]; exact div_self hpE0⟩
    have hle := finEntropy_le_log_card hpmfE hE_ne
    have hmul := mul_le_mul_of_nonneg_left hle hpE_pos.le
    have heq : ∑ y ∈ E, (if q y = 0 then 0 else -(q y) * Real.log (q y)) =
        pE * finEntropy E (fun y => q y / pE) - pE * Real.log pE := by
      unfold finEntropy; rw [Finset.mul_sum]
      have hsub_eq : pE * Real.log pE = ∑ y ∈ E, q y * Real.log pE := by rw [← Finset.sum_mul]
      rw [hsub_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h0 : q y = 0
      · simp [h0]
      · have hd : q y / pE ≠ 0 := div_ne_zero h0 hpE0
        simp only [h0, hd, ↓reduceIte, Real.log_div h0 hpE0]
        field_simp [hpE0]; ring
    linarith
  have hC_part : (∑ y ∈ Y \ E, if q y = 0 then 0 else -(q y) * Real.log (q y)) ≤
      (1 - pE) * Real.log (Y.card : ℝ) +
        (if 1 - pE = 0 then 0 else -(1 - pE) * Real.log (1 - pE)) := by
    by_cases hc0 : 1 - pE = 0
    · simp only [hc0, zero_mul, ↓reduceIte, add_zero]
      have hzero : ∀ y ∈ Y \ E, q y = 0 := fun y hy => by
        have hnn : 0 ≤ q y := hq.1 y (Finset.sdiff_subset hy)
        have hle : q y ≤ ∑ z ∈ Y \ E, q z := Finset.single_le_sum (fun z hz => hq.1 z (Finset.sdiff_subset hz)) hy
        linarith
      rw [Finset.sum_eq_zero fun y hy => by simp [hzero y hy]]
    · simp only [hc0, ↓reduceIte]
      have hc_pos : 0 < 1 - pE := lt_of_le_of_ne (by linarith) (Ne.symm hc0)
      have hC_ne : (Y \ E).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        simp [h] at hcomp_sum; linarith
      have hpmfC : IsFinPMF (Y \ E) (fun y => q y / (1 - pE)) :=
        ⟨fun y hy => div_nonneg (hq.1 y (Finset.sdiff_subset hy)) hc_pos.le,
          by rw [← Finset.sum_div, hcomp_sum]; exact div_self hc0⟩
      have hle := (finEntropy_le_log_card hpmfC hC_ne).trans
        (Real.log_le_log (Nat.cast_pos.mpr hC_ne.card_pos)
          (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)))
      have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
      have heq : ∑ y ∈ Y \ E, (if q y = 0 then 0 else -(q y) * Real.log (q y)) =
          (1 - pE) * finEntropy (Y \ E) (fun y => q y / (1 - pE)) - (1 - pE) * Real.log (1 - pE) := by
        unfold finEntropy; rw [Finset.mul_sum]
        have hsub_eq : (1 - pE) * Real.log (1 - pE) = ∑ y ∈ Y \ E, q y * Real.log (1 - pE) := by
          rw [← Finset.sum_mul, hcomp_sum]
        rw [hsub_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h0 : q y = 0
        · simp [h0]
        · have hd : q y / (1 - pE) ≠ 0 := div_ne_zero h0 hc0
          simp only [h0, hd, ↓reduceIte, Real.log_div h0 hc0]
          field_simp [hc0]; ring
      linarith
  have hbin : -pE * Real.log pE + (if 1 - pE = 0 then 0 else -(1 - pE) * Real.log (1 - pE)) ≤ Real.log 2 := by
    let wb : Bool → ℝ := fun b => if b then pE else 1 - pE
    have hwb : IsFinPMF (Finset.univ : Finset Bool) wb := by
      refine ⟨fun b _ => by cases b <;> simp [wb] <;> linarith, ?_⟩
      simp [wb]
    have hbd := finEntropy_le_log_card hwb ⟨true, Finset.mem_univ true⟩
    unfold finEntropy at hbd
    rw [Fintype.sum_bool] at hbd
    simp only [wb, ↓reduceIte, Bool.false_eq_true, hpE0, Finset.card_univ, Fintype.card_bool,
      Nat.cast_ofNat] at hbd
    linarith
  have hlogE : Real.log (E.card : ℝ) ≤ Real.log (Y.card : ℝ) - Δ := by
    have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_ne.card_pos
    have h1 := Real.log_le_log hE_pos hE_card
    rw [Real.log_mul (Real.exp_pos _).ne' hY_pos.ne', Real.log_exp] at h1
    linarith
  have hmulE : pE * Real.log (E.card : ℝ) ≤ pE * (Real.log (Y.card : ℝ) - Δ) :=
    mul_le_mul_of_nonneg_left hlogE hpE_pos.le
  rw [le_div_iff₀ hΔ]
  linarith

/-- Non-vacuity witness for `T3D_EntropyCore`. -/
example : finEntropy ({0, 1} : Finset ℕ) (fun _ => (1 / 2 : ℝ)) = Real.log 2 := by
  unfold finEntropy
  rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
  norm_num [Real.log_div]
  ring

end HardGapBarrier1.ShellLowerBound
