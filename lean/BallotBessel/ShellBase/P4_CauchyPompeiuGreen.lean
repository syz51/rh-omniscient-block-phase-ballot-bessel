/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P4A_CauchyPompeiuRect

/-!
# Pure-Mathlib Formalization — Part 4: Telescoped Cauchy–Pompeiu Strip Identity & Lipschitz Phase

Proves (100% pure-Mathlib, zero `sorry`, zero unformalized analytic assumptions):
1. `phaseInterpolant_lipschitz`: `PhaseInterpolantOn T₁ T₂ M_sl θ` implies `θ` is `M_sl`-Lipschitz
   on `[T₁, T₂]`.
2. `cauchy_pompeiu_strip_split`: telescopes `cauchy_pompeiu_rect_holo_phase` across the finitely
   many critical-line zeros in `[T₁, T₂]` on ANY zero-free vertical strip `[a, b] × [T₁, T₂]`.
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators Topology
open Real Complex MeasureTheory Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1

noncomputable section

private lemma fin_sum_sub_succ {α : Type*} [AddCommGroup α] :
    ∀ {N : ℕ} (f : Fin (N + 1) → α),
      ∑ i : Fin N, (f i.succ - f i.castSucc) = f ⟨N, Nat.lt_succ_self N⟩ - f 0
  | 0, f => by simp
  | N + 1, f => by
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.succ_castSucc]
      rw [fin_sum_sub_succ (fun i : Fin (N + 1) => f i.castSucc)]
      have h0 : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).castSucc = ⟨N, by omega⟩ := Fin.ext rfl
      have h1 : (Fin.last N).castSucc = ⟨N, by omega⟩ := Fin.ext rfl
      have h2 : (Fin.last N).succ = ⟨N + 1, by omega⟩ := Fin.ext rfl
      rw [Fin.castSucc_zero, h0, h1, h2]
      abel

private lemma intervalIntegrable_fin_sum {a b : ℝ} :
    ∀ {N : ℕ} (f : Fin N → ℝ → ℂ),
      (∀ i : Fin N, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x => ∑ i : Fin N, f i x) volume a b
  | 0, _, _ => by simp
  | N + 1, f, hf => by
      simp_rw [Fin.sum_univ_castSucc]
      exact (intervalIntegrable_fin_sum (fun i => f i.castSucc) (fun i => hf i.castSucc)).add (hf (Fin.last N))

private lemma intervalIntegral_fin_sum {a b : ℝ} :
    ∀ {N : ℕ} (f : Fin N → ℝ → ℂ),
      (∀ i : Fin N, IntervalIntegrable (f i) volume a b) →
      ∑ i : Fin N, ∫ x in a..b, f i x = ∫ x in a..b, ∑ i : Fin N, f i x
  | 0, _, _ => by simp
  | N + 1, f, hf => by
      rw [Fin.sum_univ_castSucc, intervalIntegral_fin_sum (fun i => f i.castSucc) (fun i => hf i.castSucc)]
      simp_rw [Fin.sum_univ_castSucc]
      rw [← intervalIntegral.integral_add
        (intervalIntegrable_fin_sum (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last N))]

private lemma slice_snd_cont {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {F : X × Y → Z} {s : Set X} {t : Set Y}
    (hF : ContinuousOn F (s ×ˢ t)) {x : X} (hx : x ∈ s) :
    ContinuousOn (fun y => F (x, y)) t :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _y hy => ⟨hx, hy⟩

/-- Sorted finite partition of `[T₁, T₂]` by the critical-line zeros of `riemannZeta` in `[T₁, T₂]`. -/
private lemma exists_zero_partition {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    ∃ (N : ℕ) (y : Fin (N + 1) → ℝ),
      y 0 = T₁ ∧ y ⟨N, Nat.lt_succ_self N⟩ = T₂ ∧
      (∀ i : Fin N, y i.castSucc ≤ y i.succ) ∧
      (∀ i : Fin N, ∀ u ∈ Set.Ioo (y i.castSucc) (y i.succ), riemannZeta (sline u) ≠ 0) := by
  let S : Finset ℝ := (critZerosIn_finite T₁ T₂).toFinset
  let n : ℕ := S.card
  let emb := S.orderEmbOfFin (rfl : S.card = n)
  let N : ℕ := n + 1
  let y : Fin (N + 1) → ℝ := fun i =>
    if h0 : i.1 = 0 then T₁
    else if hN : i.1 = N then T₂
    else emb ⟨i.1 - 1, by omega⟩
  refine ⟨N, y, by simp [y], by simp [y, N], ?_, ?_⟩
  · intro i
    dsimp only [y]
    have hi : i.1 < n + 1 := i.2
    split_ifs
    · linarith
    · exact hT
    · exact ((critZerosIn_finite T₁ T₂).mem_toFinset.mp (S.orderEmbOfFin_mem rfl _)).1
    · simp only [Fin.val_castSucc, Fin.val_succ, N, n] at *; omega
    · simp only [Fin.val_castSucc, Fin.val_succ, N, n] at *; omega
    · simp only [Fin.val_castSucc, Fin.val_succ, N, n] at *; omega
    · simp only [Fin.val_castSucc, Fin.val_succ, N, n] at *; omega
    · exact ((critZerosIn_finite T₁ T₂).mem_toFinset.mp (S.orderEmbOfFin_mem rfl _)).2.1
    · exact emb.monotone (Fin.mk_le_mk.mpr (by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega))
  · intro i u hu hζu
    have hy1 : T₁ ≤ y i.castSucc := by
      dsimp only [y]; split_ifs with h1 h2
      · exact le_rfl
      · exact hT
      · exact ((critZerosIn_finite T₁ T₂).mem_toFinset.mp (S.orderEmbOfFin_mem rfl _)).1
    have hy2 : y i.succ ≤ T₂ := by
      dsimp only [y]; split_ifs with h1 h2
      · exact hT
      · exact le_rfl
      · exact ((critZerosIn_finite T₁ T₂).mem_toFinset.mp (S.orderEmbOfFin_mem rfl _)).2.1
    have huS : u ∈ S := (critZerosIn_finite T₁ T₂).mem_toFinset.mpr ⟨by linarith [hu.1], by linarith [hu.2], hζu⟩
    have hu_mem : u ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact huS
    obtain ⟨j, hj⟩ := hu_mem
    have hlo : i.1 ≤ j.1 := by
      by_cases h0 : i.1 = 0
      · omega
      · have hne : i.1 ≠ N := by omega
        have h0' : i ≠ 0 := fun h => h0 (by simp [h])
        have heq : y i.castSucc = emb ⟨i.1 - 1, by omega⟩ := by
          simp [y, h0', hne]
        have hlt : emb ⟨i.1 - 1, by omega⟩ < emb j := by rw [← heq, hj]; exact hu.1
        have := Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp hlt)
        omega
    have hhi : j.1 < i.1 := by
      by_cases hlast : i.1 + 1 = N
      · omega
      · have heq : y i.succ = emb ⟨i.1, by omega⟩ := by
          simp [y, hlast]
        have hlt : emb j < emb ⟨i.1, by omega⟩ := by rw [← heq, hj]; exact hu.2
        exact Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp hlt)
    omega

/-- Any `PhaseInterpolantOn T₁ T₂ M_sl θ` is `M_sl`-Lipschitz on `[T₁, T₂]`. -/
theorem phaseInterpolant_lipschitz {T₁ T₂ M_sl : ℝ} {θ : ℝ → ℝ}
    (hP : PhaseInterpolantOn T₁ T₂ M_sl θ) :
    ∀ u ∈ Set.Icc T₁ T₂, ∀ v ∈ Set.Icc T₁ T₂, |θ u - θ v| ≤ M_sl * |u - v| := by
  intro u hu v hv
  wlog hle : u ≤ v generalizing u v
  · rw [abs_sub_comm (θ u), abs_sub_comm u]; exact this v hv u hu (le_of_not_ge hle)
  rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hT : T₁ ≤ T₂ := hu.1.trans hu.2
  obtain ⟨N, y, hy0, hyN, hymono, hyfree⟩ := exists_zero_partition hT
  have hMVT : ∀ {a b : ℝ}, T₁ ≤ a → a ≤ b → b ≤ T₂ →
      (∀ x ∈ Set.Ioo a b, riemannZeta (sline x) ≠ 0) →
      |θ b - θ a| ≤ M_sl * (b - a) := fun {a b} ha hab hb hfree => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope θ hlt
      (hP.2.1.mono fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩)
      (fun x hx => ((hP.2.2.2 a b ha hlt hb hfree).1 x hx).1.differentiableWithinAt)
    have hbd := ((hP.2.2.2 a b ha hlt hb hfree).1 c hc).2
    rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hbd
    exact hbd
  let z : Fin (N + 1) → ℝ := fun i => max u (min v (y i))
  have hz0 : z 0 = u := by simp [z, hy0, min_eq_right (hu.1.trans hle), hu.1]
  have hzN : z ⟨N, Nat.lt_succ_self N⟩ = v := by simp [z, hyN, min_eq_left hv.2, hle]
  have hz_mono : ∀ i : Fin N, z i.castSucc ≤ z i.succ := fun i =>
    max_le_max_left u (min_le_min_left v (hymono i))
  have htel : θ v - θ u = ∑ i : Fin N, (θ (z i.succ) - θ (z i.castSucc)) := by
    rw [fin_sum_sub_succ (fun i => θ (z i)), hzN, hz0]
  have htel_x : v - u = ∑ i : Fin N, (z i.succ - z i.castSucc) := by
    rw [fin_sum_sub_succ z, hzN, hz0]
  rw [abs_sub_comm, htel, htel_x, Finset.mul_sum]
  calc |∑ i : Fin N, (θ (z i.succ) - θ (z i.castSucc))|
      ≤ ∑ i : Fin N, |θ (z i.succ) - θ (z i.castSucc)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, M_sl * (z i.succ - z i.castSucc) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : T₁ ≤ z i.castSucc := hu.1.trans (le_max_left _ _)
        have h2 : z i.succ ≤ T₂ := max_le (hle.trans hv.2) ((min_le_left _ _).trans hv.2)
        refine hMVT h1 (hz_mono i) h2 fun x hx => ?_
        refine hyfree i x ⟨?_, ?_⟩
        · have h1' : min v (y i.castSucc) < x := lt_of_le_of_lt (le_max_right _ _) hx.1
          have h2' : x < v := lt_of_lt_of_le hx.2 (max_le hle (min_le_left _ _))
          rcases min_cases v (y i.castSucc) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
        · have h1' : u < x := lt_of_le_of_lt (le_max_left _ _) hx.1
          have hx2 : x < max u (min v (y i.succ)) := hx.2
          rcases max_cases u (min v (y i.succ)) with ⟨hm, _⟩ | ⟨hm, _⟩
          · linarith
          · exact lt_of_lt_of_le (hm ▸ hx2) (min_le_right _ _)

set_option maxHeartbeats 600000 in
/-- **Telescoped Cauchy–Pompeiu Identity on any Zero-Free Vertical Strip `[a, b] × [T₁, T₂]`:**
Applies `cauchy_pompeiu_rect_holo_phase` to each zero-free subinterval `[y_j, y_{j+1}]` and
telescopes all interior horizontal cuts to zero. -/
theorem cauchy_pompeiu_strip_split {a b T₁ T₂ M_sl : ℝ} (hab : a ≤ b) (hT : T₁ ≤ T₂)
    {H K : ℂ → ℂ} {θ : ℝ → ℝ}
    (hH : ∀ σ ∈ Set.Icc a b, ∀ u ∈ Set.Icc T₁ T₂, AnalyticAt ℂ H ((σ : ℂ) + (u : ℂ) * Complex.I))
    (hK : ∀ σ ∈ Set.Icc a b, ∀ u ∈ Set.Icc T₁ T₂, AnalyticAt ℂ K ((σ : ℂ) + (u : ℂ) * Complex.I))
    (hP : PhaseInterpolantOn T₁ T₂ M_sl θ) :
    let g : ℂ → ℂ := fun s => H s - F0Phase θ s.im * K s
    (∫ u in T₁..T₂, g ((b : ℂ) + (u : ℂ) * Complex.I)) -
    (∫ u in T₁..T₂, g ((a : ℂ) + (u : ℂ) * Complex.I)) +
    Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (T₂ : ℂ) * Complex.I)) -
    Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (T₁ : ℂ) * Complex.I)) =
    ∫ σ in a..b, ∫ u in T₁..T₂,
      ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) := by
  intro g
  have hMsl : 0 ≤ M_sl := hP.1
  obtain ⟨N, y, hy0, hyN, hymono, hyfree⟩ := exists_zero_partition hT
  have hy_in : ∀ i : Fin (N + 1), y i ∈ Set.Icc T₁ T₂ := fun i => by
    have hmon : Monotone y := Fin.monotone_iff_le_succ.mpr hymono
    exact ⟨hy0 ▸ hmon (Fin.zero_le i), hyN ▸ hmon (Fin.le_last i)⟩
  have hsub : ∀ i : Fin N,
      (∫ u in (y i.castSucc)..(y i.succ), g ((b : ℂ) + (u : ℂ) * Complex.I)) -
      (∫ u in (y i.castSucc)..(y i.succ), g ((a : ℂ) + (u : ℂ) * Complex.I)) +
      Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (y i.succ : ℂ) * Complex.I)) -
      Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (y i.castSucc : ℂ) * Complex.I)) =
      ∫ σ in a..b, ∫ u in (y i.castSucc)..(y i.succ),
        ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) := fun i => by
    rcases eq_or_lt_of_le (hymono i) with heq | hlt
    · simp [heq]
    have hopen := hP.2.2.2 (y i.castSucc) (y i.succ) (hy_in i.castSucc).1 hlt (hy_in i.succ).2 (hyfree i)
    exact cauchy_pompeiu_rect_holo_phase hab (hymono i) hP.1
      (fun σ hσ u hu => hH σ hσ u ⟨(hy_in i.castSucc).1.trans hu.1, hu.2.trans (hy_in i.succ).2⟩)
      (fun σ hσ u hu => hK σ hσ u ⟨(hy_in i.castSucc).1.trans hu.1, hu.2.trans (hy_in i.succ).2⟩)
      (hP.2.1.mono fun u hu => ⟨(hy_in i.castSucc).1.trans hu.1, hu.2.trans (hy_in i.succ).2⟩)
      hopen.1 hopen.2
  have hmap_cont : Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ => H ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc T₁ T₂) :=
    fun p hp => ContinuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (g := H)
      (hH p.1 hp.1 p.2 hp.2).continuousAt hmap_cont.continuousWithinAt
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ => K ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc T₁ T₂) :=
    fun p hp => ContinuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (g := K)
      (hK p.1 hp.1 p.2 hp.2).continuousAt hmap_cont.continuousWithinAt
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ => g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc T₁ T₂) :=
    (hH_cont.sub (((continuousOn_F0Phase hP.2.1).comp
      (continuous_snd.continuousOn (s := Set.Icc a b ×ˢ Set.Icc T₁ T₂)) fun _ hp => hp.2).mul hK_cont)).congr
      fun p _ => by simp [g]
  obtain ⟨M_K, hM_K⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
  have hsum_eq := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hsub i
  have hsum_V : ∀ σ ∈ Set.Icc a b,
      ∑ i : Fin N, ∫ u in (y i.castSucc)..(y i.succ), g ((σ : ℂ) + (u : ℂ) * Complex.I) =
      ∫ u in T₁..T₂, g ((σ : ℂ) + (u : ℂ) * Complex.I) := fun σ hσ => by
    have hc_all : ContinuousOn (fun u : ℝ => g ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) :=
      slice_snd_cont hg_cont hσ
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => if hk : k ≤ N then y ⟨k, Nat.lt_succ_of_le hk⟩ else T₂)
      (f := fun u => g ((σ : ℂ) + (u : ℂ) * Complex.I)) (n := N) (fun k hk => by
        simp only [hk.le, Nat.le_of_lt_succ (Nat.succ_lt_succ hk), ↓reduceDIte]
        have hc : ContinuousOn (fun u : ℝ => g ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (y ⟨k, by omega⟩) (y ⟨k + 1, by omega⟩)) :=
          hc_all.mono (show Set.Icc (y ⟨k, by omega⟩) (y ⟨k + 1, by omega⟩) ⊆ Set.Icc T₁ T₂ from
            fun u hu => ⟨(hy_in ⟨k, by omega⟩).1.trans hu.1, hu.2.trans (hy_in ⟨k + 1, by omega⟩).2⟩)
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) (hymono ⟨k, hk⟩)).mpr hc.integrableOn_Icc)
    simp only [Nat.zero_le, le_rfl, ↓reduceDIte, hyN] at h
    rw [show y ⟨0, Nat.zero_lt_succ N⟩ = T₁ from hy0] at h
    rw [← h, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.2.le, Nat.succ_le_of_lt i.2, ↓reduceDIte]; rfl
  have hsum_H : ∑ i : Fin N,
      (Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (y i.succ : ℂ) * Complex.I)) -
       Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (y i.castSucc : ℂ) * Complex.I))) =
      Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (T₂ : ℂ) * Complex.I)) -
      Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (T₁ : ℂ) * Complex.I)) := by
    rw [fin_sum_sub_succ (fun i => Complex.I * ∫ σ in a..b, g ((σ : ℂ) + (y i : ℂ) * Complex.I)), hyN, hy0]
  have hRHS_int : ∀ i : Fin N, ∀ σ ∈ Set.Icc a b,
      IntervalIntegrable (fun u => ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I))
        volume (y i.castSucc) (y i.succ) := fun i σ hσ => by
    rcases eq_or_lt_of_le (hymono i) with heq | hlt
    · simp [heq]
    have hopen := hP.2.2.2 (y i.castSucc) (y i.succ) (hy_in i.castSucc).1 hlt (hy_in i.succ).2 (hyfree i)
    have hK_slice : ContinuousOn (fun u : ℝ => K ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) :=
      slice_snd_cont hK_cont hσ
    have hmeas : AEStronglyMeasurable (fun u => ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u *
        K ((σ : ℂ) + (u : ℂ) * Complex.I)) (volume.restrict (Set.Ioo (y i.castSucc) (y i.succ))) :=
      (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hopen.2)).mul
        (continuousOn_F0Phase (hP.2.1.mono fun u hu => ⟨(hy_in i.castSucc).1.trans hu.1.le, hu.2.le.trans (hy_in i.succ).2⟩))).mul
        (hK_slice.mono (show Set.Ioo (y i.castSucc) (y i.succ) ⊆ Set.Icc T₁ T₂ from
          fun u hu => ⟨(hy_in i.castSucc).1.trans hu.1.le, hu.2.le.trans (hy_in i.succ).2⟩))).aestronglyMeasurable measurableSet_Ioo
    have hint_Ioo : IntegrableOn (fun u => ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u *
        K ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Ioo (y i.castSucc) (y i.succ)) := by
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (y i.castSucc) (y i.succ))) :=
        ⟨by simp [Real.volume_Ioo]⟩
      refine (integrable_const (4 * Real.pi * M_sl * M_K) : Integrable (fun _ : ℝ => 4 * Real.pi * M_sl * M_K)
        (volume.restrict (Set.Ioo (y i.castSucc) (y i.succ)))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [norm_mul, norm_mul, norm_F0Phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hopen.1 u hu).2 (by positivity))
        (hM_K (σ, u) ⟨hσ, ⟨(hy_in i.castSucc).1.trans hu.1.le, hu.2.le.trans (hy_in i.succ).2⟩⟩)
        (norm_nonneg _) (by positivity)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (hymono i)).mpr hint_Ioo
  have hRHS_outer : ∀ i : Fin N,
      IntervalIntegrable (fun σ => ∫ u in (y i.castSucc)..(y i.succ),
        ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I)) volume a b := fun i => by
    rcases eq_or_lt_of_le (hymono i) with heq | hlt
    · simp [heq]
    have hopen := hP.2.2.2 (y i.castSucc) (y i.succ) (hy_in i.castSucc).1 hlt (hy_in i.succ).2 (hyfree i)
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ =>
        ((4 * Real.pi * deriv θ p.2 : ℝ) : ℂ) * F0Phase θ p.2 * K ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
        (Set.Icc a b ×ˢ Set.Ioo (y i.castSucc) (y i.succ)) :=
      ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul (hopen.2.comp
            (continuous_snd.continuousOn (s := Set.Icc a b ×ˢ Set.Ioo (y i.castSucc) (y i.succ)))
            fun _ hp => hp.2))).mul
        ((continuousOn_F0Phase hP.2.1).comp
          (continuous_snd.continuousOn (s := Set.Icc a b ×ˢ Set.Ioo (y i.castSucc) (y i.succ))) fun _ hp =>
          ⟨(hy_in i.castSucc).1.trans hp.2.1.le, hp.2.2.le.trans (hy_in i.succ).2⟩)).mul
        (hK_cont.mono fun _ hp => ⟨hp.1, ⟨(hy_in i.castSucc).1.trans hp.2.1.le, hp.2.2.le.trans (hy_in i.succ).2⟩⟩)
    have hp : Integrable (fun p : ℝ × ℝ =>
        ((4 * Real.pi * deriv θ p.2 : ℝ) : ℂ) * F0Phase θ p.2 * K ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
        ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Ioo (y i.castSucc) (y i.succ)))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a b ×ˢ Set.Ioo (y i.castSucc) (y i.succ))) :=
        ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_lt_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Ioo])⟩
      refine (integrable_const (4 * Real.pi * M_sl * M_K) : Integrable (fun _ : ℝ × ℝ => 4 * Real.pi * M_sl * M_K)
        (volume.restrict (Set.Icc a b ×ˢ Set.Ioo (y i.castSucc) (y i.succ)))).mono'
        (hcont2.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Ioo)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)] with p hp
      rw [norm_mul, norm_mul, norm_F0Phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hopen.1 p.2 hp.2).2 (by positivity))
        (hM_K p ⟨hp.1, ⟨(hy_in i.castSucc).1.trans hp.2.1.le, hp.2.2.le.trans (hy_in i.succ).2⟩⟩)
        (norm_nonneg _) (by positivity)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (MeasureTheory.IntegrableOn.congr_fun hp.integral_prod_left (fun σ _ => by
        rw [intervalIntegral.integral_of_le (hymono i), MeasureTheory.integral_Ioc_eq_integral_Ioo]) measurableSet_Icc)
  have hLHS_sum : ∑ i : Fin N,
      ((∫ u in (y i.castSucc)..(y i.succ), g ((b : ℂ) + (u : ℂ) * Complex.I)) -
       (∫ u in (y i.castSucc)..(y i.succ), g ((a : ℂ) + (u : ℂ) * Complex.I)) +
       Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (y i.succ : ℂ) * Complex.I)) -
       Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (y i.castSucc : ℂ) * Complex.I))) =
      (∫ u in T₁..T₂, g ((b : ℂ) + (u : ℂ) * Complex.I)) -
      (∫ u in T₁..T₂, g ((a : ℂ) + (u : ℂ) * Complex.I)) +
      Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (T₂ : ℂ) * Complex.I)) -
      Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (T₁ : ℂ) * Complex.I)) := by
    have hsplit : ∀ i : Fin N,
        (∫ u in (y i.castSucc)..(y i.succ), g ((b : ℂ) + (u : ℂ) * Complex.I)) -
        (∫ u in (y i.castSucc)..(y i.succ), g ((a : ℂ) + (u : ℂ) * Complex.I)) +
        Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (y i.succ : ℂ) * Complex.I)) -
        Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (y i.castSucc : ℂ) * Complex.I)) =
        ((∫ u in (y i.castSucc)..(y i.succ), g ((b : ℂ) + (u : ℂ) * Complex.I)) -
         (∫ u in (y i.castSucc)..(y i.succ), g ((a : ℂ) + (u : ℂ) * Complex.I))) +
        (Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (y i.succ : ℂ) * Complex.I)) -
         Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (y i.castSucc : ℂ) * Complex.I))) := fun _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_sub_distrib, hsum_V b ⟨hab, le_rfl⟩, hsum_V a ⟨le_rfl, hab⟩, hsum_H]; ring
  have hRHS_sum : ∑ i : Fin N, ∫ σ in a..b, ∫ u in (y i.castSucc)..(y i.succ),
        ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) =
      ∫ σ in a..b, ∫ u in T₁..T₂,
        ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) := by
    have hsum_int : ∑ i : Fin N, ∫ σ in a..b, ∫ u in (y i.castSucc)..(y i.succ),
          ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) =
        ∫ σ in a..b, ∑ i : Fin N, ∫ u in (y i.castSucc)..(y i.succ),
          ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) :=
      intervalIntegral_fin_sum _ hRHS_outer
    rw [hsum_int]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le hab] at hσ
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => if hk : k ≤ N then y ⟨k, Nat.lt_succ_of_le hk⟩ else T₂)
      (f := fun u => ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I))
      (n := N) (fun k hk => by
        simp only [hk.le, Nat.le_of_lt_succ (Nat.succ_lt_succ hk), ↓reduceDIte]
        exact hRHS_int ⟨k, hk⟩ σ hσ)
    simp only [Nat.zero_le, le_rfl, ↓reduceDIte, hyN] at h
    rw [show y ⟨0, Nat.zero_lt_succ N⟩ = T₁ from hy0] at h
    rw [← h, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.2.le, Nat.succ_le_of_lt i.2, ↓reduceDIte]; rfl
  rw [← hLHS_sum, hsum_eq, hRHS_sum]

/-- For any `PhaseInterpolantOn T₁ T₂ M_sl θ`, `deriv θ` is a.e. strongly measurable and
a.e. bounded by `M_sl` on `Set.Icc T₁ T₂` (since the breakpoints form a finite null set). -/
theorem phaseInterpolant_deriv_ae {T₁ T₂ M_sl : ℝ} (hT : T₁ ≤ T₂) {θ : ℝ → ℝ}
    (hP : PhaseInterpolantOn T₁ T₂ M_sl θ) :
    AEStronglyMeasurable (deriv θ) (volume.restrict (Set.Icc T₁ T₂)) ∧
    ∀ᵐ u ∂(volume.restrict (Set.Icc T₁ T₂)), |deriv θ u| ≤ M_sl := by
  obtain ⟨N, y, hy0, hyN, hymono, hyfree⟩ := exists_zero_partition hT
  have hy_in : ∀ i : Fin (N + 1), y i ∈ Set.Icc T₁ T₂ := fun i => by
    have hmon : Monotone y := Fin.monotone_iff_le_succ.mpr hymono
    exact ⟨hy0 ▸ hmon (Fin.zero_le i), hyN ▸ hmon (Fin.le_last i)⟩
  let pts : Set ℝ := Set.range y
  have hpts_null : volume pts = 0 := (Set.finite_range y).measure_zero volume
  have hae_not_pts : ∀ᵐ u ∂(volume.restrict (Set.Icc T₁ T₂)), u ∈ Set.Icc T₁ T₂ ∧ u ∉ pts := by
    have h1 : ∀ᵐ u ∂(volume.restrict (Set.Icc T₁ T₂)), u ∈ Set.Icc T₁ T₂ := ae_restrict_mem measurableSet_Icc
    have h2 : ∀ᵐ u ∂(volume.restrict (Set.Icc T₁ T₂)), u ∉ pts :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hpts_null)
    exact h1.and h2
  have hcover : ∀ u ∈ Set.Icc T₁ T₂, u ∉ pts → ∃ i : Fin N, u ∈ Set.Ioo (y i.castSucc) (y i.succ) := by
    intro u hu hnot
    have hex : ∃ k : Fin (N + 1), u < y k := ⟨⟨N, Nat.lt_succ_self N⟩,
      lt_of_le_of_ne (hyN ▸ hu.2) (fun h => hnot ⟨⟨N, Nat.lt_succ_self N⟩, (hyN ▸ h.symm)⟩)⟩
    let k0 := Nat.find (show ∃ m : ℕ, ∃ hm : m < N + 1, u < y ⟨m, hm⟩ from by
      obtain ⟨k, hk⟩ := hex; exact ⟨k.1, k.2, hk⟩)
    obtain ⟨hk0_lt, hk0_gt⟩ := Nat.find_spec (show ∃ m : ℕ, ∃ hm : m < N + 1, u < y ⟨m, hm⟩ from by
      obtain ⟨k, hk⟩ := hex; exact ⟨k.1, k.2, hk⟩)
    have hk0_pos : 0 < k0 := by
      by_contra h0; push Not at h0
      have h0eq : k0 = 0 := by omega
      have : y ⟨k0, hk0_lt⟩ = T₁ := by convert hy0 using 2; exact Fin.ext h0eq
      linarith [hu.1]
    have hprev_le : y ⟨k0 - 1, by omega⟩ ≤ u := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min _ (show k0 - 1 < k0 by omega) ⟨by omega, hlt⟩
    have hprev_lt : y ⟨k0 - 1, by omega⟩ < u :=
      lt_of_le_of_ne hprev_le fun h => hnot ⟨⟨k0 - 1, by omega⟩, h⟩
    refine ⟨⟨k0 - 1, by omega⟩, hprev_lt, ?_⟩
    have hsucc_eq : (⟨k0 - 1, by omega⟩ : Fin N).succ = ⟨k0, hk0_lt⟩ := by
      apply Fin.ext; dsimp [Fin.succ]; omega
    rw [hsucc_eq]; exact hk0_gt
  have hmeas_piece : ∀ i : Fin N,
      AEStronglyMeasurable ((Set.Ioo (y i.castSucc) (y i.succ)).indicator (deriv θ))
        (volume.restrict (Set.Icc T₁ T₂)) := fun i => by
    rcases eq_or_lt_of_le (hymono i) with heq | hlt
    · rw [heq, Set.Ioo_self, Set.indicator_empty]; exact aestronglyMeasurable_const
    · have hopen := hP.2.2.2 (y i.castSucc) (y i.succ) (hy_in i.castSucc).1 hlt (hy_in i.succ).2 (hyfree i)
      have h1 : AEStronglyMeasurable (deriv θ) (volume.restrict (Set.Ioo (y i.castSucc) (y i.succ))) :=
        hopen.2.aestronglyMeasurable measurableSet_Ioo
      have h2 := (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr h1
      exact h2.mono_measure Measure.restrict_le_self
  have hsum_meas : AEStronglyMeasurable (fun u => ∑ i : Fin N, (Set.Ioo (y i.castSucc) (y i.succ)).indicator (deriv θ) u)
      (volume.restrict (Set.Icc T₁ T₂)) := by
    have h := Finset.aestronglyMeasurable_sum Finset.univ fun i (_ : i ∈ Finset.univ) => hmeas_piece i
    convert h using 1; ext u; simp
  have hdisj : ∀ i j : Fin N, i ≠ j → Disjoint (Set.Ioo (y i.castSucc) (y i.succ)) (Set.Ioo (y j.castSucc) (y j.succ)) := by
    intro i j hij
    have hmon : Monotone y := Fin.monotone_iff_le_succ.mpr hymono
    rw [Set.disjoint_left]
    intro u hui huj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : y i.succ ≤ y j.castSucc := hmon (Fin.mk_le_mk.mpr (by omega))
      linarith [hui.2, huj.1]
    · have : y j.succ ≤ y i.castSucc := hmon (Fin.mk_le_mk.mpr (by omega))
      linarith [huj.2, hui.1]
  have hae_eq : (fun u => ∑ i : Fin N, (Set.Ioo (y i.castSucc) (y i.succ)).indicator (deriv θ) u)
      =ᵐ[volume.restrict (Set.Icc T₁ T₂)] deriv θ := by
    filter_upwards [hae_not_pts] with u ⟨hu, hnot⟩
    obtain ⟨i0, hi0⟩ := hcover u hu hnot
    rw [Finset.sum_eq_single i0]
    · exact Set.indicator_of_mem hi0 _
    · intro j _ hji
      exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.mp (hdisj j i0 hji) hj hi0) _
    · intro h; exact absurd (Finset.mem_univ i0) h
  refine ⟨hsum_meas.congr hae_eq, ?_⟩
  filter_upwards [hae_not_pts] with u ⟨hu, hnot⟩
  obtain ⟨i0, hi0⟩ := hcover u hu hnot
  have hlt : y i0.castSucc < y i0.succ := hi0.1.trans hi0.2
  exact ((hP.2.2.2 (y i0.castSucc) (y i0.succ) (hy_in i0.castSucc).1 hlt (hy_in i0.succ).2 (hyfree i0)).1 u hi0).2

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `PhaseInterpolantOn` implies Lipschitz continuity. -/
example :
    ∀ {T₁ T₂ M_sl : ℝ} {θ : ℝ → ℝ}, PhaseInterpolantOn T₁ T₂ M_sl θ →
      ∀ u ∈ Set.Icc T₁ T₂, ∀ v ∈ Set.Icc T₁ T₂, |θ u - θ v| ≤ M_sl * |u - v| :=
  fun hP => phaseInterpolant_lipschitz hP

end BallotBessel.ShellBase
