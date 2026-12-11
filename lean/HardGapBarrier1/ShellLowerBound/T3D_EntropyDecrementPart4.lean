/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_EntropyDecrementPart4a

set_option autoImplicit false

/-!
# Track 3D — Entropy Decrement Part 4: Decoupling via Weak Uniformity (`T3D_EntropyDecrementPart4`)

Proves Tao15 Lemmas 3.3 & 3.5 (`tao15_decouple_mu`) by combining `primeBlock_det_bound`,
`logPMF_modProd_entropy_ge`, `primeBlock_hoeffding_tail`, Markov's inequality, and
`finEntropy_weak_uniform`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real ArithmeticFunction

/-- **Tao15 Lemmas 3.3 & 3.5 Decoupling (`tao15_decouple_mu`):**
Under small mutual information `I(X_H; Y_H) ≤ δ_I * H / log H` (with `22000 * δ_I ≤ η_g^2 * τ^2 * δ`),
the prime-divisibility correlation sum decouples to `decoupledCorrSum δ H r` up to
`(τ + 168 * η_g) * H / log H`. -/
theorem tao15_decouple_mu {X ω δ τ η_g δ_I : ℝ} {H r : ℕ}
    (hω : 4 ≤ ω) (hX : 16 * ω ≤ X)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (hηg_pos : 0 < η_g) (hδI_pos : 0 < δ_I)
    (hδH : 64 ≤ δ * (H : ℝ)) (hH_sq : 1 ≤ δ ^ 2 * (H : ℝ))
    (hPne : (primeDyadic δ H).Nonempty)
    (hΔ_ge : 15000 / (τ ^ 2 * δ) ≤ (H : ℝ) / Real.log (H : ℝ))
    (hδI_ge : 1 ≤ δ_I * (H : ℝ) / Real.log (H : ℝ))
    (hδI_small : 22000 * δ_I ≤ η_g ^ 2 * τ ^ 2 * δ)
    (hX_unif : 64 * ((primeProd δ H : ℝ) ^ 3) ≤ X / ω)
    (hMI : finMutualInfo (logRange X ω) (logPMF X ω) Finset.univ (Finset.range (primeProd δ H))
      (muBlock H) (modProd δ H) ≤ δ_I * (H : ℝ) / Real.log (H : ℝ)) :
    |(∑ n ∈ logRange X ω, logPMF X ω n * primeDivCorrSum δ H r n) -
      (∑ n ∈ logRange X ω, logPMF X ω n * decoupledCorrSum δ H r n)| ≤
      (τ + 168 * η_g) * (H : ℝ) / Real.log (H : ℝ) := by
  set S := logRange X ω
  set w := logPMF X ω
  set P := primeProd δ H
  have hpmf := logPMF_isFinPMF hω hX
  have hP_pos : 0 < P := primeProd_pos δ H
  have hH_ge64 : (64 : ℝ) ≤ (H : ℝ) := by nlinarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hHlog_pos : 0 < (H : ℝ) / Real.log (H : ℝ) := div_pos hH_pos hlogH_pos
  have hmod_mem : ∀ n : ℕ, modProd δ H n ∈ Finset.range P := fun n => Finset.mem_range.mpr (Nat.mod_lt n hP_pos)
  have hdet : ∀ (x : Fin H → Fin 3) (y : ℕ),
      |primeBlockSum δ H r x y - primeBlockMean δ H r x| ≤ 84 * (H : ℝ) / Real.log (H : ℝ) :=
    primeBlock_det_bound hδ_pos hδ_le hδH hH_sq
  have hHY_ge : Real.log (P : ℝ) - 1 ≤ finEntropy (Finset.range P) (pushPMF S w (modProd δ H)) :=
    logPMF_modProd_entropy_ge hω hX hX_unif
  set Δ : ℝ := (τ ^ 2 * δ / 7168) * ((H : ℝ) / Real.log (H : ℝ))
  have hΔ_ge2 : 2 ≤ Δ := by
    dsimp only [Δ]
    have hmul := mul_le_mul_of_nonneg_left hΔ_ge (show 0 ≤ τ ^ 2 * δ / 7168 by positivity)
    have h1 : (τ ^ 2 * δ / 7168) * (15000 / (τ ^ 2 * δ)) = 15000 / 7168 := by
      field_simp [(by positivity : τ ^ 2 * δ ≠ 0)]
    linarith
  have hE_card : ∀ x : Fin H → Fin 3,
      (((Finset.range P).filter (fun y => τ * (H : ℝ) / Real.log (H : ℝ) ≤
        |primeBlockSum δ H r x y - primeBlockMean δ H r x|)).card : ℝ) ≤ Real.exp (-Δ) * (P : ℝ) :=
    primeBlock_hoeffding_tail hδ_pos hδ_le hτ_pos hτ_le hδH hH_sq hPne hΔ_ge
  -- Disintegrate over `x : Fin H → Fin 3`
  have hrew_diff : (∑ n ∈ S, w n * primeDivCorrSum δ H r n) - (∑ n ∈ S, w n * decoupledCorrSum δ H r n) =
      ∑ x ∈ (Finset.univ : Finset (Fin H → Fin 3)), ∑ y ∈ Finset.range P,
        pushPMF S w (fun n => (muBlock H n, modProd δ H n)) (x, y) *
          (primeBlockSum δ H r x y - primeBlockMean δ H r x) := by
    rw [← Finset.sum_sub_distrib]
    have h1 : ∑ n ∈ S, (w n * primeDivCorrSum δ H r n - w n * decoupledCorrSum δ H r n) =
        ∑ n ∈ S, w n * (primeBlockSum δ H r (muBlock H n) (modProd δ H n) - primeBlockMean δ H r (muBlock H n)) :=
      Finset.sum_congr rfl fun n _ => by rw [← primeBlockSum_muBlock_modProd, ← primeBlockMean_muBlock]; ring
    rw [h1, ← Finset.sum_product']
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (Fin H → Fin 3)) ×ˢ Finset.range P)
      (g := fun n => (muBlock H n, modProd δ H n))
      (fun n _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, hmod_mem n⟩)
      (f := fun n => w n * (primeBlockSum δ H r (muBlock H n) (modProd δ H n) - primeBlockMean δ H r (muBlock H n)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun xy _ => ?_
    unfold pushPMF; rw [Finset.sum_mul]
    refine Finset.sum_congr (by ext n; simp [Prod.ext_iff]) fun n hn => ?_
    have heq : (muBlock H n, modProd δ H n) = (xy.1, xy.2) := by
      simp only [Finset.mem_filter] at hn; exact hn.2
    rw [← congrArg Prod.fst heq, ← congrArg Prod.snd heq]
  let pX : (Fin H → Fin 3) → ℝ := pushPMF S w (muBlock H)
  let qX : (Fin H → Fin 3) → ℕ → ℝ := fun x y =>
    pushPMF S w (fun n => (muBlock H n, modProd δ H n)) (x, y) / pX x
  let D : (Fin H → Fin 3) → ℝ := fun x =>
    if pX x = 0 then 0 else Real.log (P : ℝ) - finEntropy (Finset.range P) (qX x)
  have hpair := hpmf.push (f := fun n => (muBlock H n, modProd δ H n))
    (fun n _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, hmod_mem n⟩)
  have hpX_pmf := hpmf.push (f := muBlock H) (fun _ _ => Finset.mem_univ _)
  have hD_nn : ∀ x, 0 ≤ D x := fun x => by
    dsimp only [D]
    by_cases h0 : pX x = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hpx : 0 < pX x := lt_of_le_of_ne (hpX_pmf.1 x (Finset.mem_univ _)) (Ne.symm h0)
      have hq_pmf : IsFinPMF (Finset.range P) (qX x) := by
        refine ⟨fun y hy => div_nonneg (hpair.1 (x, y) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩)) hpx.le, ?_⟩
        dsimp only [qX]; rw [← Finset.sum_div, pushPMF_pair_sum_snd (fun n _ => hmod_mem n) x]; exact div_self h0
      have hle := finEntropy_le_log_card hq_pmf ⟨0, Finset.mem_range.mpr hP_pos⟩
      rw [Finset.card_range] at hle; linarith
  have hD_avg : ∑ x ∈ (Finset.univ : Finset (Fin H → Fin 3)), pX x * D x ≤
      2 * δ_I * (H : ℝ) / Real.log (H : ℝ) := by
    have hcond_eq : finCondEntropy S w (Finset.range P) Finset.univ (modProd δ H) (muBlock H) =
        ∑ x ∈ (Finset.univ : Finset (Fin H → Fin 3)),
          if pX x = 0 then 0 else pX x * finEntropy (Finset.range P) (qX x) := by
      unfold finCondEntropy
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : pX x = 0
      · simp [pX, h0]
      · simp only [pX, h0, ↓reduceIte]; congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        have hswap : pushPMF S w (fun n => (modProd δ H n, muBlock H n)) (y, x) =
            pushPMF S w (fun n => (muBlock H n, modProd δ H n)) (x, y) := by
          unfold pushPMF; congr 1; ext n; simp only [Finset.mem_filter, Prod.mk.injEq]; tauto
        dsimp only [qX, pX]; simp_rw [hswap]
    have hMI_sym : finMutualInfo S w Finset.univ (Finset.range P) (muBlock H) (modProd δ H) =
        finEntropy (Finset.range P) (pushPMF S w (modProd δ H)) -
          finCondEntropy S w (Finset.range P) Finset.univ (modProd δ H) (muBlock H) := by
      unfold finMutualInfo
      have hp1 := finEntropy_pair_eq hpmf (T := Finset.range P) (U := Finset.univ)
        (f := modProd δ H) (g := muBlock H) (fun n _ => hmod_mem n) (fun _ _ => Finset.mem_univ _)
      have hswap := finEntropy_push_comp_inj (S := S) (w := w)
        (T := Finset.univ ×ˢ Finset.range P) (U := Finset.range P ×ˢ Finset.univ)
        (f := fun n => (muBlock H n, modProd δ H n)) (φ := Prod.swap)
        (fun n _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, hmod_mem n⟩)
        (fun p hp => Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).2, (Finset.mem_product.mp hp).1⟩)
        (fun _ _ _ _ h => Prod.swap_injective h)
      dsimp only [Prod.swap] at hswap; dsimp only [S, w] at *; linarith
    have hsum_D : ∑ x ∈ (Finset.univ : Finset (Fin H → Fin 3)), pX x * D x =
        Real.log (P : ℝ) - finCondEntropy S w (Finset.range P) Finset.univ (modProd δ H) (muBlock H) := by
      have hlog_eq : Real.log (P : ℝ) = (∑ x ∈ Finset.univ, pX x) * Real.log (P : ℝ) := by
        dsimp only [pX]; rw [hpX_pmf.2, one_mul]
      rw [hcond_eq, hlog_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [D]; by_cases h0 : pX x = 0 <;> simp [h0]; ring
    have h2δ : 1 + δ_I * (H : ℝ) / Real.log (H : ℝ) ≤ 2 * δ_I * (H : ℝ) / Real.log (H : ℝ) := by
      have hadd : 2 * δ_I * (H : ℝ) / Real.log (H : ℝ) =
          δ_I * (H : ℝ) / Real.log (H : ℝ) + δ_I * (H : ℝ) / Real.log (H : ℝ) := by ring
      linarith only [hδI_ge, hadd]
    dsimp only [S, w] at *; linarith only [hMI, hMI_sym, hHY_ge, hsum_D, h2δ]
  set BadX : Finset (Fin H → Fin 3) :=
    Finset.univ.filter (fun x => (2 * δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ)) < D x)
  have hBad_prob : ∑ x ∈ BadX, pX x ≤ η_g := by
    have h1 : ((2 * δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ))) * ∑ x ∈ BadX, pX x ≤
        ∑ x ∈ Finset.univ, pX x * D x := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ x ∈ BadX, pX x * D x := Finset.sum_le_sum fun x hx => by
              have hpx_nn := hpX_pmf.1 x (Finset.mem_univ _)
              have hgt := (Finset.mem_filter.mp hx).2; nlinarith
        _ ≤ ∑ x ∈ Finset.univ, pX x * D x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun x _ _ => mul_nonneg (hpX_pmf.1 x (Finset.mem_univ _)) (hD_nn x)
    have hcoeff_pos : 0 < (2 * δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ)) := by positivity
    have h2 := h1.trans hD_avg
    have heq : ((2 * δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ))) * η_g = 2 * δ_I * (H : ℝ) / Real.log (H : ℝ) := by
      field_simp [hηg_pos.ne', hlogH_pos.ne']
    nlinarith only [h2, heq, hcoeff_pos]
  have hper_x : ∀ x : Fin H → Fin 3,
      |∑ y ∈ Finset.range P, pushPMF S w (fun n => (muBlock H n, modProd δ H n)) (x, y) *
          (primeBlockSum δ H r x y - primeBlockMean δ H r x)| ≤
        pX x * (if x ∈ BadX then 84 * (H : ℝ) / Real.log (H : ℝ) else (τ + 84 * η_g) * (H : ℝ) / Real.log (H : ℝ)) := fun x => by
    have hpx_nn := hpX_pmf.1 x (Finset.mem_univ _)
    by_cases hpx0 : pX x = 0
    · have hzero : ∀ y ∈ Finset.range P, pushPMF S w (fun n => (muBlock H n, modProd δ H n)) (x, y) = 0 := fun y hy => by
        have hle := Finset.single_le_sum (f := fun y' => pushPMF S w (fun n => (muBlock H n, modProd δ H n)) (x, y'))
          (fun y' hy' => hpair.1 (x, y') (Finset.mem_product.mpr ⟨Finset.mem_univ _, hy'⟩)) hy
        rw [pushPMF_pair_sum_snd (fun n _ => hmod_mem n) x] at hle
        linarith [hpair.1 (x, y) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩)]
      rw [Finset.sum_eq_zero fun y hy => by rw [hzero y hy, zero_mul], abs_zero, hpx0, zero_mul]
    have hpx_pos : 0 < pX x := lt_of_le_of_ne hpx_nn (Ne.symm hpx0)
    have hq_pmf : IsFinPMF (Finset.range P) (qX x) := by
      refine ⟨fun y hy => div_nonneg (hpair.1 (x, y) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩)) hpx_pos.le, ?_⟩
      dsimp only [qX]; rw [← Finset.sum_div, pushPMF_pair_sum_snd (fun n _ => hmod_mem n) x]; exact div_self hpx0
    have hpull : ∑ y ∈ Finset.range P, pushPMF S w (fun n => (muBlock H n, modProd δ H n)) (x, y) *
          (primeBlockSum δ H r x y - primeBlockMean δ H r x) =
        pX x * ∑ y ∈ Finset.range P, qX x y * (primeBlockSum δ H r x y - primeBlockMean δ H r x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by dsimp only [qX]; field_simp [hpx0]
    rw [hpull, abs_mul, abs_of_pos hpx_pos]
    refine mul_le_mul_of_nonneg_left ?_ hpx_pos.le
    by_cases hbad : x ∈ BadX
    · simp only [hbad, ↓reduceIte]
      calc _ ≤ ∑ y ∈ Finset.range P, |qX x y * (primeBlockSum δ H r x y - primeBlockMean δ H r x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ Finset.range P, qX x y * (84 * (H : ℝ) / Real.log (H : ℝ)) := Finset.sum_le_sum fun y hy => by
            rw [abs_mul, abs_of_nonneg (hq_pmf.1 y hy)]
            exact mul_le_mul_of_nonneg_left (hdet x y) (hq_pmf.1 y hy)
        _ = 84 * (H : ℝ) / Real.log (H : ℝ) := by rw [← Finset.sum_mul, hq_pmf.2, one_mul]
    · simp only [hbad, ↓reduceIte]
      have hD_le : D x ≤ (2 * δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ)) := by
        have := Finset.mem_filter.not.mp hbad; push Not at this; exact this (Finset.mem_univ x)
      have hH_ge : Real.log ((Finset.range P).card : ℝ) - (2 * δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ)) ≤
          finEntropy (Finset.range P) (qX x) := by
        rw [Finset.card_range]; dsimp only [D] at hD_le; simp only [hpx0, ↓reduceIte] at hD_le; linarith
      set Ex : Finset ℕ := (Finset.range P).filter (fun y => τ * (H : ℝ) / Real.log (H : ℝ) ≤
        |primeBlockSum δ H r x y - primeBlockMean δ H r x|)
      have hEx_mass : ∑ y ∈ Ex, qX x y ≤ η_g := by
        by_cases hη_le1 : η_g ≤ 1
        · have hwu := finEntropy_weak_uniform hq_pmf (Finset.filter_subset _ _)
            ⟨0, Finset.mem_range.mpr hP_pos⟩ (by linarith : 0 < Δ) hH_ge
            (by rw [Finset.card_range]; exact hE_card x)
          refine hwu.trans ?_
          have hlog2_le : Real.log 2 ≤ (δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ)) := by
            have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            have h2 : 1 ≤ 1 / η_g := (one_le_div hηg_pos).mpr hη_le1
            have h3 : (1 : ℝ) ≤ (1 / η_g) * (δ_I * (H : ℝ) / Real.log (H : ℝ)) := by nlinarith only [h2, hδI_ge]
            have h4 : (1 / η_g) * (δ_I * (H : ℝ) / Real.log (H : ℝ)) = (δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ)) := by ring
            linarith only [h1, h3, h4]
          have hnum : (2 * δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ)) + Real.log 2 ≤
              (3 * δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ)) := by
            have hadd : (2 * δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ)) + (δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ)) =
                (3 * δ_I / η_g) * ((H : ℝ) / Real.log (H : ℝ)) := by ring
            linarith only [hlog2_le, hadd]
          rw [div_le_iff₀ (by linarith)]
          have hΔ_eq : η_g * Δ = (η_g * τ ^ 2 * δ / 7168) * ((H : ℝ) / Real.log (H : ℝ)) := by dsimp only [Δ]; ring
          have hcmp : 3 * δ_I / η_g ≤ η_g * τ ^ 2 * δ / 7168 := by
            rw [div_le_div_iff₀ hηg_pos (by norm_num)]
            have hsq_eq : η_g * τ ^ 2 * δ * η_g = η_g ^ 2 * τ ^ 2 * δ := by ring
            linarith only [hδI_small, hsq_eq, hδI_pos]
          have hmul := mul_le_mul_of_nonneg_right hcmp hHlog_pos.le
          linarith only [hnum, hΔ_eq, hmul]
        · push Not at hη_le1
          calc ∑ y ∈ Ex, qX x y ≤ ∑ y ∈ Finset.range P, qX x y :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y hy _ => hq_pmf.1 y hy
            _ = 1 := hq_pmf.2
            _ ≤ η_g := hη_le1.le
      have hEx_sub : Ex ⊆ Finset.range P := Finset.filter_subset _ _
      calc _ ≤ ∑ y ∈ Finset.range P, qX x y * |primeBlockSum δ H r x y - primeBlockMean δ H r x| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => by rw [abs_mul, abs_of_nonneg (hq_pmf.1 y hy)])
        _ = (∑ y ∈ Ex, qX x y * |primeBlockSum δ H r x y - primeBlockMean δ H r x|) +
            (∑ y ∈ Finset.range P \ Ex, qX x y * |primeBlockSum δ H r x y - primeBlockMean δ H r x|) := by
            rw [← Finset.sum_sdiff hEx_sub, add_comm]
        _ ≤ (∑ y ∈ Ex, qX x y * (84 * (H : ℝ) / Real.log (H : ℝ))) +
            (∑ y ∈ Finset.range P \ Ex, qX x y * (τ * (H : ℝ) / Real.log (H : ℝ))) :=
            add_le_add (Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hdet x y) (hq_pmf.1 y (hEx_sub hy)))
              (Finset.sum_le_sum fun y hy => by
                have hmem := Finset.mem_sdiff.mp hy
                have hlt : |primeBlockSum δ H r x y - primeBlockMean δ H r x| < τ * (H : ℝ) / Real.log (H : ℝ) := by
                  have hnot := Finset.mem_filter.not.mp hmem.2; push Not at hnot; exact hnot hmem.1
                exact mul_le_mul_of_nonneg_left hlt.le (hq_pmf.1 y hmem.1))
        _ ≤ η_g * (84 * (H : ℝ) / Real.log (H : ℝ)) + 1 * (τ * (H : ℝ) / Real.log (H : ℝ)) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            have hcomp_le : ∑ y ∈ Finset.range P \ Ex, qX x y ≤ 1 :=
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun y hy _ => hq_pmf.1 y hy).trans_eq hq_pmf.2
            exact add_le_add (mul_le_mul_of_nonneg_right hEx_mass (by positivity))
              (mul_le_mul_of_nonneg_right hcomp_le (by positivity))
        _ = (τ + 84 * η_g) * (H : ℝ) / Real.log (H : ℝ) := by ring
  rw [hrew_diff]
  calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin H → Fin 3)),
          |∑ y ∈ Finset.range P, pushPMF S w (fun n => (muBlock H n, modProd δ H n)) (x, y) *
            (primeBlockSum δ H r x y - primeBlockMean δ H r x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.univ, pX x * (if x ∈ BadX then 84 * (H : ℝ) / Real.log (H : ℝ) else (τ + 84 * η_g) * (H : ℝ) / Real.log (H : ℝ)) :=
        Finset.sum_le_sum fun x _ => hper_x x
    _ ≤ ∑ x ∈ Finset.univ, (pX x * (if x ∈ BadX then 84 * (H : ℝ) / Real.log (H : ℝ) else 0) +
          pX x * ((τ + 84 * η_g) * (H : ℝ) / Real.log (H : ℝ))) := Finset.sum_le_sum fun x _ => by
        have hpx_nn := hpX_pmf.1 x (Finset.mem_univ _)
        by_cases hb : x ∈ BadX
        · simp only [hb, ↓reduceIte]
          have hmul_nn : 0 ≤ pX x * ((τ + 84 * η_g) * (H : ℝ) / Real.log (H : ℝ)) :=
            mul_nonneg hpx_nn (by positivity)
          linarith only [hmul_nn]
        · simp [hb]
    _ = (∑ x ∈ BadX, pX x) * (84 * (H : ℝ) / Real.log (H : ℝ)) +
        (∑ x ∈ Finset.univ, pX x) * ((τ + 84 * η_g) * (H : ℝ) / Real.log (H : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
        rw [Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ BadX) (fun x _ hx => by simp [hx])]
        exact Finset.sum_congr rfl fun x hx => by simp [hx]
    _ ≤ η_g * (84 * (H : ℝ) / Real.log (H : ℝ)) + 1 * ((τ + 84 * η_g) * (H : ℝ) / Real.log (H : ℝ)) := by
        have hp1 : ∑ x ∈ Finset.univ, pX x = 1 := hpX_pmf.2
        rw [hp1]
        exact add_le_add (mul_le_mul_of_nonneg_right hBad_prob (by positivity)) le_rfl
    _ = (τ + 168 * η_g) * (H : ℝ) / Real.log (H : ℝ) := by ring

/-- Non-vacuity witness for `T3D_EntropyDecrementPart4`. -/
example : primeBlockMean (1 / 8) 64 1 (muBlock 64 10) = decoupledCorrSum (1 / 8) 64 1 10 :=
  primeBlockMean_muBlock (1 / 8) 64 1 10

end HardGapBarrier1.ShellLowerBound
