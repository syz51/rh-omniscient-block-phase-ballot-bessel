/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PeriodicCombPart1B

/-!
# Track 3B — Comb Mean-Value Theorem & Convolution Closure (`T3B_PeriodicCombPart1C`)

1. `comb_weighted_dirichlet_moment`: sums `gaussWin_comb_moment_le` over the dyadic Gaussian
   covering of `[T₀, 2 T₀]` to prove
   `∫_{T₀}^{2 T₀} (L_{T₀} / M) Φ_K(ξ, t) ‖D_X(1/2 + i t)‖² dt ≤ 2880 * T₀ * (1 + log T₀ / M) * D`
   uniformly for all `1 ≤ M ≤ T₀^{3/20}` and `X ≤ T₀^{3/20}`.
2. Multiplicative helpers (`multNu_mul_le`, `multPow_mul_eq`, `norm_multPow_le_one`,
   `smooth_pow_le_cast`, `isSmoothOn_dvd`, `isSmoothOn_union_split`, `inv_sqrt_mul_le_rpow_quarter`).
3. Algebraic closure `HasCombResonantBound.dirichletConv` and verification for `unitCoeff`,
   `blockExpCoeff` (`k = 1`), and `multiExpCoeff` (`k = 1`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1 HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Main Comb-Weighted Dirichlet Polynomial Mean Value on `[T₀, 2 T₀]` -/

private lemma continuous_dirichletPolyAt_half (X : ℕ) (a : ℕ → ℂ) :
    Continuous (fun t : ℝ => dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold dirichletPolyAt
  suffices ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
      Continuous (fun t : ℝ => ∑ n ∈ s, a n * (n : ℂ) ^ (-((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) by
    exact this (Finset.Icc 1 X) fun n hn => (Finset.mem_Icc.mp hn).1
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp only [Finset.sum_empty]; exact continuous_const
  | @insert n s hn ih =>
    intro hpos
    simp_rw [Finset.sum_insert hn]
    have hn0 : (n : ℂ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by have := hpos n (Finset.mem_insert_self n s); omega)
    have hterm : Continuous (fun t : ℝ => a n * (n : ℂ) ^ (-((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) := by
      simp_rw [Complex.cpow_def_of_ne_zero hn0]; fun_prop
    exact hterm.add (ih fun m hm => hpos m (Finset.mem_insert_of_mem hm))

/-- **No-Cap Periodic-Comb Weighted Dirichlet Polynomial Mean Value:**
for `T₀ ≥ combMinT0`, `1 ≤ M ≤ T₀^{3/20}`, `X ≤ T₀^{3/20}`, and `HasCombResonantBound X a D`:
`∫_{T₀}^{2 T₀} (L_{T₀} / M) Φ_K(ξ, t) ‖D_X(1/2 + i t)‖² dt ≤ 2880 * T₀ * (1 + log T₀ / M) * D`. -/
theorem comb_weighted_dirichlet_moment {T₀ M D : ℝ} {X : ℕ} {a : ℕ → ℂ}
    (hT : combMinT0 ≤ T₀) (hM1 : 1 ≤ M) (hM_le : M ≤ T₀ ^ (3 / 20 : ℝ))
    (hX_le : (X : ℝ) ≤ T₀ ^ (3 / 20 : ℝ)) (hres : HasCombResonantBound X a D) :
    ∫ t in Set.Icc T₀ (2 * T₀),
        (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t *
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      2880 * T₀ * (1 + Real.log T₀ / M) * D := by
  have hT_ee2 : Real.exp (Real.exp 2) + 1 < T₀ := lt_of_lt_of_le combMinT0_gt_ee2 hT
  have hT_ee1 : Real.exp (Real.exp 1) < T₀ := by
    have h1 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    linarith [Real.exp_lt_exp.mpr h1]
  have hT1 : 1 ≤ T₀ := by
    have : (1 : ℝ) < Real.exp (Real.exp 1) := Real.one_lt_exp_iff.mpr (Real.exp_pos 1)
    linarith
  have hTpos : 0 < T₀ := by linarith
  set K := combOrder M
  set ξ := combFreq M T₀
  have hK1 : 1 ≤ K := combOrder_pos M
  have hK_le : (K : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) := (combOrder_le hM1).trans hM_le
  have hLpos : 0 < cutLogT T₀ := cutLogT_pos hT_ee1
  have hL_le : cutLogT T₀ ≤ Real.log T₀ := cutLogT_le_log hT_ee1
  have hξ_pos : 0 < ξ := div_pos hLpos (by linarith)
  set H := Real.sqrt T₀
  set Nw := Nat.ceil H + 1
  have hH1 : 1 ≤ H := by rw [Real.le_sqrt (by norm_num) hTpos.le]; norm_num; exact hT1
  have hHsq : H ^ 2 = T₀ := Real.sq_sqrt hTpos.le
  have hNw_le : (Nw : ℝ) ≤ 3 * H := by
    have hceil : (Nat.ceil H : ℝ) < H + 1 := Nat.ceil_lt_add_one (by linarith)
    simp only [Nw, Nat.cast_add, Nat.cast_one]; linarith
  let f : ℝ → ℝ := fun t =>
    fejerComb K ξ t * ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
  have hf_nn : ∀ t, 0 ≤ f t := fun t => mul_nonneg (fejerComb_nonneg K ξ t) (sq_nonneg _)
  have hf_cont : Continuous f :=
    (continuous_fejerComb K ξ).mul ((continuous_dirichletPolyAt_half X a).norm.pow 2)
  have hwin_int : ∀ ℓ : ℕ,
      Integrable (fun t : ℝ => gaussWin H (T₀ + (ℓ : ℝ) * H) t * f t) := by
    intro ℓ
    have hbd : ∀ t : ℝ, ‖gaussWin H (T₀ + (ℓ : ℝ) * H) t * f t‖ ≤
        (K : ℝ) * (∑ n ∈ Finset.Icc 1 X, ‖a n‖ / Real.sqrt (n : ℝ)) ^ 2 *
          gaussWin H (T₀ + (ℓ : ℝ) * H) t := by
      intro t
      rw [Real.norm_of_nonneg (mul_nonneg (gaussWin_nonneg _ _ _) (hf_nn t))]
      have hD_le : ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ∑ n ∈ Finset.Icc 1 X, ‖a n‖ / Real.sqrt (n : ℝ) := by
        unfold dirichletPolyAt
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        have hnp : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 0 < n)
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
        have hre : (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
        rw [hre, Real.rpow_neg hnp.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      have hfk : f t ≤ (K : ℝ) * (∑ n ∈ Finset.Icc 1 X, ‖a n‖ / Real.sqrt (n : ℝ)) ^ 2 :=
        mul_le_mul (fejerComb_le hK1 ξ t) (pow_le_pow_left₀ (norm_nonneg _) hD_le 2)
          (sq_nonneg _) (Nat.cast_nonneg K)
      calc gaussWin H (T₀ + (ℓ : ℝ) * H) t * f t
          ≤ gaussWin H (T₀ + (ℓ : ℝ) * H) t *
              ((K : ℝ) * (∑ n ∈ Finset.Icc 1 X, ‖a n‖ / Real.sqrt (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hfk (gaussWin_nonneg _ _ _)
        _ = _ := by ring
    have hg_int : Integrable (fun t : ℝ => gaussWin H (T₀ + (ℓ : ℝ) * H) t) := by
      have h0 := (integrable_gaussWin_mul_cexp (Real.sqrt_pos.mpr hTpos) (T₀ + (ℓ : ℝ) * H) 0).norm
      refine h0.congr (Filter.Eventually.of_forall fun t => ?_)
      simp [H, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (gaussWin_nonneg _ _ _)]
    exact (hg_int.const_mul _).mono'
      ((continuous_gaussWin H _).mul hf_cont).aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  have hbase : ∫ t in Set.Icc T₀ (2 * T₀), f t ≤ 180 * T₀ * (3 + 16 / ξ) * D := by
    have hpt_cov : ∀ t ∈ Set.Icc T₀ (2 * T₀),
        f t ≤ 60 * ∑ ℓ ∈ Finset.range Nw, gaussWin H (T₀ + (ℓ : ℝ) * H) t * f t := by
      intro t ht
      calc f t = 1 * f t := (one_mul _).symm
        _ ≤ (60 * ∑ ℓ ∈ Finset.range Nw, gaussWin H (T₀ + (ℓ : ℝ) * H) t) * f t :=
            mul_le_mul_of_nonneg_right (gaussWin_cover_Icc hT1 ht) (hf_nn t)
        _ = 60 * ∑ ℓ ∈ Finset.range Nw, gaussWin H (T₀ + (ℓ : ℝ) * H) t * f t := by
            rw [mul_assoc, Finset.sum_mul]
    have hsum_int : Integrable (fun t : ℝ =>
        60 * ∑ ℓ ∈ Finset.range Nw, gaussWin H (T₀ + (ℓ : ℝ) * H) t * f t) :=
      (integrable_finsetSum _ fun ℓ _ => hwin_int ℓ).const_mul 60
    calc ∫ t in Set.Icc T₀ (2 * T₀), f t
        ≤ ∫ t in Set.Icc T₀ (2 * T₀),
            60 * ∑ ℓ ∈ Finset.range Nw, gaussWin H (T₀ + (ℓ : ℝ) * H) t * f t :=
          MeasureTheory.setIntegral_mono_on hf_cont.continuousOn.integrableOn_Icc
            hsum_int.integrableOn measurableSet_Icc hpt_cov
      _ ≤ ∫ t : ℝ, 60 * ∑ ℓ ∈ Finset.range Nw, gaussWin H (T₀ + (ℓ : ℝ) * H) t * f t :=
          MeasureTheory.setIntegral_le_integral hsum_int
            (Filter.Eventually.of_forall fun t => mul_nonneg (by norm_num)
              (Finset.sum_nonneg fun ℓ _ => mul_nonneg (gaussWin_nonneg _ _ _) (hf_nn t)))
      _ = 60 * ∑ ℓ ∈ Finset.range Nw, ∫ t : ℝ, gaussWin H (T₀ + (ℓ : ℝ) * H) t * f t := by
          rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun ℓ _ => hwin_int ℓ]
      _ ≤ 60 * ∑ _ℓ ∈ Finset.range Nw, (H * (3 + 16 / ξ) * D) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => by
            simpa [f, mul_assoc] using gaussWin_comb_moment_le (T₀ + (ℓ : ℝ) * H)
              hT hξ_pos hK1 hK_le hX_le hres) (by norm_num)
      _ = 60 * ((Nw : ℝ) * H) * (3 + 16 / ξ) * D := by simp [Finset.sum_const]; ring
      _ ≤ 60 * (3 * H * H) * (3 + 16 / ξ) * D := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNw_le (by linarith)) (by norm_num))
            (by positivity)) hres.1
      _ = 180 * H ^ 2 * (3 + 16 / ξ) * D := by ring
      _ = 180 * T₀ * (3 + 16 / ξ) * D := by rw [hHsq]
  have hmul_eq :
      ∫ t in Set.Icc T₀ (2 * T₀),
          (cutLogT T₀ / M) * fejerComb K ξ t *
            ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
        ξ * ∫ t in Set.Icc T₀ (2 * T₀), f t := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext t; simp only [f, ξ, combFreq]; ring
  rw [hmul_eq]
  have hξ_comb : ξ * (3 + 16 / ξ) ≤ 16 * (1 + Real.log T₀ / M) := by
    have h1 : ξ * (3 + 16 / ξ) = 3 * ξ + 16 := by field_simp [hξ_pos.ne']
    rw [h1]
    have hdiv : ξ ≤ Real.log T₀ / M :=
      div_le_div_of_nonneg_right hL_le (by linarith : (0 : ℝ) ≤ M)
    have hξ0 : 0 ≤ ξ := hξ_pos.le
    linarith
  calc ξ * ∫ t in Set.Icc T₀ (2 * T₀), f t
      ≤ ξ * (180 * T₀ * (3 + 16 / ξ) * D) := mul_le_mul_of_nonneg_left hbase hξ_pos.le
    _ = 180 * T₀ * (ξ * (3 + 16 / ξ)) * D := by ring
    _ ≤ 180 * T₀ * (16 * (1 + Real.log T₀ / M)) * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_comb (by positivity)) hres.1
    _ = 2880 * T₀ * (1 + Real.log T₀ / M) * D := by ring

/-! ## 2. Multiplicative Helpers & `dirichletConv` Closure -/

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

lemma multNu_mul_le {d u : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u) :
    multNu (d * u) ≤ multNu d := by
  have hd0 : d ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  have hsub : d.primeFactors ⊆ (d * u).primeFactors := by
    rw [Nat.primeFactors_mul hd0 hu0]; exact Finset.subset_union_left
  have hrew : multNu d = ∏ p ∈ (d * u).primeFactors, (1 : ℝ) / (Nat.factorial (d.factorization p) : ℝ) := by
    unfold multNu
    exact Finset.prod_subset (f := fun p => (1 : ℝ) / (Nat.factorial (d.factorization p) : ℝ))
      hsub fun p hp hpnot => by
        have h0 : d.factorization p = 0 := by
          by_contra hne
          exact hpnot (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_factorization_pos hne, hd0⟩)
        simp [h0]
  rw [hrew]; unfold multNu
  refine prod_le_prod_nn _ (fun _ _ => by positivity) fun p _ => ?_
  refine one_div_le_one_div_of_le (by exact_mod_cast Nat.factorial_pos _) ?_
  have hle : d.factorization p ≤ (d * u).factorization p := by
    rw [Nat.factorization_mul hd0 hu0, Finsupp.coe_add, Pi.add_apply]; omega
  exact_mod_cast Nat.factorial_le hle

lemma multPow_mul_eq (c : ℕ → ℂ) {d u : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u) :
    multPow c (d * u) = multPow c d * multPow c u := by
  have hd0 : d ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  have hsub_d : d.primeFactors ⊆ (d * u).primeFactors := by
    rw [Nat.primeFactors_mul hd0 hu0]; exact Finset.subset_union_left
  have hsub_u : u.primeFactors ⊆ (d * u).primeFactors := by
    rw [Nat.primeFactors_mul hd0 hu0]; exact Finset.subset_union_right
  have hd_eq : multPow c d = ∏ p ∈ (d * u).primeFactors, c p ^ (d.factorization p) := by
    unfold multPow
    exact Finset.prod_subset (f := fun p => c p ^ (d.factorization p))
      hsub_d fun p hp hpnot => by
        have h0 : d.factorization p = 0 := by
          by_contra hne
          exact hpnot (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_factorization_pos hne, hd0⟩)
        rw [h0, pow_zero]
  have hu_eq : multPow c u = ∏ p ∈ (d * u).primeFactors, c p ^ (u.factorization p) := by
    unfold multPow
    exact Finset.prod_subset (f := fun p => c p ^ (u.factorization p))
      hsub_u fun p hp hpnot => by
        have h0 : u.factorization p = 0 := by
          by_contra hne
          exact hpnot (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_factorization_pos hne, hu0⟩)
        rw [h0, pow_zero]
  rw [hd_eq, hu_eq, ← Finset.prod_mul_distrib]; unfold multPow
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_mul hd0 hu0, Finsupp.coe_add, Pi.add_apply, pow_add]

lemma norm_multPow_le_one {P : Finset ℕ} {c : ℕ → ℂ} (hc : ∀ p ∈ P, ‖c p‖ ≤ 1)
    {u : ℕ} (hu : isSmoothOn P u) : ‖multPow c u‖ ≤ 1 := by
  unfold multPow
  rw [norm_prod]
  have h1 : ∏ p ∈ u.primeFactors, ‖c p ^ u.factorization p‖ ≤ ∏ _p ∈ u.primeFactors, (1 : ℝ) :=
    prod_le_prod_nn _ (fun _ _ => norm_nonneg _) fun p hp => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc p (hu.2 p hp))
  simpa using h1

lemma smooth_pow_le_cast {P : Finset ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ p ∈ P, M ≤ (p : ℝ)) {u : ℕ} (hu : isSmoothOn P u) :
    M ^ u.primeFactorsList.length ≤ (u : ℝ) := by
  have hu0 : u ≠ 0 := by have := hu.1; omega
  have hfac : u = ∏ p ∈ u.primeFactors, p ^ u.factorization p := by
    have h := (Nat.prod_factorization_pow_eq_self hu0).symm
    simpa only [Finsupp.prod, Nat.support_factorization] using h
  rw [primeFactorsList_length_eq_sum_factorization]
  have hcast : (u : ℝ) = ∏ p ∈ u.primeFactors, (p : ℝ) ^ u.factorization p := by
    conv_lhs => rw [hfac]
    push_cast; rfl
  rw [hcast, ← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod_nn _ (fun _ _ => pow_nonneg hM _) fun p hp =>
    pow_le_pow_left₀ hM (hP p (hu.2 p hp)) _

lemma isSmoothOn_dvd {P : Finset ℕ} {d n : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ n)
    (hn : isSmoothOn P n) : isSmoothOn P d :=
  ⟨hd, fun p hp => hn.2 p (Nat.mem_primeFactors.mpr
    ⟨(Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1.trans hdvd,
      by have := hn.1; omega⟩)⟩

lemma isSmoothOn_union_split {P₁ P₂ : Finset ℕ} {n : ℕ}
    (hn : isSmoothOn (P₁ ∪ P₂) n) :
    ∃ n₁ n₂ : ℕ, isSmoothOn P₁ n₁ ∧ isSmoothOn P₂ n₂ ∧ n = n₁ * n₂ := by
  have hn0 : n ≠ 0 := by have := hn.1; omega
  set S₁ := n.primeFactors.filter (· ∈ P₁)
  set S₂ := n.primeFactors.filter (· ∉ P₁)
  set n₁ := ∏ p ∈ S₁, p ^ n.factorization p
  set n₂ := ∏ p ∈ S₂, p ^ n.factorization p
  have hS₂_sub : ∀ p ∈ S₂, p ∈ P₂ := fun p hp => by
    have h1 := Finset.mem_filter.mp hp
    rcases Finset.mem_union.mp (hn.2 p h1.1) with hP₁ | hP₂
    · exact absurd hP₁ h1.2
    · exact hP₂
  have hprod : n = n₁ * n₂ := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      have h := (Nat.prod_factorization_pow_eq_self hn0).symm
      simpa only [Finsupp.prod, Nat.support_factorization] using h
    rw [hfac, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (· ∈ P₁)]
  have hn₁_pos : 1 ≤ n₁ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)
  have hn₂_pos : 1 ≤ n₂ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)
  have hsm₁ : isSmoothOn P₁ n₁ := ⟨hn₁_pos, fun q hq => by
    have hq_pr := (Nat.mem_primeFactors.mp hq).1
    have hq_dvd := (Nat.mem_primeFactors.mp hq).2.1
    obtain ⟨p, hp, hqp⟩ := hq_pr.prime.exists_mem_finset_dvd hq_dvd
    have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hqp' : q = p := (hq_pr.dvd_of_dvd_pow hqp) |> (hp_pr.eq_one_or_self_of_dvd q · |>.resolve_left hq_pr.ne_one)
    rw [hqp']; exact (Finset.mem_filter.mp hp).2⟩
  have hsm₂ : isSmoothOn P₂ n₂ := ⟨hn₂_pos, fun q hq => by
    have hq_pr := (Nat.mem_primeFactors.mp hq).1
    have hq_dvd := (Nat.mem_primeFactors.mp hq).2.1
    obtain ⟨p, hp, hqp⟩ := hq_pr.prime.exists_mem_finset_dvd hq_dvd
    have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hqp' : q = p := (hq_pr.dvd_of_dvd_pow hqp) |> (hp_pr.eq_one_or_self_of_dvd q · |>.resolve_left hq_pr.ne_one)
    rw [hqp']; exact hS₂_sub p hp⟩
  exact ⟨n₁, n₂, hsm₁, hsm₂, hprod⟩

/-- Closure of `HasCombResonantBound` under `dirichletConv` on disjoint prime sets `P₁, P₂`. -/
theorem hasCombResonantBound_dirichletConv {P₁ P₂ : Finset ℕ} (hdj : Disjoint P₁ P₂)
    {X₁ X₂ : ℕ} {a₁ a₂ : ℕ → ℂ} {D₁ D₂ : ℝ}
    (hsm₁ : ∀ n, ¬isSmoothOn P₁ n → a₁ n = 0) (hsm₂ : ∀ n, ¬isSmoothOn P₂ n → a₂ n = 0)
    (htr₁ : ∀ n, X₁ < n → a₁ n = 0) (htr₂ : ∀ n, X₂ < n → a₂ n = 0)
    (h₁ : HasCombResonantBound X₁ a₁ D₁) (h₂ : HasCombResonantBound X₂ a₂ D₂) :
    HasCombResonantBound (X₁ * X₂) (dirichletConv a₁ a₂) (D₁ * D₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, ?_, ?_⟩
  · rw [dirichletPolyDiag_dirichletConv hdj le_rfl hsm₁ hsm₂ htr₁ htr₂]
    exact mul_le_mul h₁.2.1 h₂.2.1 (dirichletPolyDiag_nonneg _ _) h₁.1
  · intro u v hu1 hv1 hcop
    by_cases huv_sm : isSmoothOn (P₁ ∪ P₂) u ∧ isSmoothOn (P₁ ∪ P₂) v
    · obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ := isSmoothOn_union_split huv_sm.1
      obtain ⟨v₁, v₂, hv₁, hv₂, rfl⟩ := isSmoothOn_union_split huv_sm.2
      have hcop₁ : Nat.Coprime u₁ v₁ := (hcop.coprime_dvd_left (dvd_mul_right u₁ u₂)).coprime_dvd_right (dvd_mul_right v₁ v₂)
      have hcop₂ : Nat.Coprime u₂ v₂ := (hcop.coprime_dvd_left (dvd_mul_left u₂ u₁)).coprime_dvd_right (dvd_mul_left v₂ v₁)
      set S := (Finset.Icc 1 (X₁ * X₂)).filter (fun d => isSmoothOn (P₁ ∪ P₂) d ∧
        dirichletConv a₁ a₂ (d * (u₁ * u₂)) ≠ 0 ∧ dirichletConv a₁ a₂ (d * (v₁ * v₂)) ≠ 0)
      have hdrop :
          ∑ d ∈ Finset.Icc 1 (X₁ * X₂),
              ‖dirichletConv a₁ a₂ (d * (u₁ * u₂))‖ * ‖dirichletConv a₁ a₂ (d * (v₁ * v₂))‖ /
                ((d : ℝ) * Real.sqrt (((u₁ * u₂) * (v₁ * v₂) : ℕ) : ℝ)) =
            ∑ d ∈ S,
              ‖dirichletConv a₁ a₂ (d * (u₁ * u₂))‖ * ‖dirichletConv a₁ a₂ (d * (v₁ * v₂))‖ /
                ((d : ℝ) * Real.sqrt (((u₁ * u₂) * (v₁ * v₂) : ℕ) : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (X₁ * X₂))
          (fun d => isSmoothOn (P₁ ∪ P₂) d ∧ dirichletConv a₁ a₂ (d * (u₁ * u₂)) ≠ 0 ∧
            dirichletConv a₁ a₂ (d * (v₁ * v₂)) ≠ 0)]
        have h0 : ∑ d ∈ (Finset.Icc 1 (X₁ * X₂)).filter (fun d => ¬(isSmoothOn (P₁ ∪ P₂) d ∧
            dirichletConv a₁ a₂ (d * (u₁ * u₂)) ≠ 0 ∧ dirichletConv a₁ a₂ (d * (v₁ * v₂)) ≠ 0)),
            ‖dirichletConv a₁ a₂ (d * (u₁ * u₂))‖ * ‖dirichletConv a₁ a₂ (d * (v₁ * v₂))‖ /
              ((d : ℝ) * Real.sqrt (((u₁ * u₂) * (v₁ * v₂) : ℕ) : ℝ)) = 0 :=
          Finset.sum_eq_zero fun d hd => by
            have hmem := Finset.mem_filter.mp hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hmem.1).1
            by_cases h1 : dirichletConv a₁ a₂ (d * (u₁ * u₂)) = 0
            · simp [h1]
            · by_cases h2 : dirichletConv a₁ a₂ (d * (v₁ * v₂)) = 0
              · simp [h2]
              · exfalso; apply hmem.2
                have hdu_sm : isSmoothOn (P₁ ∪ P₂) (d * (u₁ * u₂)) := by
                  by_contra hns; exact h1 (dirichletConv_smooth hsm₁ hsm₂ _ hns)
                exact ⟨isSmoothOn_dvd hd1 (dvd_mul_right d _) hdu_sm, h1, h2⟩
        rw [h0, add_zero]
      rw [hdrop]
      have himg : S ⊆ ((Finset.Icc 1 X₁).filter (isSmoothOn P₁) ×ˢ
          (Finset.Icc 1 X₂).filter (isSmoothOn P₂)).image (fun p => p.1 * p.2) := by
        intro d hd
        obtain ⟨_, hdsm, hne1, _⟩ := Finset.mem_filter.mp hd
        obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := isSmoothOn_union_split hdsm
        have hval : dirichletConv a₁ a₂ ((d₁ * d₂) * (u₁ * u₂)) = a₁ (d₁ * u₁) * a₂ (d₂ * u₂) := by
          rw [show (d₁ * d₂) * (u₁ * u₂) = (d₁ * u₁) * (d₂ * u₂) by ring]
          exact dirichletConv_mul_of_disjoint hdj hsm₁ hsm₂
            (by simpa only [Finset.union_idempotent] using isSmoothOn_mul hd₁ hu₁)
            (by simpa only [Finset.union_idempotent] using isSmoothOn_mul hd₂ hu₂)
        rw [hval] at hne1
        have ha1 : a₁ (d₁ * u₁) ≠ 0 := left_ne_zero_of_mul hne1
        have ha2 : a₂ (d₂ * u₂) ≠ 0 := right_ne_zero_of_mul hne1
        have hd₁X : d₁ ≤ X₁ := by
          have hle : d₁ * u₁ ≤ X₁ := by by_contra h; exact ha1 (htr₁ _ (Nat.lt_of_not_ge h))
          exact (Nat.le_mul_of_pos_right d₁ hu₁.1).trans hle
        have hd₂X : d₂ ≤ X₂ := by
          have hle : d₂ * u₂ ≤ X₂ := by by_contra h; exact ha2 (htr₂ _ (Nat.lt_of_not_ge h))
          exact (Nat.le_mul_of_pos_right d₂ hu₂.1).trans hle
        exact Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₁.1, hd₁X⟩, hd₁⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₂.1, hd₂X⟩, hd₂⟩⟩, rfl⟩
      have hinj : ∀ p ∈ (Finset.Icc 1 X₁).filter (isSmoothOn P₁) ×ˢ (Finset.Icc 1 X₂).filter (isSmoothOn P₂),
          ∀ q ∈ (Finset.Icc 1 X₁).filter (isSmoothOn P₁) ×ˢ (Finset.Icc 1 X₂).filter (isSmoothOn P₂),
          p.1 * p.2 = q.1 * q.2 → p = q := by
        intro p hp q hq heq
        have hp' := Finset.mem_product.mp hp
        have hq' := Finset.mem_product.mp hq
        have hp1 := (Finset.mem_filter.mp hp'.1).2
        have hp2 := (Finset.mem_filter.mp hp'.2).2
        have hq1 := (Finset.mem_filter.mp hq'.1).2
        have hq2 := (Finset.mem_filter.mp hq'.2).2
        have hcop_pq : Nat.Coprime p.1 q.2 := by
          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
          obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
          exact Finset.disjoint_left.mp hdj
            (hp1.2 r (Nat.mem_primeFactors.mpr ⟨hr, hrd.trans (Nat.gcd_dvd_left _ _), by have := hp1.1; omega⟩))
            (hq2.2 r (Nat.mem_primeFactors.mpr ⟨hr, hrd.trans (Nat.gcd_dvd_right _ _), by have := hq2.1; omega⟩))
        have hcop_qp : Nat.Coprime q.1 p.2 := by
          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
          obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
          exact Finset.disjoint_left.mp hdj
            (hq1.2 r (Nat.mem_primeFactors.mpr ⟨hr, hrd.trans (Nat.gcd_dvd_left _ _), by have := hq1.1; omega⟩))
            (hp2.2 r (Nat.mem_primeFactors.mpr ⟨hr, hrd.trans (Nat.gcd_dvd_right _ _), by have := hp2.1; omega⟩))
        have hd1 : p.1 ∣ q.1 := hcop_pq.dvd_of_dvd_mul_right ⟨p.2, heq.symm⟩
        have hd2 : q.1 ∣ p.1 := hcop_qp.dvd_of_dvd_mul_right ⟨q.2, heq⟩
        have h1 : p.1 = q.1 := Nat.dvd_antisymm hd1 hd2
        exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left hq1.1 (by rwa [h1] at heq))
      calc ∑ d ∈ S,
            ‖dirichletConv a₁ a₂ (d * (u₁ * u₂))‖ * ‖dirichletConv a₁ a₂ (d * (v₁ * v₂))‖ /
              ((d : ℝ) * Real.sqrt (((u₁ * u₂) * (v₁ * v₂) : ℕ) : ℝ))
          ≤ ∑ d ∈ ((Finset.Icc 1 X₁).filter (isSmoothOn P₁) ×ˢ
              (Finset.Icc 1 X₂).filter (isSmoothOn P₂)).image (fun p => p.1 * p.2),
            ‖dirichletConv a₁ a₂ (d * (u₁ * u₂))‖ * ‖dirichletConv a₁ a₂ (d * (v₁ * v₂))‖ /
              ((d : ℝ) * Real.sqrt (((u₁ * u₂) * (v₁ * v₂) : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
        _ = ∑ p ∈ (Finset.Icc 1 X₁).filter (isSmoothOn P₁) ×ˢ (Finset.Icc 1 X₂).filter (isSmoothOn P₂),
              (‖a₁ (p.1 * u₁)‖ * ‖a₁ (p.1 * v₁)‖ / ((p.1 : ℝ) * Real.sqrt ((u₁ * v₁ : ℕ) : ℝ))) *
              (‖a₂ (p.2 * u₂)‖ * ‖a₂ (p.2 * v₂)‖ / ((p.2 : ℝ) * Real.sqrt ((u₂ * v₂ : ℕ) : ℝ))) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
            have hconv_u : dirichletConv a₁ a₂ ((p.1 * p.2) * (u₁ * u₂)) = a₁ (p.1 * u₁) * a₂ (p.2 * u₂) := by
              rw [show (p.1 * p.2) * (u₁ * u₂) = (p.1 * u₁) * (p.2 * u₂) by ring]
              exact dirichletConv_mul_of_disjoint hdj hsm₁ hsm₂
                (by simpa only [Finset.union_idempotent] using isSmoothOn_mul hp1 hu₁)
                (by simpa only [Finset.union_idempotent] using isSmoothOn_mul hp2 hu₂)
            have hconv_v : dirichletConv a₁ a₂ ((p.1 * p.2) * (v₁ * v₂)) = a₁ (p.1 * v₁) * a₂ (p.2 * v₂) := by
              rw [show (p.1 * p.2) * (v₁ * v₂) = (p.1 * v₁) * (p.2 * v₂) by ring]
              exact dirichletConv_mul_of_disjoint hdj hsm₁ hsm₂
                (by simpa only [Finset.union_idempotent] using isSmoothOn_mul hp1 hv₁)
                (by simpa only [Finset.union_idempotent] using isSmoothOn_mul hp2 hv₂)
            have hsq : Real.sqrt (((u₁ * u₂) * (v₁ * v₂) : ℕ) : ℝ) =
                Real.sqrt ((u₁ * v₁ : ℕ) : ℝ) * Real.sqrt ((u₂ * v₂ : ℕ) : ℝ) := by
              rw [← Real.sqrt_mul (Nat.cast_nonneg _)]; congr 1; push_cast; ring
            rw [hconv_u, hconv_v, norm_mul, norm_mul, Nat.cast_mul, hsq]; ring
        _ ≤ (∑ d₁ ∈ Finset.Icc 1 X₁,
              ‖a₁ (d₁ * u₁)‖ * ‖a₁ (d₁ * v₁)‖ / ((d₁ : ℝ) * Real.sqrt ((u₁ * v₁ : ℕ) : ℝ))) *
            (∑ d₂ ∈ Finset.Icc 1 X₂,
              ‖a₂ (d₂ * u₂)‖ * ‖a₂ (d₂ * v₂)‖ / ((d₂ : ℝ) * Real.sqrt ((u₂ * v₂ : ℕ) : ℝ))) := by
            rw [Finset.sum_product]
            dsimp only
            rw [← Finset.sum_mul_sum]
            exact mul_le_mul
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        _ ≤ (((u₁ : ℝ) / (v₁ : ℝ)) ^ (1 / 4 : ℝ) * D₁) * (((u₂ : ℝ) / (v₂ : ℝ)) ^ (1 / 4 : ℝ) * D₂) :=
            mul_le_mul (h₁.2.2 u₁ v₁ hu₁.1 hv₁.1 hcop₁) (h₂.2.2 u₂ v₂ hu₂.1 hv₂.1 hcop₂)
              (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg (Real.rpow_nonneg (by positivity) _) h₁.1)
        _ = ((((u₁ * u₂ : ℕ) : ℝ) / ((v₁ * v₂ : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) * (D₁ * D₂) := by
            have hrpow : ((u₁ : ℝ) / (v₁ : ℝ)) ^ (1 / 4 : ℝ) * ((u₂ : ℝ) / (v₂ : ℝ)) ^ (1 / 4 : ℝ) =
                (((u₁ * u₂ : ℕ) : ℝ) / ((v₁ * v₂ : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
              congr 1; push_cast; ring
            rw [← hrpow]; ring
    · have h0 : ∑ d ∈ Finset.Icc 1 (X₁ * X₂),
          ‖dirichletConv a₁ a₂ (d * u)‖ * ‖dirichletConv a₁ a₂ (d * v)‖ /
            ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ)) = 0 :=
        Finset.sum_eq_zero fun d _ => by
          rw [not_and_or] at huv_sm
          rcases huv_sm with hnu | hnv
          · have : dirichletConv a₁ a₂ (d * u) = 0 :=
              dirichletConv_smooth hsm₁ hsm₂ _ fun h => hnu (isSmoothOn_dvd hu1 (dvd_mul_left u d) h)
            simp [this]
          · have : dirichletConv a₁ a₂ (d * v) = 0 :=
              dirichletConv_smooth hsm₁ hsm₂ _ fun h => hnv (isSmoothOn_dvd hv1 (dvd_mul_left v d) h)
            simp [this]
      rw [h0]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (mul_nonneg h₁.1 h₂.1)

/-! ## 3. `HasCombResonantBound` for Unit, Block-Exp, and Multi-Exp (`k = 1`) -/

lemma hasCombResonantBound_unitCoeff (X : ℕ) : HasCombResonantBound X unitCoeff 1 := by
  have h1sum : ∑ d ∈ Finset.Icc 1 X, ‖unitCoeff d‖ ^ 2 / (d : ℝ) ≤ 1 := by
    by_cases hX : 1 ≤ X
    · rw [Finset.sum_eq_single 1 (fun n _ hn => by simp [unitCoeff, hn])
        (fun h => absurd (Finset.mem_Icc.mpr ⟨le_rfl, hX⟩) h)]; simp [unitCoeff]
    · have : X = 0 := by omega
      subst this; simp
  refine ⟨by norm_num, h1sum, fun u v _ _ _ => ?_⟩
  by_cases huv : u = 1 ∧ v = 1
  · rcases huv with ⟨rfl, rfl⟩
    simpa [mul_one, sq] using h1sum
  · have h0 : ∑ d ∈ Finset.Icc 1 X,
        ‖unitCoeff (d * u)‖ * ‖unitCoeff (d * v)‖ / ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun d _ => by
        rw [not_and_or] at huv
        rcases huv with hne | hne
        · simp [unitCoeff, show d * u ≠ 1 from fun h => hne (Nat.eq_one_of_mul_eq_one_left h)]
        · simp [unitCoeff, show d * v ≠ 1 from fun h => hne (Nat.eq_one_of_mul_eq_one_left h)]
    rw [h0]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _) zero_le_one

/-- Elementary inequality `1 / √(u * v) ≤ (u / v)^{1/4}` for all `u, v ≥ 1`. -/
lemma inv_sqrt_mul_le_rpow_quarter {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    1 / Real.sqrt ((u * v : ℕ) : ℝ) ≤ ((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ) := by
  have hup : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hvp : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hu0 : (0 : ℝ) < (u : ℝ) := by linarith
  have hv0 : (0 : ℝ) < (v : ℝ) := by linarith
  have hlhs : 1 / Real.sqrt ((u * v : ℕ) : ℝ) = (u : ℝ) ^ (-(1 / 2 : ℝ)) * (v : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Nat.cast_mul, Real.sqrt_mul hu0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.rpow_neg hu0.le, Real.rpow_neg hv0.le]; ring
  have hrhs : ((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ) = (u : ℝ) ^ (1 / 4 : ℝ) * (v : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.div_rpow hu0.le hv0.le, div_eq_mul_inv, ← Real.rpow_neg hv0.le]
  rw [hlhs, hrhs]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hup (by norm_num))
    (Real.rpow_le_rpow_of_exponent_le hvp (by norm_num))
    (Real.rpow_nonneg hv0.le _) (Real.rpow_nonneg hu0.le _)

/-- Every `blockExpCoeff P 1 R c` (`k = 1`, `‖c p‖ ≤ 1`) satisfies `HasCombResonantBound`
with `D = dirichletPolyDiag X (blockExpCoeff P 1 R c)`. -/
lemma hasCombResonantBound_blockExpCoeff_one {P : Finset ℕ} (R X : ℕ) {c : ℕ → ℂ}
    (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) :
    HasCombResonantBound X (blockExpCoeff P 1 R c) (dirichletPolyDiag X (blockExpCoeff P 1 R c)) := by
  refine ⟨dirichletPolyDiag_nonneg _ _, le_rfl, fun u v hu hv _ => ?_⟩
  have hle_d : ∀ d w : ℕ, 1 ≤ d → 1 ≤ w →
      ‖blockExpCoeff P 1 R c (d * w)‖ ≤ ‖blockExpCoeff P 1 R c d‖ := by
    intro d w hd hw
    unfold blockExpCoeff
    by_cases hcond : isSmoothOn P (d * w) ∧ (d * w).primeFactorsList.length ≤ R
    · have hdw_len : (d * w).primeFactorsList.length = d.primeFactorsList.length + w.primeFactorsList.length := by
        simpa [List.length_append] using (Nat.perm_primeFactorsList_mul (by omega : d ≠ 0) (by omega : w ≠ 0)).length_eq
      have hcond_d : isSmoothOn P d ∧ d.primeFactorsList.length ≤ R :=
        ⟨isSmoothOn_dvd hd (dvd_mul_right d w) hcond.1, by omega⟩
      have hsm_w : isSmoothOn P w := isSmoothOn_dvd hw (dvd_mul_left w d) hcond.1
      simp only [hcond, hcond_d, and_self, ↓reduceIte, Complex.ofReal_one, one_pow, one_mul,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (multNu_pos _).le]
      rw [multPow_mul_eq c hd hw, norm_mul]
      exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (norm_multPow_le_one hc hsm_w))
        (multNu_mul_le hd hw) (multNu_pos _).le (norm_nonneg _)
    · simp only [hcond, ↓reduceIte, norm_zero]; exact norm_nonneg _
  calc ∑ d ∈ Finset.Icc 1 X,
        ‖blockExpCoeff P 1 R c (d * u)‖ * ‖blockExpCoeff P 1 R c (d * v)‖ /
          ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 X,
          (1 / Real.sqrt ((u * v : ℕ) : ℝ)) * (‖blockExpCoeff P 1 R c d‖ ^ 2 / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hsq : ‖blockExpCoeff P 1 R c (d * u)‖ * ‖blockExpCoeff P 1 R c (d * v)‖ ≤
            ‖blockExpCoeff P 1 R c d‖ ^ 2 := by
          rw [sq]; exact mul_le_mul (hle_d d u hd1 hu) (hle_d d v hd1 hv) (norm_nonneg _) (norm_nonneg _)
        calc ‖blockExpCoeff P 1 R c (d * u)‖ * ‖blockExpCoeff P 1 R c (d * v)‖ /
              ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ))
            ≤ ‖blockExpCoeff P 1 R c d‖ ^ 2 / ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = (1 / Real.sqrt ((u * v : ℕ) : ℝ)) * (‖blockExpCoeff P 1 R c d‖ ^ 2 / (d : ℝ)) := by ring
    _ = (1 / Real.sqrt ((u * v : ℕ) : ℝ)) * dirichletPolyDiag X (blockExpCoeff P 1 R c) := by
        rw [← Finset.mul_sum]; rfl
    _ ≤ ((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ) * dirichletPolyDiag X (blockExpCoeff P 1 R c) :=
        mul_le_mul_of_nonneg_right (inv_sqrt_mul_le_rpow_quarter hu hv) (dirichletPolyDiag_nonneg _ _)

/-- `multiExpCoeff B 1 R c ℓ` satisfies `HasCombResonantBound` on disjoint blocks `B` with `‖c p‖ ≤ 1`. -/
theorem hasCombResonantBound_multiExpCoeff_one {B : ℕ → Finset ℕ} {R Xb : ℕ → ℕ} {c : ℕ → ℂ}
    (hdj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ i, ∀ p ∈ B i, ‖c p‖ ≤ 1)
    (hXb : ∀ i n, isSmoothOn (B i) n → n.primeFactorsList.length ≤ R i → n ≤ Xb i) :
    ∀ ℓ : ℕ, HasCombResonantBound (multiExpLen Xb ℓ) (multiExpCoeff B 1 R c ℓ)
      (dirichletPolyDiag (multiExpLen Xb ℓ) (multiExpCoeff B 1 R c ℓ)) := by
  intro ℓ
  induction ℓ with
  | zero =>
    have hdiag : dirichletPolyDiag 1 unitCoeff = 1 := by simp [dirichletPolyDiag, unitCoeff]
    simpa [multiExpLen, multiExpCoeff, hdiag] using hasCombResonantBound_unitCoeff 1
  | succ ℓ ih =>
    have hdj' : Disjoint ((Finset.range ℓ).biUnion B) (B ℓ) :=
      Finset.disjoint_left.mpr fun p hp hpℓ => by
        obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
        exact Finset.disjoint_left.mp (hdj i ℓ (Finset.mem_range.mp hi).ne) hpi hpℓ
    have hsm1 := multiExpCoeff_smooth B 1 R c ℓ
    have hsm2 : ∀ n, ¬isSmoothOn (B ℓ) n → blockExpCoeff (B ℓ) 1 (R ℓ) c n = 0 := fun n hns => by
      unfold blockExpCoeff; simp [hns]
    have htr1 := multiExpCoeff_trunc 1 c hXb ℓ
    have htr2 : ∀ n, Xb ℓ < n → blockExpCoeff (B ℓ) 1 (R ℓ) c n = 0 := fun n hlt => by
      unfold blockExpCoeff
      have hnot : ¬(isSmoothOn (B ℓ) n ∧ n.primeFactorsList.length ≤ R ℓ) :=
        fun h => by linarith [hXb ℓ n h.1 h.2]
      simp [hnot]
    have hconv := hasCombResonantBound_dirichletConv hdj' hsm1 hsm2 htr1 htr2 ih
      (hasCombResonantBound_blockExpCoeff_one (R ℓ) (Xb ℓ) (hc ℓ))
    have hdiag_eq : dirichletPolyDiag (multiExpLen Xb ℓ * Xb ℓ)
        (dirichletConv (multiExpCoeff B 1 R c ℓ) (blockExpCoeff (B ℓ) 1 (R ℓ) c)) =
        dirichletPolyDiag (multiExpLen Xb ℓ) (multiExpCoeff B 1 R c ℓ) *
          dirichletPolyDiag (Xb ℓ) (blockExpCoeff (B ℓ) 1 (R ℓ) c) :=
      dirichletPolyDiag_dirichletConv hdj' le_rfl hsm1 hsm2 htr1 htr2
    simpa [multiExpLen, multiExpCoeff, hdiag_eq] using hconv

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `hasCombResonantBound_unitCoeff` and `hasCombResonantBound_blockExpCoeff_one`
instantiate concretely at `P = ∅, X = 1`. -/
example : HasCombResonantBound 1 unitCoeff 1 ∧
    HasCombResonantBound 1 (blockExpCoeff ∅ 1 1 (fun _ => 0))
      (dirichletPolyDiag 1 (blockExpCoeff ∅ 1 1 (fun _ => 0))) :=
  ⟨hasCombResonantBound_unitCoeff 1,
   hasCombResonantBound_blockExpCoeff_one 1 1 (fun _ h => absurd h (Finset.notMem_empty _))⟩

end HardGapBarrier1.HarperComb
