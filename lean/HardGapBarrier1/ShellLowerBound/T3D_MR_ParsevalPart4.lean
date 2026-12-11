/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_ParsevalPart3

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Short-Interval Parseval (Part 4: Boxcar Integrability & Frequency Split)

Helper lemmas extracted from `mr_short_interval_mu_chi`:
1. `continuous_boxGaussKer_shift` and `integrable_boxGaussKer_shift`
2. `integrable_norm_sq_boxGaussDirSum`
3. `mr_parseval_fourier_block_bound`: splits the Gaussian-weighted Fourier integral at `|t| = K / σ`
   into the low-frequency `mr16_prop1_rh` piece and the high-frequency `high_freq_gauss_tail_le` piece.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

lemma continuous_boxGaussKer_shift {δ σ : ℝ} (hσ : 0 < σ) (a₀ : ℝ) :
    Continuous (fun v : ℝ => boxGaussKer δ σ (a₀ - v)) := by
  unfold boxGaussKer
  refine continuous_const.mul (MeasureTheory.continuous_of_dominated (bound := fun _ => 1 / σ)
    (fun v => ((continuous_gaussKer σ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun v => Filter.Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (gaussKer_nonneg hσ _)]; unfold gaussKer
      have hexp : Real.exp (-Real.pi * ((a₀ - v - s) / σ) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ((a₀ - v - s) / σ)])
      nlinarith [one_div_pos.mpr hσ])
    (integrable_const _)
    (Filter.Eventually.of_forall fun s => (continuous_gaussKer σ).comp ((continuous_const.sub continuous_id).sub continuous_const)))

lemma integrable_boxGaussKer_shift {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (a₀ : ℝ) :
    Integrable (fun v : ℝ => boxGaussKer δ σ (a₀ - v)) := by
  have hdom_v : ∀ v : ℝ, ‖boxGaussKer δ σ (a₀ - v)‖ ≤
      (1 / δ) * (if |a₀ - v| ≤ δ + 1 then (1 : ℝ) else σ ^ 2 / (a₀ - v - δ) ^ 2 + σ ^ 2 / (a₀ - v) ^ 2) := fun v => by
    have hbd := boxGaussKer_bounds hδ hσ (a₀ - v)
    rw [Real.norm_of_nonneg hbd.1]
    split_ifs with hclose
    · simpa using hbd.2.1
    · push Not at hclose
      rcases lt_or_ge (a₀ - v) 0 with hneg | hpos
      · have h1 := hbd.2.2.2.1 hneg
        have hind : boxInd δ (a₀ - v) = 0 := by unfold boxInd; exact ite_eq_right_iff.mpr fun h => by linarith [h.1]
        rw [hind, zero_sub, abs_neg, abs_of_nonneg hbd.1] at h1
        linarith [show 0 ≤ (1 / δ) * (σ ^ 2 / (a₀ - v - δ) ^ 2) by positivity]
      · have hgt : δ < a₀ - v := by rw [abs_of_nonneg hpos] at hclose; linarith
        have h1 := hbd.2.2.2.2.1 hgt
        have hind : boxInd δ (a₀ - v) = 0 := by unfold boxInd; exact ite_eq_right_iff.mpr fun h => by linarith [h.2]
        rw [hind, zero_sub, abs_neg, abs_of_nonneg hbd.1] at h1
        linarith [show 0 ≤ (1 / δ) * (σ ^ 2 / (a₀ - v) ^ 2) by positivity]
  have hinv2_int : ∀ b₀ : ℝ, Integrable (fun v : ℝ => if |v - b₀| ≤ 1 then (0 : ℝ) else 1 / (v - b₀) ^ 2) := fun b₀ => by
    have h0 : Integrable (fun u : ℝ => if |u| ≤ 1 then (0 : ℝ) else 1 / u ^ 2) := by
      have h1 : IntegrableOn (fun u : ℝ => 1 / u ^ 2) (Set.Ioi 1) := by
        have h := integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) (by norm_num)
        refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
        have hu0 : (0 : ℝ) < u := lt_trans zero_lt_one hu
        dsimp only
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast, one_div]
      have h2 : IntegrableOn (fun u : ℝ => 1 / u ^ 2) (Set.Iio (-1)) := by
        have := h1.comp_neg
        simpa [neg_sq] using this
      have hcov : (fun u : ℝ => if |u| ≤ 1 then (0 : ℝ) else 1 / u ^ 2) =
          (Set.Ioi (1 : ℝ)).indicator (fun u => 1 / u ^ 2) + (Set.Iio (-1 : ℝ)).indicator (fun u => 1 / u ^ 2) := by
        funext u; simp only [Pi.add_apply, Set.indicator_apply, Set.mem_Ioi, Set.mem_Iio]
        by_cases h1u : 1 < u
        · have hn1 : ¬ |u| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
          have hn2 : ¬ u < -1 := by linarith
          simp [hn1, h1u, hn2]
        · by_cases h2u : u < -1
          · have hn1 : ¬ |u| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
            simp [hn1, h1u, h2u]
          · have hle : |u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            simp [hle, h1u, h2u]
      rw [hcov]
      exact (h1.integrable_indicator measurableSet_Ioi).add (h2.integrable_indicator measurableSet_Iio)
    exact h0.comp_sub_right b₀
  have hdom_int : Integrable (fun v : ℝ => (1 / δ) *
      ((Set.Icc (a₀ - (δ + 1)) (a₀ + (δ + 1))).indicator (fun _ => (1 : ℝ)) v +
       σ ^ 2 * (if |v - (a₀ - δ)| ≤ 1 then (0 : ℝ) else 1 / (v - (a₀ - δ)) ^ 2) +
       σ ^ 2 * (if |v - a₀| ≤ 1 then (0 : ℝ) else 1 / (v - a₀) ^ 2))) :=
    (((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).add
      ((hinv2_int (a₀ - δ)).const_mul (σ ^ 2)) |>.add
      ((hinv2_int a₀).const_mul (σ ^ 2))).const_mul (1 / δ)
  refine Integrable.mono' hdom_int (continuous_boxGaussKer_shift hσ a₀).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => (hdom_v v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  by_cases hclose : |a₀ - v| ≤ δ + 1
  · simp only [hclose, ↓reduceIte]
    rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by linarith [(abs_le.mp hclose).2], by linarith [(abs_le.mp hclose).1]⟩)]
    have hnn1 : 0 ≤ σ ^ 2 * (if |v - (a₀ - δ)| ≤ 1 then (0 : ℝ) else 1 / (v - (a₀ - δ)) ^ 2) := by split_ifs <;> positivity
    have hnn2 : 0 ≤ σ ^ 2 * (if |v - a₀| ≤ 1 then (0 : ℝ) else 1 / (v - a₀) ^ 2) := by split_ifs <;> positivity
    linarith
  · simp only [hclose, ↓reduceIte]; push Not at hclose
    have h1 : ¬ |v - a₀| ≤ 1 := by rw [abs_sub_comm]; linarith
    have h2 : ¬ |v - (a₀ - δ)| ≤ 1 := by
      intro hle
      have := abs_sub_le (a₀ - v) δ 0
      have habs : |a₀ - v - δ| = |v - (a₀ - δ)| := by rw [show a₀ - v - δ = -(v - (a₀ - δ)) by ring, abs_neg]
      simp only [habs, sub_zero, abs_of_pos hδ] at this; linarith
    simp only [h1, h2, ↓reduceIte]
    have hnn0 : 0 ≤ (Set.Icc (a₀ - (δ + 1)) (a₀ + (δ + 1))).indicator (fun _ => (1 : ℝ)) v :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hsq1 : (v - (a₀ - δ)) ^ 2 = (a₀ - v - δ) ^ 2 := by ring
    have hsq2 : (v - a₀) ^ 2 = (a₀ - v) ^ 2 := by ring
    rw [hsq1, hsq2]
    linarith [show σ ^ 2 * (1 / (a₀ - v - δ) ^ 2) = σ ^ 2 / (a₀ - v - δ) ^ 2 by ring,
      show σ ^ 2 * (1 / (a₀ - v) ^ 2) = σ ^ 2 / (a₀ - v) ^ 2 by ring]

lemma continuous_and_integrable_boxGaussDirSum (S : Finset ℕ) (c : ℕ → ℂ) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    Continuous (fun v : ℝ => ‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)‖ ^ 2) ∧
    Integrable (fun v : ℝ => ‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)‖ ^ 2) := by
  have hGc : Continuous (fun v : ℝ => ∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)) :=
    continuous_sum_finset S fun n _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_boxGaussKer_shift hσ (Real.log (n : ℝ))))
  have hG_cont : Continuous (fun v : ℝ => ‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)‖ ^ 2) :=
    hGc.norm.pow 2
  refine ⟨hG_cont, ?_⟩
  have hG_dom : ∀ v : ℝ, ‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)‖ ≤
      ∑ n ∈ S, ‖c n‖ * boxGaussKer δ σ (Real.log (n : ℝ) - v) := fun v => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (boxGaussKer_bounds hδ hσ _).1]
  set B_G : ℝ := ∑ n ∈ S, ‖c n‖ * (1 / δ)
  have hBG_nn : 0 ≤ B_G := Finset.sum_nonneg fun _ _ => by positivity
  have hBG_le : ∀ v : ℝ, ‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)‖ ≤ B_G := fun v =>
    (hG_dom v).trans (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (boxGaussKer_bounds hδ hσ _).2.1 (norm_nonneg _))
  refine Integrable.mono' ((integrable_sum_finset S fun n _ =>
      (integrable_boxGaussKer_shift hδ hσ (Real.log (n : ℝ))).const_mul ‖c n‖).const_mul B_G)
    hG_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul (hBG_le v) (hG_dom v) (norm_nonneg _) hBG_nn

/-- Frequency-split bound on the Gaussian-weighted Dirichlet polynomial integral. -/
lemma mr_parseval_fourier_block_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X σ K T_lo ε_blk : ℝ} (hX : 16 ≤ X) (hσ : 0 < σ) (hK : 1 ≤ K) (hT_lo : K / σ ≤ T_lo)
    (_hε_blk : 0 < ε_blk)
    (hp1 : ∫ t in Set.Icc (-T_lo) T_lo, ‖muChiPoly χ X t‖ ^ 2 ≤ ε_blk / 4)
    (hp2 : ∫ t in Set.Icc (-(2 * T_lo)) (2 * T_lo), ‖muChiPoly χ (2 * X) t‖ ^ 2 ≤ ε_blk / 4)
    (hhigh : ∫ t in {t : ℝ | K / σ < |t|}, Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) *
      ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (((ArithmeticFunction.moebius n : ℂ) * χ n) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤ ε_blk) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) *
      ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (((ArithmeticFunction.moebius n : ℂ) * χ n) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤ ε_blk := by
  set S : Finset ℕ := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  let c : ℕ → ℂ := fun n => ((ArithmeticFunction.moebius n : ℂ) * χ n) / (n : ℂ)
  let g_t : ℝ → ℝ := fun t => Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) * ‖∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
  have hS_split : ∀ t : ℝ, ∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I) = muChiPoly χ X t + muChiPoly χ (2 * X) t := fun t => by
    unfold muChiPoly
    have hdisj : Disjoint (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) (Finset.Ioc ⌊2 * X⌋₊ ⌊2 * (2 * X)⌋₊) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hun : Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ∪ Finset.Ioc ⌊2 * X⌋₊ ⌊2 * (2 * X)⌋₊ = S := by
      ext n; simp only [S, Finset.mem_union, Finset.mem_Ioc, show 2 * (2 * X) = 4 * X by ring]
      have hle : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
      have hle2 : ⌊2 * X⌋₊ ≤ ⌊4 * X⌋₊ := Nat.floor_mono (by linarith)
      omega
    rw [← hun, Finset.sum_union hdisj]
  have hg_int : Integrable g_t := by
    have hF_bd : ∃ C_F : ℝ, 0 ≤ C_F ∧ ∀ t : ℝ, ‖∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ C_F := by
      refine ⟨∑ n ∈ S, ‖c n‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t => ?_⟩
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      rw [norm_mul]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by have := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hn).1; linarith
      have hunit : ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)),
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
          show (Real.log (n : ℝ) : ℂ) * (-(t : ℂ) * I) = ((-(Real.log (n : ℝ) * t) : ℝ) : ℂ) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hunit, mul_one]
    obtain ⟨C_F, _, hCF⟩ := hF_bd
    have hcont : Continuous g_t := by
      have hFc : Continuous (fun t : ℝ => ∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)) := by
        rw [funext hS_split]; exact (continuous_muChiPoly χ X).add (continuous_muChiPoly χ (2 * X))
      exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2)).mul (hFc.norm.pow 2)
    exact Integrable.mono' ((integrable_exp_neg_mul_sq (show 0 < σ ^ 2 / (2 * Real.pi) by positivity)).mul_const (C_F ^ 2))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by dsimp only [g_t]; positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hCF t) 2) (Real.exp_pos _).le)
  have hsplit_t : ∫ t : ℝ, g_t t = (∫ t in Set.Icc (-(K / σ)) (K / σ), g_t t) + ∫ t in {t : ℝ | K / σ < |t|}, g_t t := by
    have hcompl : (Set.Icc (-(K / σ)) (K / σ))ᶜ = {t : ℝ | K / σ < |t|} := by
      ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, not_le]
    rw [← hcompl]; exact (integral_add_compl (s := Set.Icc (-(K / σ)) (K / σ)) measurableSet_Icc hg_int).symm
  have hlow_t : ∫ t in Set.Icc (-(K / σ)) (K / σ), g_t t ≤ ε_blk := by
    have hT_le2 : K / σ ≤ 2 * T_lo := by
      have hpos : 0 < K / σ := by positivity
      linarith
    have hpt_low : ∀ t ∈ Set.Icc (-(K / σ)) (K / σ),
        g_t t ≤ 2 * ‖muChiPoly χ X t‖ ^ 2 + 2 * ‖muChiPoly χ (2 * X) t‖ ^ 2 := fun t _ => by
      dsimp only [g_t]; rw [hS_split t]
      have hexp1 : Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [show 0 < σ ^ 2 / (2 * Real.pi) by positivity, sq_nonneg t])
      have hsq : ‖muChiPoly χ X t + muChiPoly χ (2 * X) t‖ ^ 2 ≤ 2 * ‖muChiPoly χ X t‖ ^ 2 + 2 * ‖muChiPoly χ (2 * X) t‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (muChiPoly χ X t) (muChiPoly χ (2 * X) t)) 2
        nlinarith [sq_nonneg (‖muChiPoly χ X t‖ - ‖muChiPoly χ (2 * X) t‖)]
      calc Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) * ‖muChiPoly χ X t + muChiPoly χ (2 * X) t‖ ^ 2
          ≤ 1 * ‖muChiPoly χ X t + muChiPoly χ (2 * X) t‖ ^ 2 := mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)
        _ ≤ _ := by linarith
    have h1_int : IntegrableOn (fun t : ℝ => 2 * ‖muChiPoly χ X t‖ ^ 2) (Set.Icc (-(K / σ)) (K / σ)) :=
      (continuous_const.mul ((continuous_muChiPoly χ X).norm.pow 2)).integrableOn_Icc
    have h2_int : IntegrableOn (fun t : ℝ => 2 * ‖muChiPoly χ (2 * X) t‖ ^ 2) (Set.Icc (-(K / σ)) (K / σ)) :=
      (continuous_const.mul ((continuous_muChiPoly χ (2 * X)).norm.pow 2)).integrableOn_Icc
    have hmono_low := setIntegral_mono_on hg_int.integrableOn (h1_int.add h2_int) measurableSet_Icc hpt_low
    have hadd_int : ∫ t in Set.Icc (-(K / σ)) (K / σ), (2 * ‖muChiPoly χ X t‖ ^ 2 + 2 * ‖muChiPoly χ (2 * X) t‖ ^ 2) =
        2 * (∫ t in Set.Icc (-(K / σ)) (K / σ), ‖muChiPoly χ X t‖ ^ 2) +
        2 * (∫ t in Set.Icc (-(K / σ)) (K / σ), ‖muChiPoly χ (2 * X) t‖ ^ 2) := by
      rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
    dsimp only [Pi.add_apply] at hmono_low
    rw [hadd_int] at hmono_low
    have hsub1 : ∫ t in Set.Icc (-(K / σ)) (K / σ), ‖muChiPoly χ X t‖ ^ 2 ≤
        ∫ t in Set.Icc (-T_lo) T_lo, ‖muChiPoly χ X t‖ ^ 2 :=
      setIntegral_mono_set ((continuous_muChiPoly χ X).norm.pow 2).integrableOn_Icc
        (MeasureTheory.ae_of_all _ fun _ => sq_nonneg _) (MeasureTheory.ae_of_all _ (Set.Icc_subset_Icc (by linarith) hT_lo))
    have hsub2 : ∫ t in Set.Icc (-(K / σ)) (K / σ), ‖muChiPoly χ (2 * X) t‖ ^ 2 ≤
        ∫ t in Set.Icc (-(2 * T_lo)) (2 * T_lo), ‖muChiPoly χ (2 * X) t‖ ^ 2 :=
      setIntegral_mono_set ((continuous_muChiPoly χ (2 * X)).norm.pow 2).integrableOn_Icc
        (MeasureTheory.ae_of_all _ fun _ => sq_nonneg _) (MeasureTheory.ae_of_all _ (Set.Icc_subset_Icc (by linarith) hT_le2))
    linarith only [hmono_low, hsub1, hsub2, hp1, hp2]
  change (1 / (2 * Real.pi)) * ∫ t : ℝ, g_t t ≤ ε_blk
  rw [hsplit_t]
  have hpi : 2 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  calc (1 / (2 * Real.pi)) * ((∫ t in Set.Icc (-(K / σ)) (K / σ), g_t t) + ∫ t in {t : ℝ | K / σ < |t|}, g_t t)
      ≤ (1 / 2) * (ε_blk + ε_blk) :=
        mul_le_mul (one_div_le_one_div_of_le (by norm_num) hpi) (add_le_add hlow_t hhigh)
          (add_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ => by dsimp only [g_t]; positivity)
            (setIntegral_nonneg (by measurability) fun _ _ => by dsimp only [g_t]; positivity)) (by norm_num)
    _ = ε_blk := by ring

/-- Non-vacuity witness for `T3D_MR_ParsevalPart4`. -/
example : Continuous (fun v : ℝ => boxGaussKer 1 1 (0 - v)) :=
  continuous_boxGaussKer_shift zero_lt_one 0

end HardGapBarrier1.ShellLowerBound
