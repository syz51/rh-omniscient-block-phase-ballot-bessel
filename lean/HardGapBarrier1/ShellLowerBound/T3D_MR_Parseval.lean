/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_ParsevalPart4

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Short-Interval Theorem for `μ · χ` (`T3D_MR_Parseval`)

Combines `mr16_prop1_rh`, `gauss_box_l2_le_fourier`, `box_smooth_err_le`, `high_freq_gauss_tail_le`,
`additive_to_mult_block_err`, and `mr_parseval_fourier_block_bound` to prove `mr_short_interval_mu_chi`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- Single-subinterval block bound for `mr_short_interval_mu_chi`:
bounds `∫ x ∈ [Xm, Xm + X/M], ‖(1/H) ∑_{x < n ≤ x+H} μ(n) χ(n)‖² ≤ (ε / M) * X`. -/
private lemma mr_parseval_single_block {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {ε sε η ε_blk K H X Xm C_tail : ℝ} {M : ℕ}
    (hε : 0 < ε) (hsε_pos : 0 < sε) (hsε_sq : sε ^ 2 = ε / 100)
    (hM_ge1 : 1 ≤ M) (hM40 : 40 / sε ≤ (M : ℝ))
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 10) (hη_le_sε : 80 * η ≤ sε / 10)
    (hε_blk_eq : ε_blk = ε / (64 * (M : ℝ))) (hK_ge1 : 1 ≤ K)
    (hK_tail : C_tail * Real.exp (-K ^ 2 / (2 * Real.pi)) ≤ ε_blk)
    (hH_ge4 : 4 ≤ H) (hH_sε : 100 / sε ≤ H) (hH_η : 400 / η ≤ H)
    (hX_ge16 : 16 ≤ X) (hX_sε : 200 * H / sε ≤ X) (h16H_le_X : 16 * H ≤ X)
    (hXm_lo : X ≤ Xm) (hXm_hi : Xm + X / (M : ℝ) ≤ 2 * X)
    (hf_on : IntegrableOn (fun x : ℝ => ‖((1 / H : ℝ) : ℂ) *
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n‖ ^ 2)
      (Set.Icc Xm (Xm + X / (M : ℝ))) volume)
    (hp1 : ∫ t in Set.Icc (-(X / (H / (2 * K / η)))) (X / (H / (2 * K / η))), ‖muChiPoly χ X t‖ ^ 2 ≤ ε_blk / 4)
    (hp2 : ∫ t in Set.Icc (-((2 * X) / (H / (2 * K / η)))) ((2 * X) / (H / (2 * K / η))), ‖muChiPoly χ (2 * X) t‖ ^ 2 ≤ ε_blk / 4)
    (htail_bd : ∀ X' σ' K' : ℝ, ∀ c' : ℕ → ℂ, 16 ≤ X' → 0 < σ' → 2 ≤ σ' * X' → 1 ≤ K' →
      (∀ n ∈ Finset.Ioc ⌊X'⌋₊ ⌊4 * X'⌋₊, ‖c' n‖ ≤ 1 / (n : ℝ)) →
      ∫ t in {t : ℝ | K' / σ' < |t|}, Real.exp (-(σ' ^ 2 / (2 * Real.pi)) * t ^ 2) *
        ‖∑ n ∈ Finset.Ioc ⌊X'⌋₊ ⌊4 * X'⌋₊, c' n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        C_tail * Real.exp (-K' ^ 2 / (2 * Real.pi))) :
    ∫ x in Set.Icc Xm (Xm + X / (M : ℝ)),
      ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n‖ ^ 2 ≤
      (ε / (M : ℝ)) * X := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hH_pos : 0 < H := by linarith
  have hX_pos : 0 < X := by linarith
  have hK_pos : 0 < K := by linarith
  have hε_blk_pos : 0 < ε_blk := by rw [hε_blk_eq]; positivity
  have hXm_pos : 0 < Xm := by linarith
  have hXm_le2X : Xm ≤ 2 * X := by linarith [show 0 ≤ X / (M : ℝ) by positivity]
  have hXm1_pos : 0 < Xm + X / (M : ℝ) := by linarith [show 0 ≤ X / (M : ℝ) by positivity]
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ) * χ n
  have ha_le1 : ∀ n : ℕ, ‖a n‖ ≤ 1 := fun n => by
    dsimp only [a]; rw [norm_mul]
    have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      by_cases h : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
    exact (mul_le_mul hμ (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
  let c : ℕ → ℂ := fun n => a n / (n : ℂ)
  set S : Finset ℕ := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  set δ : ℝ := H / Xm
  set σ : ℝ := η * δ
  have hδ_pos : 0 < δ := div_pos hH_pos hXm_pos
  have hδ_le : δ ≤ 1 / 16 := by dsimp only [δ]; rw [div_le_iff₀ hXm_pos]; linarith
  have hσ_pos : 0 < σ := mul_pos hη_pos hδ_pos
  have hσ_le : σ ≤ δ := mul_le_of_le_one_left hδ_pos.le (by linarith)
  have hδX : H / 2 ≤ δ * X := by dsimp only [δ]; rw [div_mul_eq_mul_div, le_div_iff₀ hXm_pos]; nlinarith
  have hσX_ge2 : 2 ≤ σ * X := by
    have h1 : η * (H / 2) ≤ σ * X := (mul_le_mul_of_nonneg_left hδX hη_pos.le).trans_eq (by dsimp only [σ]; ring)
    have h2 : 400 ≤ η * H := (div_le_iff₀ hη_pos).mp hH_η |>.trans_eq (mul_comm _ _)
    linarith only [h1, h2]
  let G_box : ℝ → ℂ := fun v => ∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)
  have hpt_x : ∀ x ∈ Set.Icc Xm (Xm + X / (M : ℝ)),
      ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n‖ ^ 2 ≤
        2 * ‖G_box (Real.log x)‖ ^ 2 + 2 * sε ^ 2 := fun x hx => by
    have hx_pos : 0 < x := by linarith [hx.1]
    have hv_lo : Real.log X ≤ Real.log x := Real.log_le_log hX_pos (by linarith [hx.1])
    have hv_hi : Real.log x ≤ Real.log (2 * X) := Real.log_le_log hx_pos (by linarith [hx.2])
    have herr1 := additive_to_mult_block_err a hX_ge16 hH_ge4 h16H_le_X hM_ge1 hXm_lo hXm_hi hx.1 hx.2 ha_le1
    have herr2 : ‖(∑ n ∈ S, (a n / (n : ℂ)) * (boxInd δ (Real.log (n : ℝ) - Real.log x) : ℂ)) - G_box (Real.log x)‖ ≤
        80 * (σ / δ) + 16 / (δ * X) := by
      dsimp only [G_box, c]; rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ S, ‖(a n / (n : ℂ)) * (boxInd δ (Real.log (n : ℝ) - Real.log x) : ℂ) -
          (a n / (n : ℂ)) * (boxGaussKer δ σ (Real.log (n : ℝ) - Real.log x) : ℂ)‖ ≤
          (1 / (n : ℝ)) * |boxInd δ (Real.log (n : ℝ) - Real.log x) - boxGaussKer δ σ (Real.log (n : ℝ) - Real.log x)| := fun n _ => by
        rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (ha_le1 n) (Nat.cast_nonneg n)) (abs_nonneg _)
      exact (Finset.sum_le_sum hterm).trans (box_smooth_err_le hX_ge16 hδ_pos (by linarith) hσ_pos hσ_le hv_lo hv_hi)
    have htot_err : 4 / (M : ℝ) + 16 * H / X + 1 / H + (80 * (σ / δ) + 16 / (δ * X)) ≤ sε := by
      have h1 : 4 / (M : ℝ) ≤ sε / 10 := by
        rw [div_le_iff₀ hM_pos]; have h1' := (div_le_iff₀ hsε_pos).mp hM40; linarith only [h1']
      have h2 : 16 * H / X ≤ sε / 10 := by
        rw [div_le_iff₀ hX_pos]; have h2' := (div_le_iff₀ hsε_pos).mp hX_sε; linarith only [h2', hH_pos]
      have h3 : 1 / H ≤ sε / 10 := by
        rw [div_le_iff₀ hH_pos]; have h3' := (div_le_iff₀ hsε_pos).mp hH_sε; linarith only [h3']
      have h4 : 80 * (σ / δ) ≤ sε / 10 := by rw [mul_div_cancel_right₀ η hδ_pos.ne']; exact hη_le_sε
      have h5 : 16 / (δ * X) ≤ sε / 2 := by
        calc 16 / (δ * X) ≤ 16 / (H / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hδX
          _ = 32 / H := by ring
          _ ≤ sε / 2 := by rw [div_le_iff₀ hH_pos]; have h5' := (div_le_iff₀ hsε_pos).mp hH_sε; linarith only [h5']
      linarith only [h1, h2, h3, h4, h5, hsε_pos]
    have hnorm_tot : ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n‖ ≤ ‖G_box (Real.log x)‖ + sε := by
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n)
        (∑ n ∈ S, (a n / (n : ℂ)) * (boxInd δ (Real.log (n : ℝ) - Real.log x) : ℂ))
        (G_box (Real.log x))
      have hnt := norm_le_norm_add_norm_sub' (((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n) (G_box (Real.log x))
      linarith only [htri, herr1, herr2, htot_err, hnt]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_tot 2
    nlinarith only [hsq, sq_nonneg (‖G_box (Real.log x)‖ - sε)]
  obtain ⟨hG_cont, hG_int_all⟩ := continuous_and_integrable_boxGaussDirSum S c hδ_pos hσ_pos
  have hG_on : IntegrableOn (fun x : ℝ => ‖G_box (Real.log x)‖ ^ 2) (Set.Icc Xm (Xm + X / (M : ℝ))) volume :=
    (hG_cont.comp_continuousOn (Real.continuousOn_log.mono fun (x : ℝ) (hx : x ∈ Set.Icc Xm (Xm + X / (M : ℝ))) =>
      (lt_of_lt_of_le hXm_pos hx.1).ne')).integrableOn_Icc
  have hGx_int : IntegrableOn (fun x : ℝ => 2 * ‖G_box (Real.log x)‖ ^ 2 + 2 * sε ^ 2) (Set.Icc Xm (Xm + X / (M : ℝ))) volume :=
    (hG_on.const_mul 2).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hint_le : ∫ x in Set.Icc Xm (Xm + X / (M : ℝ)),
      ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n‖ ^ 2 ≤
      2 * (∫ x in Set.Icc Xm (Xm + X / (M : ℝ)), ‖G_box (Real.log x)‖ ^ 2) + 2 * sε ^ 2 * (X / (M : ℝ)) := by
    have h1 := setIntegral_mono_on hf_on hGx_int measurableSet_Icc hpt_x
    rw [integral_add (hG_on.const_mul 2) (integrableOn_const (hs := measure_Icc_lt_top.ne)),
      integral_const_mul, setIntegral_const, Measure.real_def, Real.volume_Icc,
      show Xm + X / (M : ℝ) - Xm = X / (M : ℝ) by ring,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h1
    linarith only [h1]
  have hchg_x : ∫ x in Set.Icc Xm (Xm + X / (M : ℝ)), ‖G_box (Real.log x)‖ ^ 2 ≤ 2 * X * ∫ v : ℝ, ‖G_box v‖ ^ 2 := by
    have hle_exp : ∫ x in Set.Icc Xm (Xm + X / (M : ℝ)), ‖G_box (Real.log x)‖ ^ 2 =
        ∫ v in Set.Icc (Real.log Xm) (Real.log (Xm + X / (M : ℝ))), Real.exp v * ‖G_box v‖ ^ 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [show 0 ≤ X / (M : ℝ) by positivity]),
        ← intervalIntegral.integral_of_le (Real.log_le_log hXm_pos (by linarith [show 0 ≤ X / (M : ℝ) by positivity]))]
      have hcomp := intervalIntegral.integral_comp_mul_deriv (a := Real.log Xm) (b := Real.log (Xm + X / (M : ℝ)))
        (f := Real.exp) (f' := Real.exp) (g := fun x => ‖G_box (Real.log (max x (Xm / 2)))‖ ^ 2)
        (fun v _ => Real.hasDerivAt_exp v) (Real.continuous_exp.continuousOn)
        (hG_cont.comp (Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const) fun x =>
          (lt_of_lt_of_le (by positivity : 0 < Xm / 2) (le_max_right x _)).ne'))
      rw [Real.exp_log hXm_pos, Real.exp_log hXm1_pos] at hcomp
      have hL : ∫ x in Xm..(Xm + X / (M : ℝ)), ‖G_box (Real.log x)‖ ^ 2 =
          ∫ x in Xm..(Xm + X / (M : ℝ)), ‖G_box (Real.log (max x (Xm / 2)))‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by linarith [show 0 ≤ X / (M : ℝ) by positivity])] at hx
        rw [max_eq_left (by linarith [hx.1])]
      rw [hL, ← hcomp]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (Real.log_le_log hXm_pos (by linarith [show 0 ≤ X / (M : ℝ) by positivity]))] at hv
      have hexp_ge : Xm / 2 ≤ Real.exp v := by
        have := (Real.exp_log hXm_pos).symm.trans_le (Real.exp_le_exp.mpr hv.1); linarith
      simp only [Function.comp_apply, max_eq_left hexp_ge, Real.log_exp]; ring
    rw [hle_exp]
    calc _ ≤ ∫ v in Set.Icc (Real.log Xm) (Real.log (Xm + X / (M : ℝ))), (2 * X) * ‖G_box v‖ ^ 2 :=
          setIntegral_mono_on (Real.continuous_exp.mul hG_cont).integrableOn_Icc
            (continuous_const.mul hG_cont).integrableOn_Icc measurableSet_Icc fun v hv =>
              mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hv.2).trans_eq (Real.exp_log hXm1_pos) |>.trans hXm_hi) (sq_nonneg _)
      _ = 2 * X * ∫ v in Set.Icc (Real.log Xm) (Real.log (Xm + X / (M : ℝ))), ‖G_box v‖ ^ 2 := integral_const_mul _ _
      _ ≤ 2 * X * ∫ v : ℝ, ‖G_box v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hG_int_all (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)
  have hparseval := gauss_box_l2_le_fourier (S := S) (fun n hn => by
    have := (Finset.mem_Ioc.mp hn).1; have : 16 ≤ ⌊X⌋₊ := Nat.le_floor hX_ge16; omega) c hδ_pos hσ_pos
  have hT_le1 : K / σ ≤ X / (H / (2 * K / η)) := by
    dsimp only [σ, δ]; rw [div_div_eq_mul_div]
    have h1 : K / (η * (H / Xm)) = (K * Xm) / (η * H) := by field_simp [hη_pos.ne', hH_pos.ne', hXm_pos.ne']
    have h2 : X * (2 * K / η) / H = (K * (2 * X)) / (η * H) := by field_simp [hη_pos.ne', hH_pos.ne']
    rw [h1, h2]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXm_le2X hK_pos.le) (by positivity)
  have hhigh_t : ∫ t in {t : ℝ | K / σ < |t|}, Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) *
      ‖∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤ ε_blk :=
    (htail_bd X σ K c hX_ge16 hσ_pos hσX_ge2 hK_ge1 fun n _ => by
      dsimp only [c]; rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (ha_le1 n) (Nat.cast_nonneg n)).trans hK_tail
  have hp2_eq : 2 * (X / (H / (2 * K / η))) = (2 * X) / (H / (2 * K / η)) := by ring
  have hfour_bd := mr_parseval_fourier_block_bound χ hX_ge16 hσ_pos hK_ge1 hT_le1 hε_blk_pos
    hp1 (by rw [hp2_eq]; exact hp2) hhigh_t
  have hcomb : ∫ x in Set.Icc Xm (Xm + X / (M : ℝ)),
      ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n‖ ^ 2 ≤
      4 * X * ε_blk + 2 * sε ^ 2 * (X / (M : ℝ)) := by
    have h1 : ∫ v : ℝ, ‖G_box v‖ ^ 2 ≤ ε_blk := hparseval.trans hfour_bd
    nlinarith only [hint_le, hchg_x, h1, hX_pos]
  have hε_eq : 4 * X * ε_blk + 2 * sε ^ 2 * (X / (M : ℝ)) ≤ (ε / (M : ℝ)) * X := by
    rw [hsε_sq, hε_blk_eq]
    have hrew : 4 * X * (ε / (64 * (M : ℝ))) + 2 * (ε / 100) * (X / (M : ℝ)) =
        (4 / 64 + 2 / 100 : ℝ) * ((ε / (M : ℝ)) * X) := by field_simp [hM_pos.ne']
    rw [hrew]; nlinarith only [show 0 < (ε / (M : ℝ)) * X by positivity]
  exact hcomb.trans hε_eq

/-- **Matomäki–Radziwiłł Short-Interval Theorem for `μ · χ` under RH (`mr_short_interval_mu_chi`):**
For every Dirichlet character `χ (mod q)` and every `ε > 0`, there exists `H₀ ≥ 4` such that for
every `H ≥ H₀` there exists `X₀ ≥ 16` such that for all `X ≥ X₀`,
`(1 / X) * ∫ x in Set.Icc X (2 * X), ‖(1 / H) * ∑_{x < n ≤ x + H} μ(n) χ(n)‖ ^ 2 ≤ ε`. -/
theorem mr_short_interval_mu_chi (hRH : RiemannHypothesis) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧
      ∀ H : ℝ, H₀ ≤ H →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            (1 / X) * ∫ x in Set.Icc X (2 * X),
              ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊,
                (ArithmeticFunction.moebius n : ℂ) * χ n‖ ^ 2 ≤ ε := by
  obtain ⟨C_tail, hCtail, htail_bd⟩ := high_freq_gauss_tail_le
  set sε : ℝ := Real.sqrt (ε / 100)
  have hsε_pos : 0 < sε := Real.sqrt_pos.mpr (by positivity)
  have hsε_sq : sε ^ 2 = ε / 100 := Real.sq_sqrt (by positivity)
  set M : ℕ := ⌈40 / sε⌉₊ + 2
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hM40 : 40 / sε ≤ (M : ℝ) := by dsimp only [M]; push_cast; linarith [Nat.le_ceil (40 / sε)]
  set η : ℝ := min (sε / 800) (1 / 10)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 10 := min_le_right _ _
  have hη_le_sε : 80 * η ≤ sε / 10 := by have := min_le_left (sε / 800) (1 / 10); linarith
  set ε_blk : ℝ := ε / (64 * (M : ℝ))
  have hε_blk_pos : 0 < ε_blk := by positivity
  set K : ℝ := max 1 (Real.sqrt (2 * Real.pi * (Real.log (C_tail / ε_blk) + 2)))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_tail : C_tail * Real.exp (-K ^ 2 / (2 * Real.pi)) ≤ ε_blk := by
    have hsq : 2 * Real.pi * (Real.log (C_tail / ε_blk) + 2) ≤ K ^ 2 := by
      have h1 : Real.sqrt (2 * Real.pi * (Real.log (C_tail / ε_blk) + 2)) ≤ K := le_max_right _ _
      by_cases hnn : 0 ≤ 2 * Real.pi * (Real.log (C_tail / ε_blk) + 2)
      · calc 2 * Real.pi * (Real.log (C_tail / ε_blk) + 2)
            = (Real.sqrt (2 * Real.pi * (Real.log (C_tail / ε_blk) + 2))) ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      · linarith [sq_nonneg K]
    have hdiv : Real.log (C_tail / ε_blk) ≤ K ^ 2 / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hexp : Real.exp (-K ^ 2 / (2 * Real.pi)) ≤ ε_blk / C_tail := by
      rw [show -K ^ 2 / (2 * Real.pi) = -(K ^ 2 / (2 * Real.pi)) by ring, Real.exp_neg,
        show ε_blk / C_tail = (C_tail / ε_blk)⁻¹ by field_simp [hCtail.ne', hε_blk_pos.ne']]
      refine inv_anti₀ (by positivity) ?_
      calc C_tail / ε_blk = Real.exp (Real.log (C_tail / ε_blk)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (K ^ 2 / (2 * Real.pi)) := Real.exp_le_exp.mpr hdiv
    calc C_tail * Real.exp (-K ^ 2 / (2 * Real.pi)) ≤ C_tail * (ε_blk / C_tail) :=
          mul_le_mul_of_nonneg_left hexp hCtail.le
      _ = ε_blk := mul_div_cancel₀ ε_blk hCtail.ne'
  obtain ⟨H₁, hH₁_ge4, hprop1⟩ := mr16_prop1_rh hRH χ (ε_blk / 4) (by positivity)
  set fac : ℝ := 2 * K / η
  have hfac_pos : 0 < fac := by positivity
  set H₀ : ℝ := max 4 (max (fac * H₁) (max (100 / sε) (400 / η)))
  refine ⟨H₀, le_max_left _ _, fun H hH => ?_⟩
  have hH_ge4 : 4 ≤ H := (le_max_left _ _).trans hH
  have hH_pos : 0 < H := by linarith
  have hH_fac : H₁ ≤ H / fac := (le_div_iff₀ hfac_pos).mpr (by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hH)])
  have hH_sε : 100 / sε ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  have hH_η : 400 / η ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  obtain ⟨X₁, hX₁_ge16, hX₁_ok⟩ := hprop1 (H / fac) hH_fac
  set X₀ : ℝ := max X₁ (max (200 * H / sε) (32 * H))
  refine ⟨X₀, le_trans hX₁_ge16 (le_max_left _ _), fun X hX => ?_⟩
  have hX_geX₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX_ge16 : 16 ≤ X := hX₁_ge16.trans hX_geX₁
  have hX_pos : 0 < X := by linarith
  have hX_sε : 200 * H / sε ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have h16H_le_X : 16 * H ≤ X := by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hX)]
  let f_add : ℝ → ℝ := fun x => ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n‖ ^ 2
  have hf_meas : Measurable f_add := by
    let a : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ) * χ n
    have h1 : Measurable (fun x : ℝ => ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n) := by
      let g_pair : ℕ × ℕ → ℂ := fun p => ∑ n ∈ Finset.Ioc p.1 p.2, a n
      exact measurable_of_countable g_pair |>.comp (Nat.measurable_floor.prodMk (Nat.measurable_floor.comp (measurable_id.add measurable_const)))
    exact (measurable_const.mul h1).norm.pow_const 2
  have hf_bd : ∀ x : ℝ, 0 ≤ x → f_add x ≤ 4 := fun x hx => by
    dsimp only [f_add]
    have ha1 : ∀ n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤ 1 := fun n => by
      rw [norm_mul]
      have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        by_cases h : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
      exact (mul_le_mul hμ (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
    have h1 : ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcard : ((Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊).card : ℝ) ≤ H + 1 := by
        rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
        linarith [Nat.floor_le (show 0 ≤ x + H by linarith), Nat.lt_floor_add_one x]
      have hsum : ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤ H + 1 :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ha1 n)).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hcard)
      calc (1 / H) * ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤ (1 / H) * (H + 1) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 2 := by rw [one_div, inv_mul_le_iff₀ hH_pos]; linarith
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2; linarith
  have hf_int : ∀ u v : ℝ, 0 ≤ u → u ≤ v → IntervalIntegrable f_add volume u v := fun u v hu huv => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    refine Integrable.mono' (integrableOn_const (C := (4 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      hf_meas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hf_bd x (by linarith [hx.1])
  let Xm : ℕ → ℝ := fun m => X + (m : ℝ) * (X / (M : ℝ))
  have hpart_int : ∫ x in Set.Icc X (2 * X), f_add x =
      ∑ m ∈ Finset.range M, ∫ x in Set.Icc (Xm m) (Xm (m + 1)), f_add x := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X)]
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f_add) (a := Xm) (n := M)
      (fun m _ => hf_int (Xm m) (Xm (m + 1)) (by dsimp only [Xm]; positivity)
        (by dsimp only [Xm]; push_cast; linarith [show 0 ≤ X / (M : ℝ) by positivity]))
    have h0 : Xm 0 = X := by dsimp only [Xm]; simp
    have hM_end : Xm M = 2 * X := by dsimp only [Xm]; field_simp [hM_pos.ne']; ring
    rw [h0, hM_end] at hsplit; rw [← hsplit]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_of_le (by dsimp only [Xm]; push_cast; linarith [show 0 ≤ X / (M : ℝ) by positivity]),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hblock_m : ∀ m ∈ Finset.range M, ∫ x in Set.Icc (Xm m) (Xm (m + 1)), f_add x ≤ (ε / (M : ℝ)) * X := fun m hm => by
    have hmM : m < M := Finset.mem_range.mp hm
    have hXm_lo : X ≤ Xm m := by dsimp only [Xm]; linarith [show 0 ≤ (m : ℝ) * (X / (M : ℝ)) by positivity]
    have hXm_step : Xm (m + 1) = Xm m + X / (M : ℝ) := by dsimp only [Xm]; push_cast; ring
    have hXm_hi : Xm m + X / (M : ℝ) ≤ 2 * X := by
      rw [← hXm_step]; dsimp only [Xm]
      have hle : ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
      have := mul_le_mul_of_nonneg_right hle (show 0 ≤ X / (M : ℝ) by positivity)
      linarith [show (M : ℝ) * (X / (M : ℝ)) = X by field_simp [hM_pos.ne']]
    rw [hXm_step]
    have hf_on : IntegrableOn f_add (Set.Icc (Xm m) (Xm m + X / (M : ℝ))) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [show 0 ≤ X / (M : ℝ) by positivity])).mp
        (hf_int (Xm m) (Xm m + X / (M : ℝ)) (by linarith) (by linarith [show 0 ≤ X / (M : ℝ) by positivity]))
    exact mr_parseval_single_block χ hε hsε_pos hsε_sq hM_ge1 hM40 hη_pos hη_le hη_le_sε rfl
      hK_ge1 hK_tail hH_ge4 hH_sε hH_η hX_ge16 hX_sε h16H_le_X hXm_lo hXm_hi hf_on
      (hX₁_ok X hX_geX₁) (hX₁_ok (2 * X) (by linarith)) htail_bd
  rw [hpart_int]
  calc (1 / X) * ∑ m ∈ Finset.range M, ∫ x in Set.Icc (Xm m) (Xm (m + 1)), f_add x
      ≤ (1 / X) * ∑ _m ∈ Finset.range M, ((ε / (M : ℝ)) * X) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hblock_m) (by positivity)
    _ = ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hX_pos.ne', hM_pos.ne']

/-- Non-vacuity witness for `T3D_MR_Parseval`. -/
example (hRH : RiemannHypothesis) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧
      ∀ H : ℝ, H₀ ≤ H →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            (1 / X) * ∫ x in Set.Icc X (2 * X),
              ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊,
                (ArithmeticFunction.moebius n : ℂ) * (1 : DirichletCharacter ℂ 1) n‖ ^ 2 ≤ 1 :=
  mr_short_interval_mu_chi hRH (1 : DirichletCharacter ℂ 1) 1 zero_lt_one

end HardGapBarrier1.ShellLowerBound
