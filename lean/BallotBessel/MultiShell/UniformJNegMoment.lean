/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HardGapBarrier1.S4_UniformHarperDisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `[1, 2]`-Uniform Hard-Gap Discrete Gonek–Hejhal Negative Moment (`UniformJNegMoment`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
shared analytic moment engine for `BallotBessel.MultiShell`:
- `hardgap_harper_J_neg_bound_uniform_Icc_one_two`:
  Using `HardGapBarrier1.harperLargeT_of_le`, `harperMasterConst_mono`, and Track-3B's
  `disc_harper_moment_bound`, proves the `[1, 2]`-uniform Hard-Gap discrete Gonek–Hejhal
  negative moment bound
  `J_neg k T₀ ≤ C_unif * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2)`
  uniformly across ALL `k ∈ [1, 2]` and `T₀ ≥ harperT0Min` (consumed downstream by BOTH
  `StackRO2Shattering` for macro-separated `697 O2` down to `L_T^{-1} exp(-C √L_2)` and
  `StackRLaplaceCancel` for Laplace-cancelled `Stack-R` down to `exp(C √L_2)`).
-/

set_option autoImplicit false

namespace BallotBessel.MultiShell

open scoped BigOperators Classical
open Finset Real Complex
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb

noncomputable section

/-- **`[1, 2]`-Uniform Hard-Gap Discrete Gonek–Hejhal Negative Moment Bound
(`hardgap_harper_J_neg_bound_uniform_Icc_one_two`):**
For every `δ_gap ∈ (0, 1/2]`, there exists a single constant `C_unif > 0` (uniform across ALL
`k ∈ [1, 2]` and ALL `T₀ ≥ harperT0Min`) such that under `RiemannHypothesis` and
`HardGap δ_gap T₀`:
`J_neg k T₀ ≤ C_unif * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2)`. -/
theorem hardgap_harper_J_neg_bound_uniform_Icc_one_two {δ_gap : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_unif : ℝ, 0 < C_unif ∧
      ∀ k ∈ Set.Icc (1 : ℝ) 2, ∀ T₀ : ℝ, harperT0Min ≤ T₀ →
        RiemannHypothesis → HardGap δ_gap T₀ →
        J_neg k T₀ ≤ C_unif * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) := by
  let hspec_d := Classical.choose_spec disc_harper_moment_bound
  let C_d : ℝ := Classical.choose disc_harper_moment_bound
  let T_d : ℝ := Classical.choose hspec_d
  obtain ⟨hCd, hTd100, hdisc⟩ := Classical.choose_spec hspec_d
  let hspec_r := Classical.choose_spec (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts).main
  let C_rvm : ℝ := Classical.choose (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts).main
  let T_rvm : ℝ := Classical.choose hspec_r
  have hRvM := Classical.choose_spec hspec_r
  obtain ⟨C_maj, hCmaj, hmaj⟩ := hardgap_prime_sum_majorant_simple_zero hδ0 hδ_half HarperComb.lambda_unit_pos
  set C_sl : ℝ := max 1 (C2 lambda_unit δ_gap)
  have hCsl1 : 1 ≤ C_sl := le_max_left _ _
  obtain ⟨T_thr, _, hL2_of⟩ := exists_HarperLargeT (k := (2 : ℝ)) (by norm_num) hCsl1 hCmaj
  have hlogT_thr_ge1 : 1 ≤ Real.log T_thr := by
    have hT_ee2 : Real.exp (Real.exp 2) ≤ T_thr := (hL2_of T_thr le_rfl).hT_ee2
    have h1 : Real.exp 1 < Real.exp (Real.exp 2) :=
      Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hT_ee2).le
  set C_mom_d2 : ℝ := C_d * (1 + 4 + 16 * Real.exp 2)
  set C_asymp2 : ℝ := 16 * harperMasterConst 2 C_sl C_maj * C_mom_d2
  set C_comp2 : ℝ := 16 *
    Real.exp (4 * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj)) *
    (|C_rvm| + 2) * Real.log T_thr
  have hHMC2 : 0 < harperMasterConst 2 C_sl C_maj := harperMasterConst_pos 2 C_sl C_maj
  refine ⟨max C_asymp2 C_comp2, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun k hk T₀ hT₀ hRH hHG => ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk.1
  have hk2 : k ≤ 2 := hk.2
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := lt_of_lt_of_le harperT0Min_gt_ee2 hT₀
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT_ee2
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans exp_two_le_exp_exp_two hT_ee2.le
  have hT_e1 : Real.exp 1 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by norm_num)) hT_e2
  have hTd_le : T_d ≤ T₀ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hT₀
  have hTrvm_le : T_rvm ≤ T₀ := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hT₀
  have hlogT_ge2 : 2 ≤ Real.log T₀ := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hT_e2
  have hlogT_half : Real.log T₀ / 2 ≤ Real.log (T₀ / (2 * Real.pi)) := by
    rw [Real.log_div hT_pos.ne' (by positivity)]
    have h2pi : Real.log (2 * Real.pi) ≤ 2.1 := by
      have h1 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      calc Real.log (2 * Real.pi) ≤ Real.log 8 := Real.log_le_log (by positivity) h1
        _ = 3 * Real.log 2 := by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
        _ ≤ 2.1 := by linarith [Real.log_two_lt_d9]
    have hlog_ge5 : 4.2 ≤ Real.log T₀ := by
      have h1 : Real.exp 2 ≤ Real.log T₀ := by
        rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hT_ee2.le
      have he2 : (7 : ℝ) ≤ Real.exp 2 := by
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (7 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    linarith
  set Z := (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset
  have hJ_eq : J_neg k T₀ = ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) := by
    unfold J_neg; exact finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₀ (2 * T₀))
  rw [hJ_eq]
  have hρ_prop : ∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ T₀ ≤ ρ.im ∧ ρ.im ≤ 2 * T₀ ∧
      Zeta23.zeroMult ρ = 1 ∧ deriv riemannZeta ρ ≠ 0 ∧
      riemannZeta ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I) = 0 := by
    intro ρ hρ
    have hmem := (Zeta23.zerosIn_finite T₀ (2 * T₀)).mem_toFinset.mp hρ
    have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hmem.1
    have hρeq : (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I = ρ := by apply Complex.ext <;> simp [hre]
    have hζ0 : riemannZeta ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I) = 0 := hρeq.symm ▸ hmem.1.1
    have hsimp := hHG.2.2.2.1 ρ.im (by linarith [hmem.2.1]) (by linarith [hmem.2.2]) hζ0
    rw [hρeq] at hsimp
    exact ⟨hre, hmem.2.1.le, hmem.2.2, hsimp.1, hsimp.2, hζ0⟩
  have hpoint_z : ∀ ρ ∈ Z, ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → 0 + lambda_unit / Real.log x ≤ 3 / 2 →
      (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) ≤
      Real.exp (2 * k * (-ccPrimeSum x (0 * Real.log x + lambda_unit) ρ.im +
        C_sl * (Real.log T₀ / Real.log x) + C_maj)) := by
    intro ρ hρ x hx2 hxT hβ32
    obtain ⟨hre, hlo, hhi, _, hζ'ne, hζ0⟩ := hρ_prop ρ hρ
    have hρeq : (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I = ρ := by apply Complex.ext <;> simp [hre]
    have h1 := hmaj hRH hHG hlo hhi hζ0 hx2 (hxT.trans hlo) (by linarith)
    rw [hρeq] at h1
    have hlt_pos : 0 < Real.log (ρ.im / (2 * Real.pi)) :=
      lt_of_lt_of_le (by linarith) (hlogT_half.trans (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right hlo (by positivity))))
    have hq_pos : 0 < Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖ :=
      div_pos hlt_pos (norm_pos_iff.mpr hζ'ne)
    rw [Real.rpow_def_of_pos hq_pos, mul_comm _ (2 * k)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity))
    rw [zero_mul, zero_add]
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogt := log_t_div_two_pi_le_log hT_ee2 hlo hhi
    have hslope : C2 lambda_unit δ_gap * (Real.log (ρ.im / (2 * Real.pi)) / Real.log x) ≤
        C_sl * (Real.log T₀ / Real.log x) :=
      mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right hlogt hlogx.le)
        (div_nonneg hlt_pos.le hlogx.le) (by linarith)
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have h2pow_le : (2 : ℝ) ^ (2 * k) ≤ 16 := by
    calc (2 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 16 := by norm_num
  have hsum_fac : ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
      (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) *
        ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨_, hlo, _, hmult, hζ'ne, _⟩ := hρ_prop ρ hρ
    rw [hmult, Nat.cast_one, one_mul]
    have hnorm_pos : 0 < ‖deriv riemannZeta ρ‖ := norm_pos_iff.mpr hζ'ne
    have hlt_ge : Real.log T₀ / 2 ≤ Real.log (ρ.im / (2 * Real.pi)) :=
      hlogT_half.trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hlo (by positivity)))
    have hlt_pos : 0 < Real.log (ρ.im / (2 * Real.pi)) := by linarith
    rw [Real.div_rpow hlt_pos.le hnorm_pos.le, div_eq_mul_inv]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) * (Real.log (ρ.im / (2 * Real.pi))) ^ (2 * k) := by
      have hratio : (Real.log T₀ / 2) ^ (2 * k) ≤ (Real.log (ρ.im / (2 * Real.pi))) ^ (2 * k) :=
        Real.rpow_le_rpow (by positivity) hlt_ge (by positivity)
      have hrew : (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) * (Real.log T₀ / 2) ^ (2 * k) = 1 := by
        rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by linarith)]
        have h2p : (2 : ℝ) ^ (2 * k) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hlp : (Real.log T₀) ^ (2 * k) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
        field_simp [h2p, hlp]
      calc (1 : ℝ) = (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) * (Real.log T₀ / 2) ^ (2 * k) := hrew.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)
    rw [← Real.rpow_neg hnorm_pos.le (2 * k)]
    calc ‖deriv riemannZeta ρ‖ ^ (-(2 * k))
        = 1 * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) := (one_mul _).symm
      _ ≤ _ * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnorm_pos.le _)
      _ = _ := by ring
  by_cases hbig : T_thr ≤ T₀
  · have hL : HarperLargeT k C_sl C_maj T₀ :=
      harperLargeT_of_le hk_pos hk2 hCsl1 (hL2_of T₀ hbig)
    let M := HarperMeasureModel.ofDiscrete hk_pos hL hRH hCd
      (fun X a hX hXlen hsm hrec => hdisc hRH X T₀ T₀ (2 * k) a hX hTd_le (by linarith) le_rfl (by positivity) hXlen hsm hrec)
    have hpt : ∀ ρ ∈ Z, (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) ≤
        harperMajorantTotal k C_sl C_maj T₀ 0 ρ.im :=
      fun ρ hρ => harper_pointwise_majorant hk_pos hCsl1 hL le_rfl (by norm_num) (hpoint_z ρ hρ)
    have hsum_maj : ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) ≤
        M.eval (harperMajorantTotal k C_sl C_maj T₀ 0) :=
      Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hpt ρ hρ) (Nat.cast_nonneg _)
    have hmast := harper_master_integral_bound hk_pos hCsl1 hL le_rfl (by norm_num) M
    rw [logScale_zero hT_e1] at hmast
    have hexp_comb : (Real.log T₀) ^ (-(2 * k)) * (Real.log T₀ * (Real.log T₀) ^ (k ^ 2)) =
        (Real.log T₀) ^ ((k - 1) ^ 2) := by
      have hpos : 0 < Real.log T₀ := by linarith
      calc (Real.log T₀) ^ (-(2 * k)) * (Real.log T₀ * (Real.log T₀) ^ (k ^ 2))
          = (Real.log T₀) ^ (-(2 * k)) * ((Real.log T₀) ^ (1 : ℝ) * (Real.log T₀) ^ (k ^ 2)) := by rw [Real.rpow_one]
        _ = (Real.log T₀) ^ (-(2 * k) + (1 + k ^ 2)) := by rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        _ = (Real.log T₀) ^ ((k - 1) ^ 2) := by congr 1; ring
    have hmom_le : C_d * (1 + 2 * k + (2 * k) ^ 2 * Real.exp ((2 * k) / 2)) ≤ C_mom_d2 := by
      dsimp only [C_mom_d2]
      refine mul_le_mul_of_nonneg_left ?_ hCd.le
      have hex : Real.exp ((2 * k) / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      have hsq : (2 * k) ^ 2 ≤ 16 := by nlinarith
      nlinarith [Real.exp_pos 2]
    have hconst_le : (2 : ℝ) ^ (2 * k) * harperMasterConst k C_sl C_maj *
        (C_d * (1 + 2 * k + (2 * k) ^ 2 * Real.exp ((2 * k) / 2))) ≤ C_asymp2 := by
      dsimp only [C_asymp2]
      have hhmc := harperMasterConst_mono hk_pos hk2 hCsl1 hCmaj
      have h1 : (2 : ℝ) ^ (2 * k) * harperMasterConst k C_sl C_maj ≤ 16 * harperMasterConst 2 C_sl C_maj :=
        mul_le_mul h2pow_le hhmc (harperMasterConst_pos k C_sl C_maj).le (by norm_num)
      exact mul_le_mul h1 hmom_le (by positivity) (by positivity)
    have hfin : ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤ C_asymp2 * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) := by
      calc ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k))
          ≤ (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) *
              (harperMasterConst k C_sl C_maj * (C_d * (1 + 2 * k + (2 * k) ^ 2 * Real.exp ((2 * k) / 2))) *
                (T₀ * Real.log T₀) * (Real.log T₀) ^ (k ^ 2)) :=
            hsum_fac.trans (mul_le_mul_of_nonneg_left (hsum_maj.trans hmast) (by positivity))
        _ = ((2 : ℝ) ^ (2 * k) * harperMasterConst k C_sl C_maj *
              (C_d * (1 + 2 * k + (2 * k) ^ 2 * Real.exp ((2 * k) / 2)))) * T₀ *
              ((Real.log T₀) ^ (-(2 * k)) * (Real.log T₀ * (Real.log T₀) ^ (k ^ 2))) := by ring
        _ = _ * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) := by rw [hexp_comb]
        _ ≤ C_asymp2 * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hT_pos.le) (by positivity)
    exact hfin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hT_pos.le) (by positivity))
  · push Not at hbig
    have h4T : (4 : ℝ) ≤ T₀ := (exp_exp_two_gt_four.trans hT_ee2).le
    have hβ4 : 0 + lambda_unit / Real.log 4 ≤ 3 / 2 := by linarith [lambda_unit_div_log_four_le_one]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    set E4 : ℝ := Real.exp (4 * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj))
    have hpt4 : ∀ ρ ∈ Z, (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) ≤ E4 := by
      intro ρ hρ
      refine (hpoint_z ρ hρ 4 (by norm_num) h4T hβ4).trans (Real.exp_le_exp.mpr ?_)
      have hcc := (abs_le.mp (abs_ccPrimeSum_le (x := 4) (lam := 0 * Real.log 4 + lambda_unit)
        (by norm_num) (by linarith) ρ.im)).1
      rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at hcc
      have hlogT_le : Real.log T₀ ≤ Real.log T_thr := Real.log_le_log hT_pos hbig.le
      have h1 : C_sl * (Real.log T₀ / Real.log 4) ≤ C_sl * (Real.log T_thr / Real.log 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogT_le hlog4_pos.le) (by linarith)
      have hinner_nn : 0 ≤ 92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj := by positivity
      calc 2 * k * (-ccPrimeSum 4 (0 * Real.log 4 + lambda_unit) ρ.im + C_sl * (Real.log T₀ / Real.log 4) + C_maj)
          ≤ 2 * k * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 4 * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj) :=
            mul_le_mul_of_nonneg_right (by linarith) hinner_nn
    have hN_eq : ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) = (Zeta23.Ncount T₀ (2 * T₀) : ℝ) := by
      unfold Zeta23.Ncount
      rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₀ (2 * T₀)), Nat.cast_sum]
    have hN_le : (Zeta23.Ncount T₀ (2 * T₀) : ℝ) ≤ (|C_rvm| + 2) * T₀ * Real.log T₀ := by
      have h2 := (abs_le.mp (hRvM T₀ hTrvm_le)).2
      rw [Zeta23.zetaZeroConfig_N] at h2
      have hell_le : Zeta23.ell1 T₀ ≤ 2 * Real.log T₀ := by
        unfold Zeta23.ell1 Zeta23.l
        have hl1 := Real.log_le_log (by positivity)
          (div_le_self hT_pos.le (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi))
        linarith [Real.log_two_lt_d9]
      have hell_nn : 0 ≤ Zeta23.ell1 T₀ := by
        unfold Zeta23.ell1 Zeta23.l
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hmain : T₀ / (2 * Real.pi) * Zeta23.ell1 T₀ ≤ T₀ * Real.log T₀ := by
        have h1 : T₀ / (2 * Real.pi) ≤ T₀ / 2 :=
          div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith [Real.pi_gt_three])
        have h2' := mul_le_mul h1 hell_le hell_nn (by positivity)
        linarith only [h2']
      have hlogT_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith [Real.add_one_le_exp (2 : ℝ)])
      have hT1 : (1 : ℝ) ≤ T₀ := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hT_e2
      have hc2 : C_rvm * Real.log T₀ ≤ |C_rvm| * T₀ * Real.log T₀ := by
        have h1' := mul_le_mul_of_nonneg_right (le_abs_self C_rvm) hlogT_nn
        have h2' : |C_rvm| ≤ |C_rvm| * T₀ := by
          have := mul_le_mul_of_nonneg_left hT1 (abs_nonneg C_rvm); rwa [mul_one] at this
        exact h1'.trans (mul_le_mul_of_nonneg_right h2' hlogT_nn)
      have hTlog_nn : 0 ≤ T₀ * Real.log T₀ := mul_nonneg hT_pos.le hlogT_nn
      linarith only [h2, hmain, hc2, hTlog_nn]
    have hlog_pow : (Real.log T₀) ^ (-(2 * k)) * Real.log T₀ ≤
        Real.log T_thr * (Real.log T₀) ^ ((k - 1) ^ 2) := by
      have hpos : 0 < Real.log T₀ := by linarith
      have hlogT_le : Real.log T₀ ≤ Real.log T_thr := Real.log_le_log hT_pos hbig.le
      have h1 : (Real.log T₀) ^ (-(2 * k)) * Real.log T₀ ≤ Real.log T₀ := by
        have hle1 : (Real.log T₀) ^ (-(2 * k)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        nlinarith
      have hge1 : 1 ≤ (Real.log T₀) ^ ((k - 1) ^ 2) :=
        Real.one_le_rpow (by linarith) (sq_nonneg _)
      calc (Real.log T₀) ^ (-(2 * k)) * Real.log T₀ ≤ Real.log T₀ := h1
        _ ≤ Real.log T_thr := hlogT_le
        _ ≤ Real.log T_thr * (Real.log T₀) ^ ((k - 1) ^ 2) := by nlinarith
    have hsum_E4 : ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) ≤
        E4 * ((|C_rvm| + 2) * T₀ * Real.log T₀) := by
      calc _ ≤ ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * E4 :=
            Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hpt4 ρ hρ) (Nat.cast_nonneg _)
        _ = E4 * (Zeta23.Ncount T₀ (2 * T₀) : ℝ) := by rw [← Finset.sum_mul, mul_comm, hN_eq]
        _ ≤ E4 * ((|C_rvm| + 2) * T₀ * Real.log T₀) := mul_le_mul_of_nonneg_left hN_le (Real.exp_pos _).le
    have hfin : ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤ C_comp2 * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) := by
      calc ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k))
          ≤ (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) * (E4 * ((|C_rvm| + 2) * T₀ * Real.log T₀)) :=
            hsum_fac.trans (mul_le_mul_of_nonneg_left hsum_E4 (by positivity))
        _ = (2 : ℝ) ^ (2 * k) * E4 * (|C_rvm| + 2) * T₀ * ((Real.log T₀) ^ (-(2 * k)) * Real.log T₀) := by ring
        _ ≤ 16 * E4 * (|C_rvm| + 2) * T₀ * (Real.log T_thr * (Real.log T₀) ^ ((k - 1) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2pow_le (Real.exp_pos _).le) (by positivity)) hT_pos.le)
              hlog_pow (by positivity) (by positivity)
        _ = C_comp2 * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) := by dsimp only [C_comp2, E4]; ring
    exact hfin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hT_pos.le) (by positivity))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `[1, 2]`-uniform Hard-Gap `J_neg` bound instantiates cleanly at `δ_gap = 1/4`. -/
example :
    ∃ C_unif : ℝ, 0 < C_unif ∧
      ∀ k ∈ Set.Icc (1 : ℝ) 2, ∀ T₀ : ℝ, harperT0Min ≤ T₀ →
        RiemannHypothesis → HardGap (1 / 4) T₀ →
        J_neg k T₀ ≤ C_unif * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) :=
  hardgap_harper_J_neg_bound_uniform_Icc_one_two (by norm_num) (by norm_num)

end BallotBessel.MultiShell
