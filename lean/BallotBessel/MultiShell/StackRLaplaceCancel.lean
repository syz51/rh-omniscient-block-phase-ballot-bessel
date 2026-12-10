/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.MultiShell.UniformJNegMoment
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laplace-Cancelled `Stack-R` Projection to `exp(C √L_2)` (`StackRLaplaceCancel`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
formalization of the Laplace-cancelled `Stack-R` projection breaking the BRW wall `exp(2 √(L_2 L_3))`
all the way down to `exp(C √L_2)` under vanishing cancellation error `S = o(1)` (`companion-result` Thm. 3(3)),
wired end-to-end to `hardgap_harper_J_neg_bound_uniform_Icc_one_two` (`UniformJNegMoment`):
- **`stackr_laplace_cancelled_exp_sqrt_L2`:** proves exact `‖L_b‖²` cancellation in the `Stack-R`
  Rayleigh projection quotient and applies uniform `[1, 2]`-Harper negative-moment Hölder at
  `p = 1 + C_sr / (2 √L_2)` to bound `(1 / T₀) ∑_{ρ ∈ B} ‖(ζ'(ρ))⁻¹ + S(ρ)‖² < ε` whenever
  `|B| ≤ T₀ * exp(-C_sr √L_2)` and `(1 / T₀) ∑_{ρ ∈ B} ‖S(ρ)‖² < ε / 4`.
-/

set_option autoImplicit false

namespace BallotBessel.MultiShell

open scoped BigOperators Classical
open Finset Real Complex
open HardGapBarrier1
open HardGapBarrier1.HarperComb

noncomputable section

/-- **Laplace-Cancelled `Stack-R` Projection Breaking the BRW Wall to `exp(C √L_2)` under `S = o(1)`
(`stackr_laplace_cancelled_exp_sqrt_L2`, `companion-result` Thm. 3(3)):**
1. **Exact Laplace Factor Cancellation:** whenever `⟨D, C_b⟩ = conj(L_b) * (inv_zp + S_b)` and
   `‖C_b‖² = ‖L_b‖² * ν_b` (`L_b ≠ 0`, `ν_b > 0`), the Rayleigh projection quotient cancels `‖L_b‖²`
   identically: `‖⟨D, C_b⟩‖² / ‖C_b‖² = ‖inv_zp + S_b‖² / ν_b ≤ (2 / ν_b) (‖inv_zp‖² + ‖S_b‖²)`;
2. **Breaking BRW Down to `exp(C √L_2)`:** wired directly to
   `hardgap_harper_J_neg_bound_uniform_Icc_one_two` (`UniformJNegMoment`): for every
   `δ_gap ∈ (0, 1/2]` and `ε > 0`, there exist `C_sr > 0` and `T_star ≥ harperT0Min` such that
   under `RiemannHypothesis` and `HardGap δ_gap T₀` (`T₀ ≥ T_star`), for ANY finite cut-zero
   subset `B ⊆ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset` of size `|B| ≤ T₀ * exp(-C_sr √L_2)`
   (separation `Δ_M ≥ exp(C_sr √L_2)`) and vanishing cancellation error
   `(1 / T₀) * ∑ ρ ∈ B, ‖S ρ‖² < ε / 4`:
   `(1 / T₀) * ∑ ρ ∈ B, ‖(deriv riemannZeta ρ)⁻¹ + S ρ‖² < ε`. -/
theorem stackr_laplace_cancelled_exp_sqrt_L2 {δ_gap ε : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hε : 0 < ε) :
    (∀ (L_b inv_zp S_b : ℂ) (ν_b : ℝ), L_b ≠ 0 → 0 < ν_b →
      ‖starRingEnd ℂ L_b * (inv_zp + S_b)‖ ^ 2 / (‖L_b‖ ^ 2 * ν_b) = ‖inv_zp + S_b‖ ^ 2 / ν_b ∧
      ‖inv_zp + S_b‖ ^ 2 / ν_b ≤ (2 / ν_b) * (‖inv_zp‖ ^ 2 + ‖S_b‖ ^ 2)) ∧
    (∃ C_sr T_star : ℝ, 0 < C_sr ∧ harperT0Min ≤ T_star ∧
      ∀ {T₀ : ℝ}, T_star ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        ∀ (B : Finset ℂ) (S : ℂ → ℂ),
          B ⊆ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset →
          (B.card : ℝ) ≤ T₀ * Real.exp (-C_sr * Real.sqrt (Real.log (Real.log T₀))) →
          (1 / T₀) * ∑ ρ ∈ B, ‖S ρ‖ ^ 2 < ε / 4 →
          (1 / T₀) * ∑ ρ ∈ B, ‖(deriv riemannZeta ρ)⁻¹ + S ρ‖ ^ 2 < ε) := by
  refine ⟨fun L_b inv_zp S_b ν_b hL hν => ?_, ?_⟩
  · have hL_pos : 0 < ‖L_b‖ := norm_pos_iff.mpr hL
    have hcancel : ‖starRingEnd ℂ L_b * (inv_zp + S_b)‖ ^ 2 / (‖L_b‖ ^ 2 * ν_b) = ‖inv_zp + S_b‖ ^ 2 / ν_b := by
      rw [norm_mul, Complex.norm_conj, mul_pow]; field_simp [hL_pos.ne', hν.ne']
    have htri : ‖inv_zp + S_b‖ ^ 2 ≤ 2 * (‖inv_zp‖ ^ 2 + ‖S_b‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le inv_zp S_b) 2
      nlinarith [sq_nonneg (‖inv_zp‖ - ‖S_b‖)]
    exact ⟨hcancel, by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right htri hν.le⟩
  · obtain ⟨C_unif, hC_unif, hJ_unif⟩ := hardgap_harper_J_neg_bound_uniform_Icc_one_two hδ0 hδ_half
    set M_c : ℝ := max 1 C_unif
    have hMc1 : 1 ≤ M_c := le_max_left _ _
    set A_log : ℝ := max 1 (Real.log (8 * M_c / ε))
    set C_sr : ℝ := Real.sqrt (8 * A_log)
    have hCsr_pos : 0 < C_sr := Real.sqrt_pos.mpr (by positivity)
    have hCsr_sq : C_sr ^ 2 = 8 * A_log := Real.sq_sqrt (by positivity)
    set L2_min : ℝ := max 4 (C_sr ^ 2 / 4)
    set T_star : ℝ := max harperT0Min (Real.exp (Real.exp L2_min))
    refine ⟨C_sr, T_star, hCsr_pos, le_max_left _ _, fun {T₀} hT₀ hRH hHG B S hBsub hBcard hSerr => ?_⟩
    have hT_har : harperT0Min ≤ T₀ := (le_max_left _ _).trans hT₀
    have hT_exp : Real.exp (Real.exp L2_min) ≤ T₀ := (le_max_right _ _).trans hT₀
    have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos _) hT_exp
    set L₂ : ℝ := Real.log (Real.log T₀)
    have hL2_ge : L2_min ≤ L₂ := by
      have h1 : Real.exp L2_min ≤ Real.log T₀ := by
        rw [← Real.log_exp (Real.exp L2_min)]; exact Real.log_le_log (Real.exp_pos _) hT_exp
      rw [← Real.log_exp L2_min]; exact Real.log_le_log (Real.exp_pos _) h1
    have hL2_pos : 0 < L₂ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hL2_ge)
    have hlogT_pos : 0 < Real.log T₀ := lt_of_lt_of_le (Real.exp_pos 4) (by
      rw [← Real.log_exp (Real.exp 4)]
      exact Real.log_le_log (Real.exp_pos _) ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))).trans hT_exp))
    have hsplit : (1 / T₀) * ∑ ρ ∈ B, ‖(deriv riemannZeta ρ)⁻¹ + S ρ‖ ^ 2 ≤
        2 * ((1 / T₀) * ∑ ρ ∈ B, ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) +
        2 * ((1 / T₀) * ∑ ρ ∈ B, ‖S ρ‖ ^ 2) := by
      have hpt : ∀ ρ ∈ B, ‖(deriv riemannZeta ρ)⁻¹ + S ρ‖ ^ 2 ≤
          2 * ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ) + 2 * ‖S ρ‖ ^ 2 := fun ρ _ => by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (deriv riemannZeta ρ)⁻¹ (S ρ)) 2
        have hinv : ‖(deriv riemannZeta ρ)⁻¹‖ ^ 2 = ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ) := by
          rw [norm_inv, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg _)]; norm_num
        nlinarith [sq_nonneg (‖(deriv riemannZeta ρ)⁻¹‖ - ‖S ρ‖), hinv]
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / T₀)
      linarith
    set η : ℝ := C_sr / (2 * Real.sqrt L₂)
    set p : ℝ := 1 + η
    have hη_pos : 0 < η := by positivity
    have hη_le1 : η ≤ 1 := by
      dsimp only [η]; rw [div_le_one (by positivity)]
      have hsq : C_sr ^ 2 ≤ (2 * Real.sqrt L₂) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hL2_pos.le]; linarith [le_max_right (4 : ℝ) (C_sr ^ 2 / 4)]
      nlinarith [Real.sqrt_nonneg L₂]
    have hp_gt1 : 1 < p := by dsimp only [p]; linarith
    have hp_le2 : p ≤ 2 := by dsimp only [p]; linarith
    have hp_pos : 0 < p := by linarith
    have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp_gt1
    have h1q : 1 / Real.conjExponent p = 1 - 1 / p := by
      have := hpq.inv_add_inv_eq_one; simp only [one_div]; linarith
    have hhold := Real.inner_le_Lp_mul_Lq B (fun ρ => ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)) (fun _ => (1 : ℝ)) hpq
    simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hhold
    rw [h1q] at hhold
    have hJ_sub : ∑ ρ ∈ B, |‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)| ^ p ≤ J_neg p T₀ := by
      have hrew : ∀ ρ ∈ B, |‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)| ^ p = ‖deriv riemannZeta ρ‖ ^ (-(2 * p)) := fun ρ _ => by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      rw [Finset.sum_congr rfl hrew]; unfold J_neg
      rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₀ (2 * T₀))]
      exact Finset.sum_le_sum_of_subset_of_nonneg hBsub fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
    have hJ_tot : (1 / T₀) * ∑ ρ ∈ B, |‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)| ^ p ≤
        M_c * (Real.log T₀) ^ ((p - 1) ^ 2) := by
      have h1 : ∑ ρ ∈ B, |‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)| ^ p ≤
          M_c * T₀ * (Real.log T₀) ^ ((p - 1) ^ 2) :=
        hJ_sub.trans ((hJ_unif p ⟨hp_gt1.le, hp_le2⟩ T₀ hT_har hRH hHG).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) C_unif) hT_pos.le) (by positivity)))
      calc (1 / T₀) * _ ≤ (1 / T₀) * (M_c * T₀ * (Real.log T₀) ^ ((p - 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = M_c * (Real.log T₀) ^ ((p - 1) ^ 2) := by field_simp [hT_pos.ne']
    have hcard_div : (B.card : ℝ) / T₀ ≤ Real.exp (-C_sr * Real.sqrt L₂) :=
      (div_le_iff₀ hT_pos).mpr (by linarith)
    have h1mp_nn : 0 ≤ 1 - 1 / p := by
      have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp_gt1.le; linarith
    have hscale : (1 / T₀) * ((∑ ρ ∈ B, |‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)| ^ p) ^ (1 / p) *
          (B.card : ℝ) ^ (1 - 1 / p)) =
        ((B.card : ℝ) / T₀) ^ (1 - 1 / p) *
          ((1 / T₀) * ∑ ρ ∈ B, |‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)| ^ p) ^ (1 / p) := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hT_pos.le,
        Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
        one_div, Real.inv_rpow hT_pos.le]
      have hTsplit : T₀⁻¹ = (T₀ ^ (1 - 1 / p))⁻¹ * (T₀ ^ (1 / p))⁻¹ := by
        rw [← mul_inv, ← Real.rpow_add hT_pos, show (1 - 1 / p) + 1 / p = 1 by ring, Real.rpow_one]
      rw [hTsplit]; ring
    have hJ_lt : (1 / T₀) * ∑ ρ ∈ B, ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ) < ε / 4 := by
      have hMc_pow : M_c ^ (1 / p) ≤ M_c := by
        calc M_c ^ (1 / p) ≤ M_c ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hMc1 ((div_le_one hp_pos).mpr hp_gt1.le)
          _ = M_c := Real.rpow_one _
      have hexp_comb : -((p - 1) / p) * (C_sr * Real.sqrt L₂) + (p - 1) ^ 2 / p * L₂ ≤ -(C_sr ^ 2 / 8) := by
        have hp1 : p - 1 = η := by dsimp only [p]; ring
        rw [hp1]
        have hη_sq : η ^ 2 * L₂ = C_sr ^ 2 / 4 := by
          dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt hL2_pos.le]; field_simp [hL2_pos.ne']; ring
        have hη_lin : η * (C_sr * Real.sqrt L₂) = C_sr ^ 2 / 2 := by
          dsimp only [η]; field_simp [(Real.sqrt_pos.mpr hL2_pos).ne']
        have hnum : -(η / p) * (C_sr * Real.sqrt L₂) + η ^ 2 / p * L₂ = -(C_sr ^ 2 / (4 * p)) := by
          have : -(η / p) * (C_sr * Real.sqrt L₂) + η ^ 2 / p * L₂ =
              (-(η * (C_sr * Real.sqrt L₂)) + η ^ 2 * L₂) / p := by ring
          rw [this, hη_lin, hη_sq]; field_simp [hp_pos.ne']; ring
        rw [hnum]
        linarith [div_le_div_of_nonneg_left (sq_nonneg C_sr) (by positivity : 0 < 4 * p) (by linarith : 4 * p ≤ 8)]
      have hfin_lt : M_c * Real.exp (-(C_sr ^ 2 / 8)) < ε / 4 := by
        rw [hCsr_sq, show -(8 * A_log / 8) = -A_log by ring]
        have hle_exp : Real.exp (-A_log) ≤ ε / (8 * M_c) := by
          rw [Real.exp_neg]
          have hexp_ge : 8 * M_c / ε ≤ Real.exp A_log := by
            rw [← Real.exp_log (by positivity : 0 < 8 * M_c / ε)]
            exact Real.exp_le_exp.mpr (le_max_right _ _)
          calc (Real.exp A_log)⁻¹ ≤ (8 * M_c / ε)⁻¹ := inv_anti₀ (by positivity) hexp_ge
            _ = ε / (8 * M_c) := by field_simp [hε.ne', (by linarith : M_c ≠ 0)]
        calc M_c * Real.exp (-A_log) ≤ M_c * (ε / (8 * M_c)) := mul_le_mul_of_nonneg_left hle_exp (by linarith)
          _ = ε / 8 := by field_simp [(by linarith : M_c ≠ 0)]
          _ < ε / 4 := by linarith
      calc (1 / T₀) * ∑ ρ ∈ B, ‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)
          ≤ ((B.card : ℝ) / T₀) ^ (1 - 1 / p) *
              ((1 / T₀) * ∑ ρ ∈ B, |‖deriv riemannZeta ρ‖ ^ (-2 : ℝ)| ^ p) ^ (1 / p) := by
            rw [← hscale]; exact mul_le_mul_of_nonneg_left hhold (by positivity)
        _ ≤ (Real.exp (-C_sr * Real.sqrt L₂)) ^ (1 - 1 / p) *
              (M_c * (Real.log T₀) ^ ((p - 1) ^ 2)) ^ (1 / p) :=
            mul_le_mul (Real.rpow_le_rpow (by positivity) hcard_div h1mp_nn)
              (Real.rpow_le_rpow (by positivity) hJ_tot (by positivity)) (by positivity) (by positivity)
        _ = M_c ^ (1 / p) * Real.exp (-((p - 1) / p) * (C_sr * Real.sqrt L₂) + (p - 1) ^ 2 / p * L₂) := by
            rw [Real.mul_rpow (by linarith) (by positivity), ← Real.exp_mul,
              ← Real.rpow_mul hlogT_pos.le, Real.rpow_def_of_pos hlogT_pos, mul_left_comm, ← Real.exp_add]
            congr 2; dsimp only [L₂]; field_simp [hp_pos.ne']
        _ ≤ M_c * Real.exp (-(C_sr ^ 2 / 8)) :=
            mul_le_mul hMc_pow (Real.exp_le_exp.mpr hexp_comb) (Real.exp_pos _).le (by linarith)
        _ < ε / 4 := hfin_lt
    linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `stackr_laplace_cancelled_exp_sqrt_L2` instantiates at `δ_gap = 1/4, ε = 1/6`. -/
example :
    ∃ C_sr T_star : ℝ, 0 < C_sr ∧ harperT0Min ≤ T_star ∧
      ∀ {T₀ : ℝ}, T_star ≤ T₀ → RiemannHypothesis → HardGap (1 / 4) T₀ →
        ∀ (B : Finset ℂ) (S : ℂ → ℂ),
          B ⊆ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset →
          (B.card : ℝ) ≤ T₀ * Real.exp (-C_sr * Real.sqrt (Real.log (Real.log T₀))) →
          (1 / T₀) * ∑ ρ ∈ B, ‖S ρ‖ ^ 2 < (1 / 6) / 4 →
          (1 / T₀) * ∑ ρ ∈ B, ‖(deriv riemannZeta ρ)⁻¹ + S ρ‖ ^ 2 < 1 / 6 :=
  (stackr_laplace_cancelled_exp_sqrt_L2 (by norm_num) (by norm_num) (by norm_num)).2

end BallotBessel.MultiShell
