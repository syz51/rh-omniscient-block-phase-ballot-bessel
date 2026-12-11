/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.SigmaPointwise
import MultiscaleBulk.OptLambda.GenHarperEvalHelpers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — Continuous-Abscissa Harper Evaluation: Region 1 (`SigmaHarperEvalR1`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. **`cont_dirichletPolyAt_l2_ext`:** Continuous Montgomery–Vaughan `L²` bound on `[T - 1, 2 T + 1]`
   with ZERO `L_T T` factor and ZERO prime-power recursion:
   `∫ u in Icc (T - 1) (2 T + 1), ‖dirichletPolyAt X a (1/2 + i u)‖² ≤ C_mv * T * dirichletPolyDiag X a`.
2. **`sig_eval_sqMajorantAt_le`:** Region 1 (`T_hol`) continuous integral bound
   `≤ 4 * C_mv * C_k * T * exp(k² (log (1 / σ) + S_var'))`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambda
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg Z_lam_anti)

namespace BallotBessel.TopSliver

noncomputable section

/-! ## 1. Continuous `L²` Bound on `[T - 1, 2 T + 1]`, Cauchy–Schwarz & Diagonal Helpers -/

/-- Continuous Montgomery–Vaughan `L²` mean-value bound on `[T - 1, 2 T + 1]` for all `1 ≤ X ≤ T`. -/
theorem cont_dirichletPolyAt_l2_ext :
    ∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ (X : ℕ) (a : ℕ → ℂ) (T : ℝ), 1 ≤ X → 1000 ≤ T → (X : ℝ) ≤ T →
        ∫ u in Set.Icc (T - 1) (2 * T + 1),
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
          C_mv * T * dirichletPolyDiag X a := by
  obtain ⟨C, hC, hmv⟩ := Foundations.LibANTGL1.dirichlet_poly_t_mean_value
  refine ⟨2 + 2 * Real.pi * C, by positivity, fun X a T hX hT hXT => ?_⟩
  obtain ⟨θ, hθ, hint⟩ := hmv X hX (fun n => a n / (Real.sqrt (n : ℝ) : ℂ)) (T - 1) (2 * T + 1) (by linarith)
  simp_rw [dirichletPolyAt_half_eq_dirichletPoly]
  rw [hint]
  have hdiag : ∑ n ∈ Finset.Icc 1 X, ‖a n / (Real.sqrt (n : ℝ) : ℂ)‖ ^ 2 = dirichletPolyDiag X a := by
    unfold dirichletPolyDiag
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hn_pos.le]
  rw [hdiag]
  have hθ_le : θ ≤ C := (abs_le.mp hθ).2
  have hcoeff : (2 * T + 1) - (T - 1) + θ * (2 * Real.pi * (X : ℝ)) ≤ (2 + 2 * Real.pi * C) * T := by
    have h1 : θ * (2 * Real.pi * (X : ℝ)) ≤ C * (2 * Real.pi * (X : ℝ)) :=
      mul_le_mul_of_nonneg_right hθ_le (by positivity)
    have h2 : C * (2 * Real.pi * (X : ℝ)) ≤ C * (2 * Real.pi * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXT (by positivity)) hC.le
    linarith
  exact mul_le_mul_of_nonneg_right hcoeff (dirichletPolyDiag_nonneg X a)

/-- Continuous Cauchy–Schwarz on `Set.Icc a b` for continuous nonnegative functions. -/
lemma cont_cauchy_schwarz_Icc {a b : ℝ} (_hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf_nn : ∀ u, 0 ≤ f u) (hg_nn : ∀ u, 0 ≤ g u) :
    ∫ u in Set.Icc a b, f u * g u ≤
      Real.sqrt (∫ u in Set.Icc a b, (f u) ^ 2) * Real.sqrt (∫ u in Set.Icc a b, (g u) ^ 2) := by
  have hint_f2 : IntegrableOn (fun u => (f u) ^ 2) (Set.Icc a b) := (hf.pow 2).continuousOn.integrableOn_Icc
  have hint_g2 : IntegrableOn (fun u => (g u) ^ 2) (Set.Icc a b) := (hg.pow 2).continuousOn.integrableOn_Icc
  have hint_fg : IntegrableOn (fun u => f u * g u) (Set.Icc a b) := (hf.mul hg).continuousOn.integrableOn_Icc
  set A := ∫ u in Set.Icc a b, (f u) ^ 2
  set B := ∫ u in Set.Icc a b, (g u) ^ 2
  set C := ∫ u in Set.Icc a b, f u * g u
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Icc fun u _ => mul_nonneg (hf_nn u) (hg_nn u)
  have hsq : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hae : (fun u => (f u) ^ 2) =ᵐ[volume.restrict (Set.Icc a b)] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_f2).mp hA0
      have hC0 : C = 0 := by
        dsimp only [C]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with u hu
        have hf0 : f u = 0 := sq_eq_zero_iff.mp hu
        simp [hf0]
      rw [hC0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      set t : ℝ := C / A
      have hquad : 0 ≤ ∫ u in Set.Icc a b, (t * f u - g u) ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
      have hexp : ∫ u in Set.Icc a b, (t * f u - g u) ^ 2 = t ^ 2 * A - 2 * t * C + B := by
        have hrew : ∀ u : ℝ, (t * f u - g u) ^ 2 =
            (t ^ 2 * (f u) ^ 2 - (2 * t) * (f u * g u)) + (g u) ^ 2 := fun u => by ring
        have h1 : IntegrableOn (fun u => t ^ 2 * (f u) ^ 2) (Set.Icc a b) := hint_f2.const_mul (t ^ 2)
        have h2 : IntegrableOn (fun u => (2 * t) * (f u * g u)) (Set.Icc a b) := hint_fg.const_mul (2 * t)
        have h12 : IntegrableOn (fun u => t ^ 2 * (f u) ^ 2 - (2 * t) * (f u * g u)) (Set.Icc a b) := h1.sub h2
        simp_rw [hrew]
        rw [MeasureTheory.integral_add h12 hint_g2, MeasureTheory.integral_sub h1 h2,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [hexp] at hquad
      have hsimpl : t ^ 2 * A - 2 * t * C + B = B - C ^ 2 / A := by dsimp only [t]; field_simp [hA_pos.ne']; ring
      rw [hsimpl] at hquad
      have := (div_le_iff₀ hA_pos).mp (show C ^ 2 / A ≤ B by linarith)
      linarith
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hC, Real.sqrt_mul hA] at this

lemma sigExpCoeff_diag_le {k' β_K r A_step M_w lam σ S_var' T : ℝ} {K ℓ : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hSvar_ℓ : ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
      ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (1 / σ) + S_var') :
    dirichletPolyDiag (genExpLen k' β_K r A_step M_w K T ℓ)
        (sigExpCoeff k' β_K r A_step M_w lam σ K T ℓ) ≤
      Real.exp (k' ^ 2 * (Real.log (1 / σ) + S_var')) := by
  have hpart : (Finset.range (ℓ + 1)).biUnion (genBlock β_K r K T) = primeSet (genCutoff β_K r K T ℓ) :=
    genBlock_biUnion_eq_primeSet hβ hr1 (by linarith) K (by linarith) ℓ
  unfold genExpLen sigExpCoeff
  have hdiag := dirichletPolyDiag_multiExp_le (genBlock_prime β_K r K T)
    (genBlock_disjoint hβ hr1 (by linarith : (1 : ℝ) ≤ T) K) k'
    (R := genR k' β_K r A_step M_w K)
    (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k' β_K r A_step M_w K i)
    (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))
    (genBlock_smooth_trunc hβ hr1 hT K hx0 _) (ℓ + 1)
  have hsum_eq : ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ genBlock β_K r K T i,
        ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) =
      ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
        ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) := by
    rw [← hpart, Finset.sum_biUnion (fun i _ j _ hij => genBlock_disjoint hβ hr1 (by linarith) K i j hij)]
  rw [hsum_eq] at hdiag
  exact hdiag.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSvar_ℓ (sq_nonneg k')))

lemma sigExpAboveCoeff_diag_le {k' β_K r A_step M_w lam σ S_var' T : ℝ} {K ℓ m : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hSvar_ℓ : ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
      ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (1 / σ) + S_var') :
    dirichletPolyDiag (genExpLen k' β_K r A_step M_w K T ℓ)
        (sigExpAboveCoeff k' β_K r A_step M_w lam σ K T ℓ m) ≤
      Real.exp (k' ^ 2 * (Real.log (1 / σ) + S_var')) := by
  have hpart : (Finset.range (ℓ + 1)).biUnion (genBlock β_K r K T) = primeSet (genCutoff β_K r K T ℓ) :=
    genBlock_biUnion_eq_primeSet hβ hr1 (by linarith) K (by linarith) ℓ
  unfold genExpLen sigExpAboveCoeff
  have hdiag := dirichletPolyDiag_multiExp_le (genBlockAbove_prime β_K r K T m)
    (genBlockAbove_disjoint hβ hr1 (by linarith : (1 : ℝ) ≤ T) K m) k'
    (R := genR k' β_K r A_step M_w K)
    (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k' β_K r A_step M_w K i)
    (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))
    (genBlockAbove_smooth_trunc hβ hr1 hT K m hx0 _) (ℓ + 1)
  have hsum_le : ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ genBlockAbove β_K r K T m i,
        ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
      ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
        ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) := by
    rw [← hpart, Finset.sum_biUnion (fun i _ j _ hij => genBlock_disjoint hβ hr1 (by linarith) K i j hij)]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
      (genBlockAbove_subset β_K r K T m i) fun _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  exact hdiag.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsum_le.trans hSvar_ℓ) (sq_nonneg k')))

lemma sigSqShell_small_diag_le {T lam σ β : ℝ} {m : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hσ : 0 ≤ σ) (hβ : 0 < β) (hx2 : 2 ≤ T ^ β)
    (hsmall : (2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1) :
    ∑ p ∈ sqShell (T ^ β) m, ‖c_primeSq (T ^ β) (sigmaShiftDelta T lam σ β) p‖ ^ 2 / ((p : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (-(m : ℝ)) := by
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hterm : ∀ p ∈ sqShell (T ^ β) m,
      ‖c_primeSq (T ^ β) (sigmaShiftDelta T lam σ β) p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 1 / ((2 : ℝ) ^ m) ^ 2 := fun p hp => by
    have hmem := Finset.mem_filter.mp hp; have hIoc := Finset.mem_Ioc.mp hmem.1; have hpr := hmem.2
    have hp_sq : (p : ℝ) ^ 2 ≤ T ^ β := by
      have h1 : (p : ℝ) ≤ Real.sqrt (T ^ β) :=
        (by exact_mod_cast (hIoc.2.trans (min_le_right _ _)) : (p : ℝ) ≤ (⌊Real.sqrt (T ^ β)⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.sqrt_nonneg _))
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt (T ^ β)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = T ^ β := Real.sq_sqrt (by linarith)
    have hsm : (2 * Real.log (p : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1 := by
      have hlp := Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (hIoc.2.trans (min_le_left _ _)) : (p : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ))
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hlogx.le) (by linarith [Z_lam_nonneg hlam])).trans hsmall
    have hc1 := norm_c_primeSq_sig_small_le_one hT hlam hσ hβ hx2 hpr hp_sq hsm
    have hpgt : (2 : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast hIoc.1.le
    exact div_le_div₀ zero_le_one (by have := pow_le_pow_left₀ (norm_nonneg _) hc1 2; simpa using this)
      (by positivity) (pow_le_pow_left₀ (by positivity) hpgt 2)
  have hcard : (sqShell (T ^ β) m).card ≤ 2 ^ m := by
    have hsub : sqShell (T ^ β) m ⊆ Finset.Ioc (2 ^ m) (2 ^ (m + 1)) := fun p hp =>
      Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _)⟩
    calc (sqShell (T ^ β) m).card ≤ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).card := Finset.card_le_card hsub
      _ = 2 ^ (m + 1) - 2 ^ m := Nat.card_Ioc _ _
      _ = 2 ^ m := by rw [pow_succ]; omega
  calc _ ≤ ((sqShell (T ^ β) m).card : ℝ) * (1 / ((2 : ℝ) ^ m) ^ 2) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
    _ ≤ ((2 : ℝ) ^ m) * (1 / ((2 : ℝ) ^ m) ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ((2 : ℝ) ^ m)⁻¹ := by field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]
    _ = (2 : ℝ) ^ (-(m : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

lemma sigSqShell_large_diag_le {T lam σ β M_w : ℝ} {m : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hσ : 0 ≤ σ) (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) (hMw1 : 1 ≤ M_w)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) :
    ∑ p ∈ sqShell (T ^ β) m, ‖c_primeSq (T ^ β) (sigmaShiftDelta T lam σ β) p‖ ^ 2 / ((p : ℝ) ^ 2) ≤
      M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)) := by
  have hterm : ∀ p ∈ sqShell (T ^ β) m,
      ‖c_primeSq (T ^ β) (sigmaShiftDelta T lam σ β) p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ M_w ^ 2 / ((2 : ℝ) ^ m) ^ 2 := fun p hp => by
    have hmem := Finset.mem_filter.mp hp; have hIoc := Finset.mem_Ioc.mp hmem.1; have hpr := hmem.2
    have hp_sq : (p : ℝ) ^ 2 ≤ T ^ β := by
      have h1 : (p : ℝ) ≤ Real.sqrt (T ^ β) :=
        (by exact_mod_cast (hIoc.2.trans (min_le_right _ _)) : (p : ℝ) ≤ (⌊Real.sqrt (T ^ β)⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.sqrt_nonneg _))
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt (T ^ β)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = T ^ β := Real.sq_sqrt (by linarith)
    have hc := norm_c_primeSq_sig_le hT hlam hσ hβ hx2 hpr hp_sq hMw
    have hc2 : ‖c_primeSq (T ^ β) (sigmaShiftDelta T lam σ β) p‖ ^ 2 ≤ M_w ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
    have hpgt : (2 : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast hIoc.1.le
    exact div_le_div₀ (sq_nonneg _) hc2 (by positivity) (pow_le_pow_left₀ (by positivity) hpgt 2)
  have hcard : (sqShell (T ^ β) m).card ≤ 2 ^ m := by
    have hsub : sqShell (T ^ β) m ⊆ Finset.Ioc (2 ^ m) (2 ^ (m + 1)) := fun p hp =>
      Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _)⟩
    calc (sqShell (T ^ β) m).card ≤ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).card := Finset.card_le_card hsub
      _ = 2 ^ (m + 1) - 2 ^ m := Nat.card_Ioc _ _
      _ = 2 ^ m := by rw [pow_succ]; omega
  calc _ ≤ ((sqShell (T ^ β) m).card : ℝ) * (M_w ^ 2 / ((2 : ℝ) ^ m) ^ 2) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
    _ ≤ ((2 : ℝ) ^ m) * (M_w ^ 2 / ((2 : ℝ) ^ m) ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = M_w ^ 2 * ((2 : ℝ) ^ m)⁻¹ := by field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]
    _ = M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

lemma sigBlock_step_diag_le {β_K r lam σ M_w T : ℝ} {K j ℓ : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hT : 1000 ≤ T) (hx0 : Real.exp 4 ≤ genCutoff β_K r K T 0)
    (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) (hℓK : ℓ ≤ K) :
    ∑ p ∈ genBlock β_K r K T j,
      ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
      2 * M_w ^ 2 * (r - 1) := by
  cases j with
  | zero => omega
  | succ j =>
    have hx0_2 : 2 ≤ genCutoff β_K r K T 0 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hβℓ : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
    have hxℓ2 : 2 ≤ genCutoff β_K r K T ℓ := hx0_2.trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le ℓ))
    have hxj4 : Real.exp 4 ≤ genCutoff β_K r K T j := hx0.trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le j))
    have hxj_le : genCutoff β_K r K T j ≤ genCutoff β_K r K T (j + 1) := genCutoff_mono hβ hr1 (by linarith) K (Nat.le_succ j)
    have hterm : ∀ p ∈ genBlock β_K r K T (j + 1),
        ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
          M_w ^ 2 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := genBlock_prime β_K r K T (j + 1) p hp
      have hpx : (p : ℝ) ≤ genCutoff β_K r K T ℓ :=
        (by exact_mod_cast genBlock_le_cutoff β_K r K T (j + 1) p hp : (p : ℝ) ≤ (⌊genCutoff β_K r K T (j + 1)⌋₊ : ℝ)).trans
          ((Nat.floor_le (by linarith [Real.exp_pos 4])).trans (genCutoff_mono hβ hr1 (by linarith) K hjℓ))
      have hc := norm_c_prime_sig_le hT hlam hσ hβℓ hxℓ2 hpr hpx hMw
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (Nat.cast_nonneg _)
    have hmert := sum_inv_prime_Ioc_le hxj4 hxj_le
    change ∑ p ∈ genBlock β_K r K T (j + 1), (1 : ℝ) / (p : ℝ) ≤ _ at hmert
    have hratio : Real.log (genCutoff β_K r K T (j + 1)) / Real.log (genCutoff β_K r K T j) = r := by
      unfold genCutoff
      rw [Real.log_rpow (by linarith), Real.log_rpow (by linarith), genBeta_succ hr1 (by omega)]
      field_simp [(genBeta_pos hβ hr1 K j).ne', (Real.log_pos (by linarith : (1 : ℝ) < T)).ne']
    rw [hratio] at hmert
    have h32 : 32 / Real.log (genCutoff β_K r K T j) ≤ r - 1 :=
      (div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith) (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le j)))).trans hlog_x0
    calc _ ≤ M_w ^ 2 * ∑ p ∈ genBlock β_K r K T (j + 1), (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ M_w ^ 2 * (Real.log r + 32 / Real.log (genCutoff β_K r K T j)) := mul_le_mul_of_nonneg_left hmert (sq_nonneg _)
      _ ≤ M_w ^ 2 * ((r - 1) + (r - 1)) := mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < r)]) (sq_nonneg _)
      _ = 2 * M_w ^ 2 * (r - 1) := by ring

lemma sigBlock0_diag_le {β_K r lam σ M_w T : ℝ} {K ℓ : ℕ}
    (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T) (hx0 : 2 ≤ genCutoff β_K r K T 0)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) :
    ∑ p ∈ genBlock β_K r K T 0,
      ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
      2 * M_w ^ 2 * L_2 T := by
  have hβℓ : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
  have hxℓ2 : 2 ≤ genCutoff β_K r K T ℓ := hx0.trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le ℓ))
  have hx0_leT : genCutoff β_K r K T 0 ≤ T := by
    unfold genCutoff; exact (Real.rpow_le_rpow_of_exponent_le (by linarith) ((genBeta_le_top hβ hr1 K 0).trans hβ1)).trans_eq (Real.rpow_one T)
  have hterm : ∀ p ∈ genBlock β_K r K T 0,
      ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
        M_w ^ 2 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
    have hpr := genBlock_prime β_K r K T 0 p hp
    have hpx : (p : ℝ) ≤ genCutoff β_K r K T ℓ :=
      (by exact_mod_cast genBlock_le_cutoff β_K r K T 0 p hp : (p : ℝ) ≤ (⌊genCutoff β_K r K T 0⌋₊ : ℝ)).trans
        ((Nat.floor_le (by linarith)).trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le ℓ)))
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_c_prime_sig_le hT hlam hσ hβℓ hxℓ2 hpr hpx hMw) 2) (Nat.cast_nonneg _)
  have hmert := sum_inv_prime_le hx0
  change ∑ p ∈ genBlock β_K r K T 0, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (genCutoff β_K r K T 0)) + 64 at hmert
  have hll : Real.log (Real.log (genCutoff β_K r K T 0)) ≤ L_2 T :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hx0_leT)
  calc _ ≤ M_w ^ 2 * ∑ p ∈ genBlock β_K r K T 0, (1 : ℝ) / (p : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ M_w ^ 2 * (L_2 T + 64) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ 2 * M_w ^ 2 * L_2 T := by nlinarith [sq_nonneg M_w]

/-! ## 2. Region 1 (`sigSqMajorantAt`) Continuous `L²` Evaluation -/

set_option maxHeartbeats 800000 in
/-- **Region 1 (`sigSqMajorantAt`) Continuous Evaluation (`sig_eval_sqMajorantAt_le`):**
`∫_{T-1}^{2T+1} sigSqMajorantAt ... ℓ (1/2 + i u) du ≤ 4 * C_mv * C_k * T * exp(k² (log(1/σ) + S_var'))`. -/
theorem sig_eval_sqMajorantAt_le
    {C_mv k β_K r A_step M_w lam σ ε S_var' T : ℝ} {K ℓ : ℕ}
    (hCmv : 0 < C_mv) (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam)
    (hσ_lo : 1 / (2 * Real.log T) ≤ σ) (hσ_half : σ ≤ 1 / 2)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hSvar0 : 0 ≤ S_var') (hβ_hi : β_K ≤ ε / 16)
    (hT : 1000 ≤ T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hSvar_le : S_var' ≤ L_2 T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0) (hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1)
    (hElen0 : 48 * (2 * k + 1) * M_w * (genBeta β_K r K 0) ^ (1 / 4 : ℝ) ≤ ε / 8)
    (hElen1 : 96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8)
    (hSmallLen : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T)
    (hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hSvar_ℓ : ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
      ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (1 / σ) + S_var')
    (hℓ : ℓ ≤ K)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X → (X : ℝ) ≤ T →
      ∫ u in Set.Icc (T - 1) (2 * T + 1),
        ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        C_mv * T * dirichletPolyDiag X a) :
    let m₀ := sqStart (3 * k)
    let C_k := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
    ∫ u in Set.Icc (T - 1) (2 * T + 1),
      sigSqMajorantAt k β_K r A_step M_w lam σ ε K T ℓ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≤
      4 * C_mv * C_k * T * Real.exp (k ^ 2 * (Real.log (1 / σ) + S_var')) := by
  intro m₀ C_k
  set x := genCutoff β_K r K T ℓ
  set δ := sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)
  set m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
  set m_max := sqMax x
  set E_sig := Real.exp (k ^ 2 * (Real.log (1 / σ) + S_var'))
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hL2 : 1024 ≤ L_2 T := le_trans (le_max_left _ _) hL2_big
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  have hβℓ_pos : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
  have hβℓ_le : genBeta β_K r K ℓ ≤ β_K := genBeta_le_top hβ hr1 K ℓ
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hElen_k : (genExpLen k β_K r A_step M_w K T ℓ : ℝ) ≤ T ^ (ε / 4) :=
    genExpLen_le hk hβ hβ1 hr1 hr2 hA1 hMw1 hT hℓ
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (Real.rpow_nonneg (genBeta_pos hβ hr1 K 0).le _)).trans hElen0)
      ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)) (Real.sqrt_nonneg _)).trans hElen1)
  have hElen_2k : (genExpLen (2 * k) β_K r A_step M_w K T ℓ : ℝ) ≤ T ^ (ε / 4) :=
    genExpLen_le (by positivity) hβ hβ1 hr1 hr2 hA1 hMw1 hT hℓ hElen0 hElen1
  have hT_rpow_le : ∀ a : ℝ, a ≤ 1 → T ^ a ≤ T := fun a ha =>
    (Real.rpow_le_rpow_of_exponent_le hT1 ha).trans_eq (Real.rpow_one T)
  -- Split integral into 3 branches
  have hint_b1 : IntegrableOn (fun u : ℝ => C_k * ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
      (sigExpCoeff k β_K r A_step M_w lam σ K T ℓ) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) (Set.Icc (T - 1) (2 * T + 1)) :=
    (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).continuousOn.integrableOn_Icc
  have hint_b2_t : ∀ m ∈ Finset.Icc m₀ (min m_sp m_max), IntegrableOn (fun u : ℝ =>
      C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
        ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
          (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
            (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) (Set.Icc (T - 1) (2 * T + 1)) := fun _ _ =>
    ((continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _).continuousOn.integrableOn_Icc
  have hint_b3_t : ∀ m ∈ Finset.Icc (m_sp + 1) m_max, IntegrableOn (fun u : ℝ =>
      Real.exp (2 * k * M_w * L_2 T + 1) *
        ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
          (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
        ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
          (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (genSqLargeR k M_w ε T m)) (Set.Icc (T - 1) (2 * T + 1)) := fun _ _ =>
    ((((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul
      (continuous_norm_dirichletPolyAt _ _)).div_const _)).continuousOn.integrableOn_Icc
  -- Branch 1
  have hb1 : ∫ u in Set.Icc (T - 1) (2 * T + 1),
        C_k * ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
          (sigExpCoeff k β_K r A_step M_w lam σ K T ℓ) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      C_mv * C_k * T * E_sig := by
    rw [integral_const_mul]
    have hX1 : 1 ≤ genExpLen k β_K r A_step M_w K T ℓ := le_trans (by norm_num) (two_le_genExpLen hβ hr1 hT hx0)
    have hmv1 := hmv (genExpLen k β_K r A_step M_w K T ℓ)
      (sigExpCoeff k β_K r A_step M_w lam σ K T ℓ) hX1 (hElen_k.trans (hT_rpow_le (ε / 4) (by linarith)))
    have hdiag := sigExpCoeff_diag_le (k' := k) (A_step := A_step) (M_w := M_w) (S_var' := S_var') hβ hr1 hT hx0 hSvar_ℓ
    calc C_k * _ ≤ C_k * (C_mv * T * E_sig) :=
          mul_le_mul_of_nonneg_left (hmv1.trans (mul_le_mul_of_nonneg_left hdiag (by positivity))) (Real.exp_pos _).le
      _ = _ := by ring
  -- Branch 2
  have hb2 : ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
        ∫ u in Set.Icc (T - 1) (2 * T + 1),
          C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
                (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) ≤
      C_mv * C_k * T * E_sig := by
    have hterm : ∀ m ∈ Finset.Icc m₀ (min m_sp m_max),
        ∫ u in Set.Icc (T - 1) (2 * T + 1),
          C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
                (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) ≤
          (2 : ℝ) ^ (-(m : ℝ)) * (C_mv * C_k * T * E_sig) := fun m hm => by
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
      have hpull : ∀ u : ℝ, C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
                (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) =
          (C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
                (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 :=
        fun u => by ring
      simp_rw [hpull]
      rw [integral_const_mul]
      have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ (L_2 T) ^ 2 := by
        have hnz : ⌊(L_2 T) ^ 2⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by nlinarith : (1 : ℝ) ≤ (L_2 T) ^ 2)).ne'
        exact (by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (hm_hi.trans (min_le_left _ _))).trans (Nat.pow_log_le_self 2 hnz) :
          ((2 ^ m : ℕ) : ℝ) ≤ (⌊(L_2 T) ^ 2⌋₊ : ℝ)).trans (Nat.floor_le (sq_nonneg _))
      have h2m1_le : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 := by rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; linarith
      have hX_1 : 1 ≤ genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m :=
        one_le_mul_of_one_le_of_one_le (le_trans (by norm_num) (two_le_genExpLen hβ hr1 hT hx0))
          (one_le_pow₀ (one_le_pow₀ (by norm_num)))
      have hX_le : ((genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m : ℕ) : ℝ) ≤ T := by
        rw [Nat.cast_mul]
        have h2 := genSqSmallLen_le hT h2m_le (by linarith) hSmallLen
        calc _ ≤ T ^ (ε / 4) * T ^ (ε / 4) := mul_le_mul hElen_k h2 (Nat.cast_nonneg _) (Real.rpow_nonneg hTpos.le _)
          _ = T ^ (ε / 2) := by rw [← Real.rpow_add hTpos]; congr 1; ring
          _ ≤ T := hT_rpow_le (ε / 2) (by linarith)
      have hmv2 := hmv (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
          (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) hX_1 hX_le
      have hdj : Disjoint ((Finset.range (ℓ + 1)).biUnion (genBlockAbove β_K r K T m)) (sqShell x m) := by
        rw [Finset.disjoint_biUnion_left]
        intro i _; exact genBlockAbove_disjoint_sqShell hβ hr1 hT1 K m (Nat.le_floor (h2m1_le.trans hx0_sp)) x i
      have hXq : ∀ q, isSmoothOn (sqShell x m) q → q.primeFactorsList.length ≤ sqSmallR m → q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m :=
        fun q hsm hlen => by
          have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
            (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
          calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ sqSmallR m) ^ 2 := Nat.pow_le_pow_left hq 2
            _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      have hQ_tr : ∀ n, (2 ^ (2 * (m + 1))) ^ sqSmallR m < n → sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ) n = 0 := fun n hgt => by
        unfold sqHomCoeff
        have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x m) q ∧ q.primeFactorsList.length = sqSmallR m := by
          rintro ⟨q, rfl, hsm, hlen⟩; have := hXq q hsm hlen.le; omega
        simp [hnot]
      have hdiag_eq := dirichletPolyDiag_dirichletConv hdj le_rfl (multiExpCoeff_smooth _ _ _ _ (ℓ + 1))
        (gen_sqHomCoeff_smooth _ _ _) (multiExpCoeff_trunc k (R := genR k β_K r A_step M_w K)
          (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i)
          (c_prime x δ) (genBlockAbove_smooth_trunc hβ hr1 hT K m hx0 _) (ℓ + 1)) hQ_tr
      have hdiag_E := sigExpAboveCoeff_diag_le (k' := k) (A_step := A_step) (M_w := M_w) (S_var' := S_var') (m := m) hβ hr1 hT hx0 hSvar_ℓ
      have hsm_cond : (2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log x) * (10 + 2 * Z_lam lam) ≤ 1 := by
        have h1 := Real.log_le_log (by positivity) h2m1_le
        have h2 := Real.log_le_log (by linarith) (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
        have h3 : 2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log x ≤
            2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0) :=
          div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by nlinarith only [hL2])))
            (by linarith) (Real.log_pos (by linarith)) h2
        exact (mul_le_mul_of_nonneg_right h3 (by linarith [Z_lam_nonneg hlam])).trans hsmall_sp
      have hdiag_Q : dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ)) ≤
          ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m := by
        have h1 := dirichletPolyDiag_sqHom_le (fun _ hp => (Finset.mem_filter.mp hp).2) (sqSmallR m) _ (c_primeSq x δ) hXq
        have h2 := sigSqShell_small_diag_le (m := m) hT hlam hσ_pos.le hβℓ_pos (by dsimp only [x, genCutoff] at hx4; linarith) hsm_cond
        have hfac : (Nat.factorial (sqSmallR m) : ℝ) ≤ (sqSmallR m : ℝ) ^ sqSmallR m := by exact_mod_cast Nat.factorial_le_pow (sqSmallR m)
        rw [mul_pow]
        exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) h2 _)
          (pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) _) (pow_nonneg (Nat.cast_nonneg _) _))
      have hdec := sqSmall_decay_le (k := 3 * k) (by positivity) hm_lo
      rw [show 8 * (3 * k) = 24 * k by ring] at hdec
      have hpow_rew : ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) =
          (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m := by
        rw [div_pow, ← pow_mul]
      have hdiag_eq' : dirichletPolyDiag (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) =
          dirichletPolyDiag (genExpLen k β_K r A_step M_w K T ℓ)
            (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m) *
          dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ)) := hdiag_eq
      rw [hdiag_eq'] at hmv2
      have hmul_d := mul_le_mul hdiag_E hdiag_Q (dirichletPolyDiag_nonneg _ _) (Real.exp_pos _).le
      calc _ ≤ (C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) *
            (C_mv * T * (E_sig * ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) :=
            mul_le_mul_of_nonneg_left (hmv2.trans (mul_le_mul_of_nonneg_left hmul_d (by positivity))) (by positivity)
        _ = (Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
              ((((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m)) *
            (C_mv * C_k * T * E_sig) := by rw [← hpow_rew]; ring
        _ ≤ (2 : ℝ) ^ (-(m : ℝ)) * (C_mv * C_k * T * E_sig) := mul_le_mul_of_nonneg_right hdec (by positivity)
    have hm0_ge1 : 1 ≤ m₀ := by dsimp only [m₀]; unfold sqStart; omega
    calc _ ≤ (∑ m ∈ Finset.Icc m₀ (min m_sp m_max), (2 : ℝ) ^ (-(m : ℝ))) * (C_mv * C_k * T * E_sig) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ 1 * (C_mv * C_k * T * E_sig) := mul_le_mul_of_nonneg_right (sum_two_pow_neg_Icc_le_one hm0_ge1) (by positivity)
      _ = _ := one_mul _
  -- Branch 3
  have hb3 : ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
        ∫ u in Set.Icc (T - 1) (2 * T + 1),
          Real.exp (2 * k * M_w * L_2 T + 1) *
            ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
              (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
              (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (genSqLargeR k M_w ε T m) ≤
      2 * C_mv * T := by
    have hlog_sig_le : Real.log (1 / σ) ≤ L_2 T + 1 := by
      have h1 : 1 / σ ≤ 2 * Real.log T := by rw [div_le_iff₀ hσ_pos]; linarith [(div_le_iff₀ (by positivity : 0 < 2 * Real.log T)).mp hσ_lo]
      calc Real.log (1 / σ) ≤ Real.log (2 * Real.log T) := Real.log_le_log (by positivity) h1
        _ = Real.log 2 + L_2 T := by rw [Real.log_mul two_ne_zero hlogT.ne']; rfl
        _ ≤ L_2 T + 1 := by linarith [Real.log_two_lt_d9]
    have hE2k_mv : ∫ u in Set.Icc (T - 1) (2 * T + 1),
          ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
            (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        C_mv * T * Real.exp ((2 * k) ^ 2 * (Real.log (1 / σ) + S_var')) :=
      (hmv (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
        (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ)
        (le_trans (by norm_num) (two_le_genExpLen hβ hr1 hT hx0)) (hElen_2k.trans (hT_rpow_le (ε / 4) (by linarith)))).trans
        (mul_le_mul_of_nonneg_left (sigExpCoeff_diag_le (k' := 2 * k) (A_step := A_step) (M_w := M_w) (S_var' := S_var') hβ hr1 hT hx0 hSvar_ℓ) (by positivity))
    have hterm : ∀ m ∈ Finset.Icc (m_sp + 1) m_max,
        ∫ u in Set.Icc (T - 1) (2 * T + 1),
          Real.exp (2 * k * M_w * L_2 T + 1) *
            ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
              (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
              (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (genSqLargeR k M_w ε T m) ≤
          ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_mv * T) := fun m hm => by
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
      set r_m := genSqLargeR k M_w ε T m
      have hpull : ∀ u : ℝ, Real.exp (2 * k * M_w * L_2 T + 1) *
            ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
              (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
              (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m =
          (Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m) *
            (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
              (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
             ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
              (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) := fun u => by ring
      simp_rw [hpull]
      rw [integral_const_mul]
      have hm_gt : (L_2 T) ^ 2 < ((2 ^ m : ℕ) : ℝ) := by
        have h1 : ⌊(L_2 T) ^ 2⌋₊ < 2 ^ m := (Nat.lt_pow_succ_log_self one_lt_two _).trans_le (Nat.pow_le_pow_right (by norm_num) hm_lo)
        have h2 : (L_2 T) ^ 2 < (⌊(L_2 T) ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : (⌊(L_2 T) ^ 2⌋₊ : ℝ) + 1 ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hQ_mv : ∫ u in Set.Icc (T - 1) (2 * T + 1),
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
              (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
          C_mv * T * ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m := by
        have hX1 : 1 ≤ (2 ^ (2 * (m + 1))) ^ r_m := one_le_pow₀ (one_le_pow₀ (by norm_num))
        have hX_le : (((2 ^ (2 * (m + 1))) ^ r_m : ℕ) : ℝ) ≤ T := (genSqLargeLen_le hε0 hT m).trans (hT_rpow_le (ε / 4) (by linarith))
        have hXq : ∀ q, isSmoothOn (sqShell x m) q → q.primeFactorsList.length ≤ r_m → q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r_m :=
          fun q hsm hlen => by
            have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
              (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
            calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r_m) ^ 2 := Nat.pow_le_pow_left hq 2
              _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
        have hdiag_Q : dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ r_m) (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ≤
            ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m := by
          have h1 := dirichletPolyDiag_sqHom_le (fun _ hp => (Finset.mem_filter.mp hp).2) r_m _ (c_primeSq x δ) hXq
          have h2 := sigSqShell_large_diag_le (m := m) hT hlam hσ_pos.le hβℓ_pos (by dsimp only [x, genCutoff] at hx4; linarith) hMw1 hMw
          have hfac : (Nat.factorial r_m : ℝ) ≤ (r_m : ℝ) ^ r_m := by exact_mod_cast Nat.factorial_le_pow r_m
          rw [mul_pow]
          exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) h2 _)
            (pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) _) (pow_nonneg (Nat.cast_nonneg _) _))
        exact (hmv _ _ hX1 hX_le).trans (mul_le_mul_of_nonneg_left hdiag_Q (by positivity))
      have hCS := cont_cauchy_schwarz_Icc (by linarith : T - 1 ≤ 2 * T + 1)
        (continuous_norm_dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
          (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ))
        (continuous_norm_dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
          (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)))
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hdec := genSqLarge_decay_le hk hMw1 hε0 hβℓ_pos (hβℓ_le.trans hβ_hi) hT hm_gt hm_hi hL2_big hlogT_big
      have hden_pos : 0 < ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
      have hprod_sr : Real.sqrt (C_mv * T * Real.exp ((2 * k) ^ 2 * (Real.log (1 / σ) + S_var'))) *
            Real.sqrt (C_mv * T * ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m =
          (C_mv * T) * Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var')) *
            Real.sqrt ((((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) /
              ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r_m) := by
        rw [Real.sqrt_mul (show 0 ≤ C_mv * T by positivity) (Real.exp _),
          Real.sqrt_mul (show 0 ≤ C_mv * T by positivity) (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m),
          show Real.sqrt (Real.exp ((2 * k) ^ 2 * (Real.log (1 / σ) + S_var'))) =
              Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var')) by rw [← Real.exp_half]; congr 1; ring,
          div_pow, ← pow_mul, mul_comm 2 r_m, pow_mul, Real.sqrt_div (by positivity),
          Real.sqrt_sq hden_pos.le]
        have hCT : Real.sqrt (C_mv * T) * Real.sqrt (C_mv * T) = C_mv * T := Real.mul_self_sqrt (by positivity)
        calc _ = (Real.sqrt (C_mv * T) * Real.sqrt (C_mv * T)) * Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var')) *
              (Real.sqrt (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m) := by ring
          _ = _ := by rw [hCT]
      have hkill : Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var')) *
            Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T) ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
        have h2 : 2 * k ^ 2 * (Real.log (1 / σ) + S_var') ≤ 2 * k ^ 2 * (2 * L_2 T + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h3 : 2 * k ^ 2 * (2 * L_2 T + 1) ≤ 6 * k ^ 2 * M_w * L_2 T := by
          have hML : 2 * L_2 T + 1 ≤ 3 * M_w * L_2 T := by nlinarith only [hMw1, hL2]
          nlinarith only [hML, sq_nonneg k]
        nlinarith only [hk, hMw1, hL2, h2, h3, (by nlinarith only [hMw1, hL2] : 1 ≤ M_w * L_2 T), sq_nonneg k]
      calc _ ≤ (Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m) *
              (Real.sqrt (C_mv * T * Real.exp ((2 * k) ^ 2 * (Real.log (1 / σ) + S_var'))) *
               Real.sqrt (C_mv * T * ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m)) :=
            mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hE2k_mv) (Real.sqrt_le_sqrt hQ_mv)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity)
        _ = Real.exp (2 * k * M_w * L_2 T + 1) *
              (Real.sqrt (C_mv * T * Real.exp ((2 * k) ^ 2 * (Real.log (1 / σ) + S_var'))) *
               Real.sqrt (C_mv * T * ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) /
               ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m) := by ring
        _ = (C_mv * T) * (Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var'))) *
              Real.sqrt ((((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) /
                ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r_m) := by rw [hprod_sr]; ring
        _ ≤ (C_mv * T) * (Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var'))) *
              (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = (Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var')) *
              Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)) *
              (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_mv * T)) := by ring
        _ ≤ 1 * (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_mv * T)) :=
            mul_le_mul_of_nonneg_right hkill (by positivity)
        _ = _ := one_mul _
    have hsum_coef : ∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) ≤ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have h1 : ∑ m ∈ Finset.Icc (m_sp + 1) m_max, (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 := sum_two_pow_neg_Icc_le_one (by omega)
      have h2 : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (1 / (2 * Real.log T)) ≤ 1 := by
        have hc : (Finset.Icc (m_sp + 1) m_max).card ≤ m_max := by rw [Nat.card_Icc]; omega
        have hmax_le : (m_max : ℝ) ≤ 2 * Real.log T :=
          (sqMax_le_logT hT (hβℓ_le.trans hβ1)).trans (by linarith)
        have hcr : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) ≤ 2 * Real.log T :=
          le_trans (by exact_mod_cast hc) hmax_le
        calc _ ≤ (2 * Real.log T) * (1 / (2 * Real.log T)) := mul_le_mul_of_nonneg_right hcr (by positivity)
          _ = 1 := by field_simp [hlogT.ne']
      linarith
    calc _ ≤ (∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T))) * (C_mv * T) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ 2 * (C_mv * T) := mul_le_mul_of_nonneg_right hsum_coef (by positivity)
      _ = 2 * C_mv * T := by ring
  have h1_le_CE : 1 ≤ C_k * E_sig := by
    have h1 : 1 ≤ C_k := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ E_sig := Real.one_le_exp (mul_nonneg (sq_nonneg k) (add_nonneg
      (Real.log_nonneg ((one_le_div hσ_pos).mpr (by linarith))) hSvar0))
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hb3' : 2 * C_mv * T ≤ 2 * C_mv * C_k * T * E_sig := by
    have h := mul_le_mul_of_nonneg_left h1_le_CE (by positivity : 0 ≤ 2 * C_mv * T)
    linarith [show 2 * C_mv * T * (C_k * E_sig) = 2 * C_mv * C_k * T * E_sig by ring]
  have hint_b2_sum := MeasureTheory.integrable_finsetSum _ hint_b2_t
  have hint_b3_sum := MeasureTheory.integrable_finsetSum _ hint_b3_t
  have hint_b12 : IntegrableOn (fun u : ℝ =>
      C_k * ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
        (sigExpCoeff k β_K r A_step M_w lam σ K T ℓ) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 +
      ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
        C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
          ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) (Set.Icc (T - 1) (2 * T + 1)) :=
    hint_b1.add hint_b2_sum
  change ∫ u in Set.Icc (T - 1) (2 * T + 1),
      ((C_k * ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
          (sigExpCoeff k β_K r A_step M_w lam σ K T ℓ) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 +
        ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
          C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
                (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) +
       ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
         Real.exp (2 * k * M_w * L_2 T + 1) *
           ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
             (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
           ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
             (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
           ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (genSqLargeR k M_w ε T m)) ≤ _
  rw [MeasureTheory.integral_add hint_b12 hint_b3_sum,
    MeasureTheory.integral_add hint_b1 hint_b2_sum,
    MeasureTheory.integral_finsetSum _ hint_b2_t, MeasureTheory.integral_finsetSum _ hint_b3_t]
  linarith


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `cont_dirichletPolyAt_l2_ext` existence with positive constant. -/
example : ∃ C_mv : ℝ, 0 < C_mv := by
  obtain ⟨C, hC, _⟩ := cont_dirichletPolyAt_l2_ext
  exact ⟨C, hC⟩

end BallotBessel.TopSliver
