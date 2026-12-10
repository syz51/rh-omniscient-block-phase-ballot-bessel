/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth `ω`-Averaging Kernel `K_FL` & Fixed-Grid Schur Summation (`FixedGridFLKernel`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
Fourier–Laplace kernel engine for Part 2 of `BallotBessel.MultiShell` (`companion-result` Thm. 3(2)):
1. **Smooth `C²` Normalized Bump `phiFL` & Kernel `kernelFL`
   (`fourier_laplace_kernel_decay_bound`):**
   Proves `∫_{1/2}^1 φ_FL = 1`, `kernelFL ω_R 0 0 = 1`, uniform Laplace bound
   `‖kernelFL ω_R α Δ‖ ≤ exp(-(ω_R α / 2))`, and genuine twice integration-by-parts decay
   `‖kernelFL ω_R α Δ‖ ≤ 241 * exp(-(ω_R α / 2)) / (1 + (ω_R Δ)²)` for ALL `ω_R > 0, α ≥ 0, Δ ∈ ℝ`.
2. **Fixed-Grid Cross-Cut Schur Summation (`fixed_grid_schur_offdiag_bound`):**
   Proves `∑ b₂ ∈ B, (1 + (ω_R Δ_M (b₁ - b₂))²)^{-1} ≤ 1 + 4 / (ω_R Δ_M)²` for every finite
   integer grid `B`, crushing cross-cut coupling whenever `Δ_M ≫ ω_R^{-1}`.
-/

set_option autoImplicit false

namespace BallotBessel.MultiShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Set

noncomputable section

/-- Smooth `C²` normalized bump on `[1/2, 1]`: `φ_FL(s) = 60 (2s - 1)² (2 - 2s)²`. -/
def phiFL (s : ℝ) : ℝ :=
  60 * (2 * s - 1) ^ 2 * (2 - 2 * s) ^ 2

private def phiFL' (s : ℝ) : ℝ :=
  240 * (2 * s - 1) * (2 - 2 * s) * (3 - 4 * s)

private def phiFL'' (s : ℝ) : ℝ :=
  480 * (1 - 6 * (2 * s - 1) + 6 * (2 * s - 1) ^ 2)

/-- Smooth `ω`-averaging Fourier–Laplace kernel
`K_FL(ω_R, α, Δ) = ∫_{1/2}^1 φ_FL(s) exp(s ω_R (-α + i Δ)) ds`. -/
def kernelFL (ω_R α Δ : ℝ) : ℂ :=
  ∫ s in (1 / 2 : ℝ)..1,
    (phiFL s : ℂ) * Complex.exp ((s : ℂ) * ((ω_R : ℂ) * (-(α : ℂ) + (Δ : ℂ) * Complex.I)))

private lemma hasDerivAt_phiFL (s : ℝ) : HasDerivAt phiFL (phiFL' s) s := by
  unfold phiFL phiFL'
  have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => 2 - 2 * x) (-2) s := by
    have := ((hasDerivAt_id s).const_mul (-2)).add_const 2
    convert this using 1
    · ext x; simp only [id_eq]; ring
    · ring
  have h := ((HasDerivAt.pow h1 2).const_mul 60).mul (HasDerivAt.pow h2 2)
  convert h using 1
  simp only [Pi.pow_apply]; ring

private lemma hasDerivAt_phiFL' (s : ℝ) : HasDerivAt phiFL' (phiFL'' s) s := by
  unfold phiFL' phiFL''
  have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => 2 - 2 * x) (-2) s := by
    have := ((hasDerivAt_id s).const_mul (-2)).add_const 2
    convert this using 1
    · ext x; simp only [id_eq]; ring
    · ring
  have h3 : HasDerivAt (fun x : ℝ => 3 - 4 * x) (-4) s := by
    have := ((hasDerivAt_id s).const_mul (-4)).add_const 3
    convert this using 1
    · ext x; simp only [id_eq]; ring
    · ring
  have h := (((h1.const_mul 240).mul h2).mul h3)
  convert h using 1
  simp only [Pi.mul_apply]; ring

private lemma phiFL_integral_eq_one : ∫ s in (1 / 2 : ℝ)..1, phiFL s = 1 := by
  set F : ℝ → ℝ := fun s =>
    10 * (2 * s - 1) ^ 3 - 15 * (2 * s - 1) ^ 4 + 6 * (2 * s - 1) ^ 5
  have hderiv : ∀ s ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt F (phiFL s) s := fun s _ => by
    dsimp only [F, phiFL]
    have hu : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
    have h := (((HasDerivAt.pow hu 3).const_mul 10).sub ((HasDerivAt.pow hu 4).const_mul 15)).add
      ((HasDerivAt.pow hu 5).const_mul 6)
    convert h using 1; ring
  have hint : IntervalIntegrable phiFL volume (1 / 2) 1 :=
    (by unfold phiFL; fun_prop : Continuous phiFL).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; norm_num

private lemma abs_phiFL''_le {s : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) :
    |phiFL'' s| ≤ 480 := by
  unfold phiFL''
  set u : ℝ := 2 * s - 1
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith [hs.1]
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith [hs.2]
  have hquad_lo : -(1 : ℝ) ≤ 1 - 6 * u + 6 * u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hquad_hi : 1 - 6 * u + 6 * u ^ 2 ≤ 1 := by nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 480)]
  have habs : |1 - 6 * u + 6 * u ^ 2| ≤ 1 := abs_le.mpr ⟨hquad_lo, hquad_hi⟩
  nlinarith

/-- **Twice-IBP Decay Bound for the Smooth `ω`-Averaging Kernel `K_FL`
(`fourier_laplace_kernel_decay_bound`):**
For ALL `ω_R > 0`, `α ≥ 0`, and `Δ ∈ ℝ`:
1. `kernelFL ω_R 0 0 = 1`;
2. `‖kernelFL ω_R α Δ‖ ≤ Real.exp (-(ω_R * α / 2))`;
3. `‖kernelFL ω_R α Δ‖ ≤ 241 * Real.exp (-(ω_R * α / 2)) / (1 + (ω_R * Δ) ^ 2)`. -/
theorem fourier_laplace_kernel_decay_bound {ω_R α : ℝ} (hω : 0 < ω_R) (hα : 0 ≤ α) (Δ : ℝ) :
    kernelFL ω_R 0 0 = 1 ∧
    ‖kernelFL ω_R α Δ‖ ≤ Real.exp (-(ω_R * α / 2)) ∧
    ‖kernelFL ω_R α Δ‖ ≤ 241 * Real.exp (-(ω_R * α / 2)) / (1 + (ω_R * Δ) ^ 2) := by
  have hmass : kernelFL ω_R 0 0 = 1 := by
    unfold kernelFL
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero,
      mul_one, intervalIntegral.integral_ofReal, phiFL_integral_eq_one, Complex.ofReal_one]
  set z : ℂ := (ω_R : ℂ) * (-(α : ℂ) + (Δ : ℂ) * Complex.I)
  have hz_re : z.re = -(ω_R * α) := by
    dsimp only [z]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.neg_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.neg_im, zero_mul, sub_self]
    ring
  have hnorm_exp : ∀ s : ℝ, s ∈ Set.Icc (1 / 2 : ℝ) 1 →
      ‖Complex.exp ((s : ℂ) * z)‖ ≤ Real.exp (-(ω_R * α / 2)) := fun s hs => by
    rw [Complex.norm_exp]
    have hre : ((s : ℂ) * z).re = -(s * (ω_R * α)) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hz_re]; ring
    rw [hre]
    exact Real.exp_le_exp.mpr (by nlinarith [hs.1, mul_nonneg hω.le hα])
  have hunif : ‖kernelFL ω_R α Δ‖ ≤ Real.exp (-(ω_R * α / 2)) := by
    unfold kernelFL
    have hpt : ∀ s ∈ Set.Ioc (1 / 2 : ℝ) 1,
        ‖(phiFL s : ℂ) * Complex.exp ((s : ℂ) * z)‖ ≤ phiFL s * Real.exp (-(ω_R * α / 2)) := fun s hs => by
      have hphi_nn : 0 ≤ phiFL s := by unfold phiFL; positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hphi_nn]
      exact mul_le_mul_of_nonneg_left (hnorm_exp s ⟨hs.1.le, hs.2⟩) hphi_nn
    have hint_rhs : IntervalIntegrable (fun s : ℝ => phiFL s * Real.exp (-(ω_R * α / 2))) volume (1 / 2) 1 :=
      ((by unfold phiFL; fun_prop : Continuous phiFL).mul continuous_const).intervalIntegrable _ _
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (Filter.Eventually.of_forall hpt) hint_rhs
    rw [intervalIntegral.integral_mul_const, phiFL_integral_eq_one, one_mul] at h1
    exact h1
  refine ⟨hmass, hunif, ?_⟩
  by_cases hΔ : Δ = 0
  · subst hΔ
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one]
    linarith [Real.exp_pos (-(ω_R * α / 2))]
  · have hz_norm_ge : ω_R * |Δ| ≤ ‖z‖ := by
      have him : z.im = ω_R * Δ := by
        dsimp only [z]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
          Complex.neg_im, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_mul,
          Complex.add_re, Complex.neg_re, neg_zero]
        ring
      have h1 := Complex.abs_im_le_norm z
      rw [him, abs_mul, abs_of_pos hω] at h1
      exact h1
    have hz_ne : z ≠ 0 := by
      intro hz0; rw [hz0, norm_zero] at hz_norm_ge
      have : 0 < ω_R * |Δ| := mul_pos hω (abs_pos.mpr hΔ); linarith
    have hexp_deriv : ∀ s : ℝ, HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z) / z)
        (Complex.exp ((s : ℂ) * z)) s := fun s => by
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
      have hce := HasDerivAt.cexp hlin
      simpa [mul_div_cancel_right₀ _ hz_ne] using hce.div_const z
    have hcont_exp : Continuous (fun s : ℝ => Complex.exp ((s : ℂ) * z)) := by fun_prop
    have hcont_phi' : Continuous (fun s : ℝ => (phiFL' s : ℂ)) :=
      Complex.continuous_ofReal.comp (by unfold phiFL'; fun_prop)
    have hcont_phi'' : Continuous (fun s : ℝ => (phiFL'' s : ℂ)) :=
      Complex.continuous_ofReal.comp (by unfold phiFL''; fun_prop)
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (1 / 2 : ℝ)) (b := 1)
      (u := fun s : ℝ => (phiFL s : ℂ)) (u' := fun s : ℝ => (phiFL' s : ℂ))
      (v := fun s : ℝ => Complex.exp ((s : ℂ) * z) / z)
      (v' := fun s : ℝ => Complex.exp ((s : ℂ) * z))
      (fun s _ => by
        have h := (Complex.ofRealCLM.hasDerivAt (x := phiFL s)).scomp s (hasDerivAt_phiFL s)
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
          Complex.ofReal_one, mul_one] using h)
      (fun s _ => hexp_deriv s)
      (hcont_phi'.intervalIntegrable _ _) (hcont_exp.intervalIntegrable _ _)
    have hphi_bdy0 : phiFL (1 / 2) = 0 := by unfold phiFL; norm_num
    have hphi_bdy1 : phiFL 1 = 0 := by unfold phiFL; norm_num
    rw [hphi_bdy1, hphi_bdy0, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero, zero_sub] at hibp1
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (1 / 2 : ℝ)) (b := 1)
      (u := fun s : ℝ => (phiFL' s : ℂ)) (u' := fun s : ℝ => (phiFL'' s : ℂ))
      (v := fun s : ℝ => Complex.exp ((s : ℂ) * z) / z)
      (v' := fun s : ℝ => Complex.exp ((s : ℂ) * z))
      (fun s _ => by
        have h := (Complex.ofRealCLM.hasDerivAt (x := phiFL' s)).scomp s (hasDerivAt_phiFL' s)
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
          Complex.ofReal_one, mul_one] using h)
      (fun s _ => hexp_deriv s)
      (hcont_phi''.intervalIntegrable _ _) (hcont_exp.intervalIntegrable _ _)
    have hphi'_bdy0 : phiFL' (1 / 2) = 0 := by unfold phiFL'; norm_num
    have hphi'_bdy1 : phiFL' 1 = 0 := by unfold phiFL'; norm_num
    rw [hphi'_bdy1, hphi'_bdy0, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero, zero_sub] at hibp2
    have hdiv_pull1 : ∫ s in (1 / 2 : ℝ)..1, (phiFL' s : ℂ) * (Complex.exp ((s : ℂ) * z) / z) =
        z⁻¹ * ∫ s in (1 / 2 : ℝ)..1, (phiFL' s : ℂ) * Complex.exp ((s : ℂ) * z) := by
      have hrew : (fun s : ℝ => (phiFL' s : ℂ) * (Complex.exp ((s : ℂ) * z) / z)) =
          fun s => z⁻¹ * ((phiFL' s : ℂ) * Complex.exp ((s : ℂ) * z)) := by ext s; ring
      rw [hrew, intervalIntegral.integral_const_mul]
    have hdiv_pull2 : ∫ s in (1 / 2 : ℝ)..1, (phiFL'' s : ℂ) * (Complex.exp ((s : ℂ) * z) / z) =
        z⁻¹ * ∫ s in (1 / 2 : ℝ)..1, (phiFL'' s : ℂ) * Complex.exp ((s : ℂ) * z) := by
      have hrew : (fun s : ℝ => (phiFL'' s : ℂ) * (Complex.exp ((s : ℂ) * z) / z)) =
          fun s => z⁻¹ * ((phiFL'' s : ℂ) * Complex.exp ((s : ℂ) * z)) := by ext s; ring
      rw [hrew, intervalIntegral.integral_const_mul]
    have hker_eq : kernelFL ω_R α Δ =
        (z ^ 2)⁻¹ * ∫ s in (1 / 2 : ℝ)..1, (phiFL'' s : ℂ) * Complex.exp ((s : ℂ) * z) := by
      unfold kernelFL
      change ∫ s in (1 / 2 : ℝ)..1, (phiFL s : ℂ) * Complex.exp ((s : ℂ) * z) = _
      rw [hibp1, hdiv_pull1, hibp2, hdiv_pull2, mul_neg, neg_neg, ← mul_assoc, ← mul_inv, ← sq]
    have hint_bd : ‖∫ s in (1 / 2 : ℝ)..1, (phiFL'' s : ℂ) * Complex.exp ((s : ℂ) * z)‖ ≤
        240 * Real.exp (-(ω_R * α / 2)) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 1)
        (f := fun s : ℝ => (phiFL'' s : ℂ) * Complex.exp ((s : ℂ) * z))
        (C := 480 * Real.exp (-(ω_R * α / 2))) fun s hs => by
          rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (abs_phiFL''_le ⟨hs.1.le, hs.2⟩) (hnorm_exp s ⟨hs.1.le, hs.2⟩)
            (norm_nonneg _) (by norm_num)
      rw [show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num] at h
      linarith
    have hz_sq_ge : (ω_R * Δ) ^ 2 ≤ ‖z‖ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ ω_R * |Δ|) hz_norm_ge 2
      simpa only [mul_pow, sq_abs] using h
    have hmul_bd : (ω_R * Δ) ^ 2 * ‖kernelFL ω_R α Δ‖ ≤ 240 * Real.exp (-(ω_R * α / 2)) := by
      rw [hker_eq, norm_mul, norm_inv, norm_pow]
      have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      calc (ω_R * Δ) ^ 2 * ((‖z‖ ^ 2)⁻¹ * ‖∫ s in (1 / 2 : ℝ)..1, (phiFL'' s : ℂ) * Complex.exp ((s : ℂ) * z)‖)
          ≤ ‖z‖ ^ 2 * ((‖z‖ ^ 2)⁻¹ * ‖∫ s in (1 / 2 : ℝ)..1, (phiFL'' s : ℂ) * Complex.exp ((s : ℂ) * z)‖) :=
            mul_le_mul_of_nonneg_right hz_sq_ge (by positivity)
        _ = ‖∫ s in (1 / 2 : ℝ)..1, (phiFL'' s : ℂ) * Complex.exp ((s : ℂ) * z)‖ := by
            rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hz_norm_pos.ne'), one_mul]
        _ ≤ 240 * Real.exp (-(ω_R * α / 2)) := hint_bd
    rw [le_div_iff₀ (by positivity : 0 < 1 + (ω_R * Δ) ^ 2)]
    linarith

/-- Private telescoping bound `∑_{k=1}^N 1 / k² ≤ 2`. -/
private lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ n _ =>
    cases n with
    | zero => simp
    | succ m =>
      have htele : ∀ k : ℕ, 2 ≤ k → (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
        intro k hk
        have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
        have hkm1 : 0 < (k : ℝ) - 1 := by linarith
        have hkp : 0 < (k : ℝ) := by linarith
        have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp [hkm1.ne', hkp.ne']; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (mul_pos hkm1 hkp) (by nlinarith)
      have hsplit : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hrest : ∀ q : ℕ, ∑ k ∈ Finset.Icc 2 (q + 2), (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 - 1 / ((q + 2 : ℕ) : ℝ) := by
        intro q
        induction q with
        | zero => simp; norm_num
        | succ r ihr =>
          have hIcc : Finset.Icc 2 (r + 1 + 2) = insert (r + 3) (Finset.Icc 2 (r + 2)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hstep := htele (r + 3) (by omega)
          have hcast : ((r + 3 : ℕ) : ℝ) - 1 = ((r + 2 : ℕ) : ℝ) := by push_cast; ring
          have hcast2 : ((r + 1 + 2 : ℕ) : ℝ) = ((r + 3 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast] at hstep
          rw [hcast2]
          linarith
      have hrm := hrest m
      have hnn : 0 ≤ 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      simp only [Nat.cast_one, one_pow, div_one]
      linarith

/-- **Fixed-Grid Cross-Cut Schur Summation Bound (`fixed_grid_schur_offdiag_bound`):**
For any `ω_R > 0`, `Δ_M > 0`, any finite integer grid `B : Finset ℤ`, and every grid index `b₁`:
`∑ b₂ ∈ B, (1 + (ω_R * Δ_M * (b₁ - b₂))²)^{-1} ≤ 1 + 4 / (ω_R * Δ_M)²`. -/
theorem fixed_grid_schur_offdiag_bound {ω_R Δ_M : ℝ} (hω : 0 < ω_R) (hΔ : 0 < Δ_M)
    (B : Finset ℤ) (b₁ : ℤ) :
    ∑ b₂ ∈ B, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - b₂ : ℤ) : ℝ)) ^ 2) ≤
      1 + 4 / (ω_R * Δ_M) ^ 2 := by
  set B_eq := B.filter (fun b₂ => b₂ = b₁)
  set B_pos := B.filter (fun b₂ => b₁ < b₂)
  set B_neg := B.filter (fun b₂ => b₂ < b₁)
  have hpart : ∑ b₂ ∈ B, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - b₂ : ℤ) : ℝ)) ^ 2) =
      (∑ b₂ ∈ B_eq, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - b₂ : ℤ) : ℝ)) ^ 2)) +
      (∑ b₂ ∈ B_pos, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - b₂ : ℤ) : ℝ)) ^ 2)) +
      (∑ b₂ ∈ B_neg, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - b₂ : ℤ) : ℝ)) ^ 2)) := by
    have heqB : B = B_eq ∪ (B_pos ∪ B_neg) := by
      ext x
      simp only [B_eq, B_pos, B_neg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases lt_trichotomy b₁ x with hlt | heq | hgt
        · right; left; exact ⟨hx, hlt⟩
        · left; exact ⟨hx, heq.symm⟩
        · right; right; exact ⟨hx, hgt⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj1 : Disjoint B_pos B_neg := Finset.disjoint_filter.mpr fun x _ h1 h2 => by omega
    have hdisj2 : Disjoint B_eq (B_pos ∪ B_neg) := Finset.disjoint_left.mpr fun x hx h2 => by
      have h1 := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_union.mp h2 with hp | hn
      · have := (Finset.mem_filter.mp hp).2; omega
      · have := (Finset.mem_filter.mp hn).2; omega
    conv_lhs => rw [heqB]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]; ring
  have heq_le : ∑ b₂ ∈ B_eq, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - b₂ : ℤ) : ℝ)) ^ 2) ≤ 1 := by
    have hsub : B_eq ⊆ {b₁} := fun x hx => Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
    calc ∑ x ∈ B_eq, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - x : ℤ) : ℝ)) ^ 2)
        ≤ ∑ x ∈ ({b₁} : Finset ℤ), (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - x : ℤ) : ℝ)) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  have hone_side : ∀ (S : Finset ℤ) (f : ℤ → ℕ),
      (∀ x ∈ S, 1 ≤ f x ∧ (f x : ℝ) = |((b₁ - x : ℤ) : ℝ)|) →
      Set.InjOn f (S : Set ℤ) →
      ∑ x ∈ S, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - x : ℤ) : ℝ)) ^ 2) ≤ 2 / (ω_R * Δ_M) ^ 2 := by
    intro S f hf hinj
    set N : ℕ := (S.image f).sup id
    have hpt : ∀ x ∈ S, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - x : ℤ) : ℝ)) ^ 2) ≤
        (1 / (ω_R * Δ_M) ^ 2) * (1 / ((f x : ℝ) ^ 2)) := fun x hx => by
      have hf1 : (0 : ℝ) < (f x : ℝ) := by exact_mod_cast (hf x hx).1
      have hsq : ((b₁ - x : ℤ) : ℝ) ^ 2 = (f x : ℝ) ^ 2 := by rw [(hf x hx).2, sq_abs]
      have h1 : (ω_R * Δ_M) ^ 2 * (f x : ℝ) ^ 2 ≤ 1 + (ω_R * Δ_M * ((b₁ - x : ℤ) : ℝ)) ^ 2 := by
        rw [mul_pow (ω_R * Δ_M), hsq]; linarith
      calc (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - x : ℤ) : ℝ)) ^ 2)
          ≤ 1 / ((ω_R * Δ_M) ^ 2 * (f x : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) h1
        _ = (1 / (ω_R * Δ_M) ^ 2) * (1 / ((f x : ℝ) ^ 2)) := by ring
    have himg_sub : S.image f ⊆ Finset.Icc 1 N := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Icc.mpr ⟨(hf x hx).1, Finset.le_sup (f := id) (Finset.mem_image_of_mem f hx)⟩
    calc ∑ x ∈ S, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - x : ℤ) : ℝ)) ^ 2)
        ≤ ∑ x ∈ S, (1 / (ω_R * Δ_M) ^ 2) * (1 / ((f x : ℝ) ^ 2)) := Finset.sum_le_sum hpt
      _ = (1 / (ω_R * Δ_M) ^ 2) * ∑ x ∈ S, (1 / ((f x : ℝ) ^ 2)) := (Finset.mul_sum _ _ _).symm
      _ = (1 / (ω_R * Δ_M) ^ 2) * ∑ k ∈ S.image f, (1 / ((k : ℝ) ^ 2)) := by
          rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
      _ ≤ (1 / (ω_R * Δ_M) ^ 2) * ∑ k ∈ Finset.Icc 1 N, (1 / ((k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity) (by positivity)
      _ ≤ (1 / (ω_R * Δ_M) ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two N) (by positivity)
      _ = 2 / (ω_R * Δ_M) ^ 2 := by ring
  have hpos_le : ∑ x ∈ B_pos, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - x : ℤ) : ℝ)) ^ 2) ≤ 2 / (ω_R * Δ_M) ^ 2 := by
    refine hone_side B_pos (fun x => (x - b₁).toNat) ?_ ?_
    · intro x hx
      have hlt : b₁ < x := (Finset.mem_filter.mp hx).2
      have hnn : 0 ≤ x - b₁ := by omega
      refine ⟨by omega, ?_⟩
      have hcast : (((x - b₁).toNat : ℕ) : ℝ) = ((x - b₁ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast, abs_of_neg (by push_cast; exact_mod_cast (by omega : b₁ - x < 0))]
      push_cast; ring
    · intro x hx y hy hxy
      have hx' : b₁ < x := (Finset.mem_filter.mp hx).2
      have hy' : b₁ < y := (Finset.mem_filter.mp hy).2
      dsimp only at hxy; omega
  have hneg_le : ∑ x ∈ B_neg, (1 : ℝ) / (1 + (ω_R * Δ_M * ((b₁ - x : ℤ) : ℝ)) ^ 2) ≤ 2 / (ω_R * Δ_M) ^ 2 := by
    refine hone_side B_neg (fun x => (b₁ - x).toNat) ?_ ?_
    · intro x hx
      have hlt : x < b₁ := (Finset.mem_filter.mp hx).2
      have hnn : 0 ≤ b₁ - x := by omega
      refine ⟨by omega, ?_⟩
      have hcast : (((b₁ - x).toNat : ℕ) : ℝ) = ((b₁ - x : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast, abs_of_pos (by exact_mod_cast (by omega : (0 : ℤ) < b₁ - x))]
    · intro x hx y hy hxy
      have hx' : x < b₁ := (Finset.mem_filter.mp hx).2
      have hy' : y < b₁ := (Finset.mem_filter.mp hy).2
      dsimp only at hxy; omega
  have h4 : 2 / (ω_R * Δ_M) ^ 2 + 2 / (ω_R * Δ_M) ^ 2 = 4 / (ω_R * Δ_M) ^ 2 := by ring
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `kernelFL 16 0 0 = 1`, rapid off-diagonal decay at `(ω_R = 16, α = 0, Δ = 1)`,
and Schur off-diagonal bound on `Finset.Icc (-2) 2`. -/
example :
    kernelFL 16 0 0 = 1 ∧
    ‖kernelFL 16 0 1‖ ≤ 241 / (1 + (16 : ℝ) ^ 2) ∧
    ∑ b₂ ∈ Finset.Icc (-2 : ℤ) 2, (1 : ℝ) / (1 + ((16 : ℝ) * 1 * ((0 - b₂ : ℤ) : ℝ)) ^ 2) ≤
      1 + 4 / (16 : ℝ) ^ 2 := by
  have hk := fourier_laplace_kernel_decay_bound (ω_R := 16) (α := 0) (by norm_num) le_rfl 1
  have hs := fixed_grid_schur_offdiag_bound (ω_R := 16) (Δ_M := 1) (by norm_num) one_pos
    (Finset.Icc (-2 : ℤ) 2) 0
  refine ⟨hk.1, ?_, ?_⟩
  · simpa using hk.2.2
  · simpa using hs

end BallotBessel.MultiShell
