/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-ANT-GL1` (`standalone-formalization`):
Dirichlet Polynomial Mean-Value Theorem & Gallagher Smooth `L²` Lemma (`DirichletPolyMeanValue`).

Combines `Foundations.LibANTGL1.ShiftedLargeSieve` with
`FormalMath.Oscillatory.Fourier.{Bump,L2Integral}` to prove unconditionally:
1. `log_freq_isSeparatedFamily`: `1 / (2π N)`-separation of log-frequencies `-log n / (2π)`.
2. `dirichlet_poly_t_mean_value`: Montgomery–Vaughan $t$-aspect mean value theorem for Dirichlet
   polynomials `∫_{left}^{right} ‖∑_{n=1}^N a_n n^{-it}‖² dt = ((right - left) + O(N)) ∑ ‖a_n‖²`
   directly from `Expdb.l2_integral_estimate`.
3. `gallagher_smooth_l2_bound`: Gallagher's 1970 smooth short-interval `L²` inequality via
   `Expdb.L2Bump` and Schwartz Plancherel (`SchwartzMap.integral_norm_sq_fourier`).
4. `integral_mul_le_sqrt_mul_sqrt`: elementary Cauchy–Schwarz on `Set.Icc a b`.
-/
import Foundations.LibANTGL1.ShiftedLargeSieve
import FormalMath.Oscillatory.Fourier.L2Integral

set_option autoImplicit false

noncomputable section

open Complex Real Finset MeasureTheory
open OpenAI.PrimeGaps
open scoped BigOperators Classical FourierTransform SchwartzMap

namespace Foundations.LibANTGL1

/-! ## Section 1: Dirichlet Polynomials, Phase Identities & Helper Lemmas -/

/-- Congruence helper for `primitiveCharacterMean`. -/
lemma primitiveCharacterMean_congr {Q : ℕ}
    {f g : (q : Fin Q) → DirichletCharacter ℂ (q.val + 1) → ℝ}
    (h : ∀ q χ, f q χ = g q χ) :
    primitiveCharacterMean Q f = primitiveCharacterMean Q g := by
  unfold primitiveCharacterMean
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun χ _ => h q χ

/-- Nonnegativity of `(harmonic n : ℝ)` for every `n : ℕ`. -/
lemma harmonic_cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  have hq : (0 : ℚ) ≤ harmonic n := by
    rw [harmonic_eq_sum_Icc]
    exact Finset.sum_nonneg fun k _ => by positivity
  exact_mod_cast hq

/-- Dirichlet polynomial `∑_{n=1}^N a(n) n^{-it}`. -/
def dirichletPoly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))

/-- Character-twisted Dirichlet polynomial `∑_{n=1}^N a(n) χ(n) n^{-it}`. -/
def dirichletPolyChi {q : ℕ} (N : ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * χ ((n : ℕ) : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))

/-- For every `n ≥ 1`, `n^{-it} = 𝐞 (-(log n / (2π)) * t)`. -/
lemma natCast_cpow_neg_I_mul_eq_fourierChar {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
      (𝐞 (-(Real.log (n : ℝ) / (2 * Real.pi)) * t) : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn_pos.le, Real.fourierChar_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- `‖n^{-it}‖ = 1` for every `n ≥ 1` and `t : ℝ`. -/
lemma norm_natCast_cpow_neg_I_mul {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  rw [natCast_cpow_neg_I_mul_eq_fourierChar hn t]
  exact Circle.norm_coe _

/-- Continuity of `dirichletPoly N a` in `t : ℝ`. -/
lemma continuous_dirichletPoly (N : ℕ) (a : ℕ → ℂ) : Continuous (dirichletPoly N a) := by
  unfold dirichletPoly
  have hterm : ∀ n : ℕ, 1 ≤ n →
      Continuous (fun t : ℝ => a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    intro n hn
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hfn : (fun t : ℝ => a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
        fun t : ℝ => a n * Complex.exp (Complex.log (n : ℂ) * (-(Complex.I * (t : ℂ)))) := by
      funext t; rw [Complex.cpow_def_of_ne_zero hne]
    rw [hfn]
    fun_prop
  have hgen : ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) →
      Continuous (fun t : ℝ => ∑ n ∈ S, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    intro S
    refine Finset.induction_on S (fun _ => by simpa using continuous_const) ?_
    intro n s hns ih hmem
    have hsum : (fun t : ℝ => ∑ m ∈ insert n s, a m * (m : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
        fun t : ℝ => a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) +
          ∑ m ∈ s, a m * (m : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
      funext t; exact Finset.sum_insert hns
    rw [hsum]
    exact (hterm n (hmem n (Finset.mem_insert_self n s))).add
      (ih fun m hm => hmem m (Finset.mem_insert_of_mem hm))
  exact hgen (Finset.Icc 1 N) fun _ hn => (Finset.mem_Icc.mp hn).1

/-- Continuity of `dirichletPolyChi N a χ` in `t : ℝ`. -/
lemma continuous_dirichletPolyChi {q : ℕ} (N : ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    Continuous (dirichletPolyChi N a χ) := by
  have heq : dirichletPolyChi N a χ = dirichletPoly N (fun n => a n * χ ((n : ℕ) : ZMod q)) := rfl
  rw [heq]
  exact continuous_dirichletPoly N _

/-- **Log-Frequency Separation Lemma:**
For `1 ≤ n ≤ N`, the frequencies `ξ(n) = -log n / (2π)` are `1 / (2π N)`-separated. -/
lemma log_freq_isSeparatedFamily {N : ℕ} (hN : 1 ≤ N) :
    Expdb.IsSeparatedFamily (1 / (2 * Real.pi * (N : ℝ)))
      (fun k : Fin N => -(Real.log ((k.val + 1 : ℕ) : ℝ) / (2 * Real.pi))) := by
  intro i j hij
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hstep : ∀ {a b : ℕ}, 1 ≤ a → a < b → b ≤ N →
      1 / (2 * Real.pi * (N : ℝ)) ≤
        |-(Real.log (a : ℝ) / (2 * Real.pi)) - -(Real.log (b : ℝ) / (2 * Real.pi))| := by
    intro a b ha hab hbN
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_trans ha hab)
    have hdiff : -(Real.log (a : ℝ) / (2 * Real.pi)) - -(Real.log (b : ℝ) / (2 * Real.pi)) =
        (Real.log (b : ℝ) - Real.log (a : ℝ)) / (2 * Real.pi) := by ring
    rw [hdiff]
    have hlog_ge : 1 / (N : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
      have hba : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have : a + 1 ≤ b := hab
        have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
        linarith
      have h1 : 1 / (N : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / (b : ℝ) := by
        have hbN' : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbN
        calc
          1 / (N : ℝ) ≤ 1 / (b : ℝ) := one_div_le_one_div_of_le hbpos hbN'
          _ ≤ ((b : ℝ) - (a : ℝ)) / (b : ℝ) := div_le_div_of_nonneg_right hba hbpos.le
      have h2 : ((b : ℝ) - (a : ℝ)) / (b : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
        have hdiv : (a : ℝ) / (b : ℝ) = 1 - ((b : ℝ) - (a : ℝ)) / (b : ℝ) := by
          field_simp [hbpos.ne']; ring
        have hexp : (a : ℝ) / (b : ℝ) ≤ Real.exp (-(((b : ℝ) - (a : ℝ)) / (b : ℝ))) := by
          rw [hdiv]
          have := Real.add_one_le_exp (-(((b : ℝ) - (a : ℝ)) / (b : ℝ)))
          linarith
        have hlog := Real.log_le_log (div_pos hapos hbpos) hexp
        rw [Real.log_div hapos.ne' hbpos.ne', Real.log_exp] at hlog
        linarith
      exact h1.trans h2
    have hnonneg : 0 ≤ (Real.log (b : ℝ) - Real.log (a : ℝ)) / (2 * Real.pi) :=
      div_nonneg (le_trans (by positivity) hlog_ge) h2pi.le
    rw [abs_of_nonneg hnonneg,
      show 1 / (2 * Real.pi * (N : ℝ)) = (1 / (N : ℝ)) / (2 * Real.pi) by ring]
    exact div_le_div_of_nonneg_right hlog_ge h2pi.le
  dsimp only
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep (by omega) (by omega) (by omega)
  · rw [abs_sub_comm]
    exact hstep (by omega) (by omega) (by omega)

/-! ## Section 2: Montgomery–Vaughan $t$-Aspect Mean Value Theorem -/

/-- **Montgomery–Vaughan $t$-Aspect Mean Value Theorem for Dirichlet Polynomials:**
Directly instantiates `Expdb.l2_integral_estimate` on the `1 / (2π N)`-separated log frequencies:
there exists a universal constant `C > 0` such that for every `N ≥ 1`, `a : ℕ → ℂ`, and
`left ≤ right`,
`∫ t ∈ [left, right], ‖∑_{n=1}^N a_n n^{-it}‖² dt = ((right - left) + θ · 2π N) ∑_{n=1}^N ‖a_n‖²`
with `|θ| ≤ C`. -/
theorem dirichlet_poly_t_mean_value :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (a : ℕ → ℂ) (left right : ℝ), left ≤ right →
        ∃ θ : ℝ, |θ| ≤ C ∧
          ∫ t in Set.Icc left right, ‖dirichletPoly N a t‖ ^ 2 =
            ((right - left) + θ * (2 * Real.pi * (N : ℝ))) *
              (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
  obtain ⟨C, hC, hest⟩ := Expdb.l2_integral_estimate
  refine ⟨C, hC, ?_⟩
  intro N hN a left right hlr
  have h2piN : 0 < 2 * Real.pi * (N : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  let ξ : Fin N → ℝ := fun k => -(Real.log ((k.val + 1 : ℕ) : ℝ) / (2 * Real.pi))
  have hsep : Expdb.IsSeparatedFamily (1 / (2 * Real.pi * (N : ℝ))) ξ :=
    log_freq_isSeparatedFamily hN
  obtain ⟨θ, hθ, hint⟩ := hest (fun k : Fin N => a (k.val + 1)) ξ
    (2 * Real.pi * (N : ℝ)) h2piN hsep left right (right - left) rfl hlr
  refine ⟨θ, hθ, ?_⟩
  have hsum_dp : ∀ t : ℝ, dirichletPoly N a t =
      ∑ k : Fin N, a (k.val + 1) * (𝐞 (ξ k * t) : ℂ) := by
    intro t
    unfold dirichletPoly
    rw [show Finset.Icc 1 N = Finset.Ico 1 (1 + N) by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    rw [sum_Ico_eq_sum_fin]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 1 + k.val = k.val + 1 by omega,
      natCast_cpow_neg_I_mul_eq_fourierChar (by omega : 1 ≤ k.val + 1) t]
  have hsum_norm : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 = ∑ k : Fin N, ‖a (k.val + 1)‖ ^ 2 := by
    rw [show Finset.Icc 1 N = Finset.Ico 1 (1 + N) by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    rw [sum_Ico_eq_sum_fin]
    refine Finset.sum_congr rfl fun k _ => by rw [show 1 + k.val = k.val + 1 by omega]
  simp_rw [hsum_dp, hsum_norm]
  exact hint

/-! ## Section 3: Gallagher Smooth Short-Interval `L²` Lemma & Set-Integral Cauchy–Schwarz -/

/-- Auxiliary finite Schwartz combination `F(x) = ∑_{n=1}^N c(n) · bump(x - S log n / (2π))`. -/
def gallagherSchwartz (N : ℕ) (S : ℝ) (c : ℕ → ℂ) : 𝓢(ℝ, ℂ) :=
  ∑ n ∈ Finset.Icc 1 N, c n • Expdb.L2Bump.bumpShift (-(S * (Real.log (n : ℝ) / (2 * Real.pi))))

lemma gallagherSchwartz_apply (N : ℕ) (S : ℝ) (c : ℕ → ℂ) (x : ℝ) :
    gallagherSchwartz N S c x =
      ∑ n ∈ Finset.Icc 1 N,
        c n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ) := by
  unfold gallagherSchwartz
  rw [sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_apply, smul_eq_mul, Expdb.L2Bump.bumpShift_apply]
  simp [sub_eq_add_neg]

lemma fourier_gallagherSchwartz (N : ℕ) (S : ℝ) (c : ℕ → ℂ) (u : ℝ) :
    (𝓕 (gallagherSchwartz N S c)) u =
      Expdb.L2Bump.bumpFourier u *
        ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-(Complex.I * ((S * u : ℝ) : ℂ))) := by
  unfold gallagherSchwartz
  have hlin : (𝓕 (∑ n ∈ Finset.Icc 1 N,
      c n • Expdb.L2Bump.bumpShift (-(S * (Real.log (n : ℝ) / (2 * Real.pi)))))) =
      ∑ n ∈ Finset.Icc 1 N,
        c n • (𝓕 (Expdb.L2Bump.bumpShift (-(S * (Real.log (n : ℝ) / (2 * Real.pi)))))) := by
    change (SchwartzMap.fourierTransformCLM ℂ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => map_smul _ _ _
  rw [hlin, sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [smul_apply, smul_eq_mul, SchwartzMap.fourier_coe,
    Expdb.L2Bump.fourier_bumpShift, natCast_cpow_neg_I_mul_eq_fourierChar hn1 (S * u)]
  have harg : -(S * (Real.log (n : ℝ) / (2 * Real.pi))) * u =
      -(Real.log (n : ℝ) / (2 * Real.pi)) * (S * u) := by ring
  rw [harg]
  ring

/-- **Gallagher's 1970 Smooth Short-Interval `L²` Lemma (via `Expdb.L2Bump` Plancherel):**
Given `c₀, δ > 0` from `Expdb.L2Bump.bumpFourier_lower_bound`, for any `T > 0` with `S = T / δ`,
`∫_{-T}^{T} ‖∑_{n=1}^N c(n) n^{-it}‖² dt ≤ (S / c₀) ∫_{ℝ} ‖gallagherSchwartz N S c x‖² dx`. -/
theorem gallagher_smooth_l2_bound
    {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (hlow : ∀ u : ℝ, |u| ≤ δ → c₀ ≤ ‖Expdb.L2Bump.bumpFourier u‖ ^ 2)
    (N : ℕ) {T : ℝ} (hT : 0 < T) (c : ℕ → ℂ) :
    let S : ℝ := T / δ
    ∫ t in Set.Icc (-T) T, ‖dirichletPoly N c t‖ ^ 2 ≤
      (S / c₀) * ∫ x : ℝ, ‖gallagherSchwartz N S c x‖ ^ 2 := by
  intro S
  have hS : 0 < S := div_pos hT hδ
  have hST : S * δ = T := div_mul_cancel₀ T hδ.ne'
  have hF_int : Integrable (fun u : ℝ => ‖(𝓕 (gallagherSchwartz N S c)) u‖ ^ 2) := by
    have hmem := (𝓕 (gallagherSchwartz N S c)).memLp 2 volume
    simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hchg : ∫ t in Set.Icc (-T) T, ‖dirichletPoly N c t‖ ^ 2 =
      S * ∫ u in Set.Icc (-δ) δ, ‖dirichletPoly N c (S * u)‖ ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ => ‖dirichletPoly N c t‖ ^ 2) (a := -δ) (b := δ) hS.ne'
    rw [show S * -δ = -T by linarith, hST, smul_eq_mul] at hcomp
    have hmul := congrArg (fun z : ℝ => S * z) hcomp
    have hSinv : S * S⁻¹ = 1 := mul_inv_cancel₀ hS.ne'
    simpa [← mul_assoc, hSinv] using hmul.symm
  have hdom : ∫ u in Set.Icc (-δ) δ, ‖dirichletPoly N c (S * u)‖ ^ 2 ≤
      (1 / c₀) * ∫ u : ℝ, ‖(𝓕 (gallagherSchwartz N S c)) u‖ ^ 2 := by
    have h1 : c₀ * ∫ u in Set.Icc (-δ) δ, ‖dirichletPoly N c (S * u)‖ ^ 2 ≤
        ∫ u in Set.Icc (-δ) δ, ‖(𝓕 (gallagherSchwartz N S c)) u‖ ^ 2 := by
      rw [← integral_const_mul]
      have hint_lhs : IntegrableOn (fun u : ℝ => c₀ * ‖dirichletPoly N c (S * u)‖ ^ 2)
          (Set.Icc (-δ) δ) := by
        have hcont : Continuous (fun u : ℝ => c₀ * ‖dirichletPoly N c (S * u)‖ ^ 2) :=
          continuous_const.mul
            (((continuous_dirichletPoly N c).comp (continuous_const.mul continuous_id)).norm.pow 2)
        exact hcont.integrableOn_Icc
      refine setIntegral_mono_on hint_lhs hF_int.integrableOn measurableSet_Icc fun u hu => ?_
      have habs : |u| ≤ δ := abs_le.mpr hu
      rw [fourier_gallagherSchwartz, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (hlow u habs) (sq_nonneg _)
    have h2 : ∫ u in Set.Icc (-δ) δ, ‖(𝓕 (gallagherSchwartz N S c)) u‖ ^ 2 ≤
        ∫ u : ℝ, ‖(𝓕 (gallagherSchwartz N S c)) u‖ ^ 2 :=
      setIntegral_le_integral hF_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have h3 : c₀ * ∫ u in Set.Icc (-δ) δ, ‖dirichletPoly N c (S * u)‖ ^ 2 ≤
        ∫ u : ℝ, ‖(𝓕 (gallagherSchwartz N S c)) u‖ ^ 2 := h1.trans h2
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₀]
    linarith
  have hplanch : ∫ u : ℝ, ‖(𝓕 (gallagherSchwartz N S c)) u‖ ^ 2 =
      ∫ x : ℝ, ‖gallagherSchwartz N S c x‖ ^ 2 :=
    SchwartzMap.integral_norm_sq_fourier (gallagherSchwartz N S c)
  rw [hchg, ← hplanch, div_eq_mul_one_div, mul_assoc]
  exact mul_le_mul_of_nonneg_left hdom hS.le

/-- Elementary `ε`-regularized Cauchy–Schwarz inequality for nonnegative integrable functions
on any measurable set `s ⊆ ℝ`. -/
theorem integral_mul_le_sqrt_mul_sqrt {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ → ℝ} (hf_nn : ∀ t ∈ s, 0 ≤ f t) (hg_nn : ∀ t ∈ s, 0 ≤ g t)
    (hf : IntegrableOn (fun t => f t ^ 2) s)
    (hg : IntegrableOn (fun t => g t ^ 2) s)
    (hfg : IntegrableOn (fun t => f t * g t) s) :
    ∫ t in s, f t * g t ≤
      Real.sqrt (∫ t in s, f t ^ 2) * Real.sqrt (∫ t in s, g t ^ 2) := by
  set A : ℝ := ∫ t in s, f t ^ 2
  set B : ℝ := ∫ t in s, g t ^ 2
  set P : ℝ := ∫ t in s, f t * g t
  have hA : 0 ≤ A := setIntegral_nonneg hs fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := setIntegral_nonneg hs fun _ _ => sq_nonneg _
  have hP : 0 ≤ P := setIntegral_nonneg hs fun t ht => mul_nonneg (hf_nn t ht) (hg_nn t ht)
  have hsq : P ^ 2 ≤ A * B := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ : ℝ := ε / (B + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hAδ : 0 < A + δ := by linarith
    let lam : ℝ := P / (A + δ)
    have hnonneg : 0 ≤ ∫ t in s, (lam * f t - g t) ^ 2 :=
      setIntegral_nonneg hs fun _ _ => sq_nonneg _
    have hexp : ∫ t in s, (lam * f t - g t) ^ 2 = lam ^ 2 * A - 2 * lam * P + B := by
      have hsub : (fun t => (lam * f t - g t) ^ 2) =
          (fun t => lam ^ 2 * f t ^ 2 + (-(2 * lam) * (f t * g t) + g t ^ 2)) := by
        funext t; ring
      have hint1 : IntegrableOn (fun t => lam ^ 2 * f t ^ 2) s := hf.const_mul (lam ^ 2)
      have hint2 : IntegrableOn (fun t => -(2 * lam) * (f t * g t)) s := hfg.const_mul (-(2 * lam))
      have hint23 : IntegrableOn (fun t => -(2 * lam) * (f t * g t) + g t ^ 2) s := hint2.add hg
      rw [hsub, integral_add hint1 hint23, integral_add hint2 hg,
        integral_const_mul, integral_const_mul]
      dsimp only [A, B, P]
      ring
    rw [hexp] at hnonneg
    have h1 : lam ^ 2 * A ≤ lam ^ 2 * (A + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg lam)
    have h2 : 0 ≤ lam ^ 2 * (A + δ) - 2 * lam * P + B := by linarith
    have hmul := mul_nonneg h2 hAδ.le
    have hsimp : (lam ^ 2 * (A + δ) - 2 * lam * P + B) * (A + δ) = B * (A + δ) - P ^ 2 := by
      dsimp only [lam]
      field_simp [hAδ.ne']
      ring
    have hP2_le : P ^ 2 ≤ B * (A + δ) := by linarith
    have hBδ : B * δ ≤ ε := by
      dsimp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < B + 1)]
      nlinarith
    linarith
  have hsq_rhs : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hrhs_nn : 0 ≤ Real.sqrt A * Real.sqrt B := mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
  nlinarith

/-! ## Section 4: Concrete Non-Vacuity Witness -/

/-- Witness: Montgomery–Vaughan $t$-aspect mean value theorem instantiated at `N = 3`,
`a(n) = 1`, on `[0, 6]`. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∃ θ : ℝ, |θ| ≤ C ∧
      ∫ t in Set.Icc (0 : ℝ) 6, ‖dirichletPoly 3 (fun _ => (1 : ℂ)) t‖ ^ 2 =
        ((6 - 0) + θ * (2 * Real.pi * (3 : ℝ))) *
          (∑ _n ∈ Finset.Icc (1 : ℕ) 3, ‖(1 : ℂ)‖ ^ 2) := by
  obtain ⟨C, hC, hmv⟩ := dirichlet_poly_t_mean_value
  exact ⟨C, hC, hmv 3 (by omega) (fun _ => (1 : ℂ)) 0 6 (by norm_num)⟩

end Foundations.LibANTGL1
