/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HadamardBFH.T2A_BFHLemma21
import HardGapBarrier1.LandauGonek.T3A_BFMShiftedMoment
import HardGapBarrier1.HarperComb.T3B_PrimeMoments
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# companion-result Seam (c) — Core Raw-Mathlib Definitions & Prime Blocks (`F141CoreDefs`)

100% pure-Mathlib core definitions for Paper B2-3 (`companion-result`, Wave 1 Track B, `standalone-formalization`):
1. Raw-Mathlib zeta observables `W_delta`, `I_neg_half`, `M_neg_half_hor`, `J_neg_half_hor`,
   continuous and discrete averages/probabilities `P_cont`, `E_cont`, `P_disc`, `E_disc`,
   Markov inequalities (`markov_cont`, `markov_disc`), and log-scale helpers `L_T`..`V0`.
2. Exact BFH/companion-result prime-sum coefficients `g_lambda`, `a_delta`, `b_delta` wired directly to
   `w_lambda` and `ccPrimeSum` (`b_delta_mul_rpow_eq_neg_w_lambda`), plus prime blocks `P_x`,
   `Q_sq_x`, `S_x`, `P_1`, `S_1`, `Delta_P`, `P_2_x0`, `Q_sq_gt_x0`, `Q_0_mid`, `Q_r_1` and
   their exact partition identities (`P_x_sub_P_1_eq`, `Q_sq_x_eq_add`).
3. Genuine product-measure Steinhaus model (`steinhausPhaseMeasure`, `steinhausMeasure`, `E_rand`,
   `steinhausX`) with harmonic orthogonality (`integral_steinhausPhase_exp_int`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MicroWindow.SeamC

noncomputable section

/-! ## 1. Logarithmic Scales and Core Raw-Mathlib Zeta Observables -/

/-- `L_T = log T`. -/
def L_T (T : ℝ) : ℝ := Real.log T

/-- `L_2 = log (log T)`. -/
def L_2 (T : ℝ) : ℝ := Real.log (Real.log T)

/-- `L_3 = log (log (log T))`. -/
def L_3 (T : ℝ) : ℝ := Real.log (Real.log (Real.log T))

/-- `L_4 = log (log (log (log T)))`. -/
def L_4 (T : ℝ) : ℝ := Real.log (Real.log (Real.log (Real.log T)))

/-- `L_δ = log (1 / δ)`. -/
def L_delta (δ : ℝ) : ℝ := Real.log (1 / δ)

/-- Fixed-`x₀` exponent `β₀(T) = L₂(T)^{-30}`. -/
def beta0 (T : ℝ) : ℝ := (L_2 T) ^ (-(30 : ℝ))

/-- Fixed-`x₀` prime cutoff `x₀(T) = T^{β₀(T)}`. -/
def x0 (T : ℝ) : ℝ := T ^ (beta0 T)

/-- Upper Seam-(c) threshold `V₀(C₀', T) = C₀' * L₂(T) * (L₃(T) / L₄(T))²`. -/
def V0 (C0' T : ℝ) : ℝ := C0' * L_2 T * (L_3 T / L_4 T) ^ 2

/-- Log-reciprocal shifted zeta observable `W_δ(t) = log (‖ζ(1/2 + δ + i t)‖⁻¹)`. -/
def W_delta (δ t : ℝ) : ℝ :=
  Real.log (‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)

lemma W_delta_eq_neg_log (δ t : ℝ) :
    W_delta δ t = -Real.log ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  unfold W_delta
  exact Real.log_inv _

/-- Continuous critical `k = 1/2` negative moment `I_{-1/2}(δ, T)`. -/
def I_neg_half (δ T : ℝ) : ℝ :=
  (1 / T) * ∫ t in T..(2 * T),
    ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹

/-- Discrete horizontal `k = 1/2` negative moment `M_{-1/2}^{hor}(T; δ)` over zeros in `(T, 2T]`. -/
def M_neg_half_hor (T δ : ℝ) : ℝ :=
  ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
    (Zeta23.zeroMult ρ : ℝ) * ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹

/-- Weighted discrete horizontal moment `J_{-1/2}^{hor}(T; δ) = δ * M_{-1/2}^{hor}(T; δ)`. -/
def J_neg_half_hor (T δ : ℝ) : ℝ :=
  δ * M_neg_half_hor T δ

/-- Continuous probability on `[T, 2T]`: `P_cont T E = (1 / T) * vol([T, 2T] ∩ E)`. -/
def P_cont (T : ℝ) (E : Set ℝ) : ℝ :=
  (1 / T) * (MeasureTheory.volume ({t ∈ Set.Icc T (2 * T) | t ∈ E})).toReal

/-- Continuous expectation on `[T, 2T]`: `E_cont T f = (1 / T) * ∫_{T}^{2T} f(t) dt`. -/
def E_cont (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in Set.Icc T (2 * T), f t

/-- Discrete probability over zeros in `(T, 2T]` weighted by multiplicity. -/
def P_disc (T : ℝ) (E : Set ℝ) : ℝ :=
  (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset.filter (fun ρ => ρ.im ∈ E),
      (Zeta23.zeroMult ρ : ℝ)) / (Zeta23.Ncount T (2 * T) : ℝ)

/-- Discrete expectation over zeros in `(T, 2T]` weighted by multiplicity. -/
def E_disc (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
      (Zeta23.zeroMult ρ : ℝ) * f ρ.im) / (Zeta23.Ncount T (2 * T) : ℝ)

lemma P_cont_nonneg {T : ℝ} (hT : 0 < T) (E : Set ℝ) : 0 ≤ P_cont T E := by
  unfold P_cont; positivity

lemma P_cont_mono {T : ℝ} (hT : 0 < T) {E₁ E₂ : Set ℝ} (hsub : E₁ ⊆ E₂) :
    P_cont T E₁ ≤ P_cont T E₂ := by
  unfold P_cont
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hfin : MeasureTheory.volume ({t ∈ Set.Icc T (2 * T) | t ∈ E₂}) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun _ h => h.1)
  exact ENNReal.toReal_mono hfin (measure_mono fun t ht => ⟨ht.1, hsub ht.2⟩)

lemma P_cont_union_le {T : ℝ} (hT : 0 < T) (E₁ E₂ : Set ℝ) :
    P_cont T (E₁ ∪ E₂) ≤ P_cont T E₁ + P_cont T E₂ := by
  unfold P_cont
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hfin1 : MeasureTheory.volume ({t ∈ Set.Icc T (2 * T) | t ∈ E₁}) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun _ h => h.1)
  have hfin2 : MeasureTheory.volume ({t ∈ Set.Icc T (2 * T) | t ∈ E₂}) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun _ h => h.1)
  have hsub : {t ∈ Set.Icc T (2 * T) | t ∈ E₁ ∪ E₂} ⊆
      {t ∈ Set.Icc T (2 * T) | t ∈ E₁} ∪ {t ∈ Set.Icc T (2 * T) | t ∈ E₂} := by
    intro t ht; rcases ht.2 with h1 | h2
    · exact Or.inl ⟨ht.1, h1⟩
    · exact Or.inr ⟨ht.1, h2⟩
  calc (volume {t ∈ Set.Icc T (2 * T) | t ∈ E₁ ∪ E₂}).toReal
      ≤ (volume ({t ∈ Set.Icc T (2 * T) | t ∈ E₁} ∪ {t ∈ Set.Icc T (2 * T) | t ∈ E₂})).toReal :=
        ENNReal.toReal_mono (measure_union_lt_top hfin1.lt_top hfin2.lt_top).ne (measure_mono hsub)
    _ ≤ (volume {t ∈ Set.Icc T (2 * T) | t ∈ E₁} + volume {t ∈ Set.Icc T (2 * T) | t ∈ E₂}).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) (measure_union_le _ _)
    _ = _ := ENNReal.toReal_add hfin1 hfin2

lemma P_cont_iUnion_finset_le {ι : Type*} (s : Finset ι) {T : ℝ} (hT : 0 < T) (E : ι → Set ℝ) :
    P_cont T (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P_cont T (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [P_cont]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
      ext x; simp
    rw [heq]
    exact (P_cont_union_le hT _ _).trans (add_le_add le_rfl ih)

lemma P_disc_nonneg (T : ℝ) (E : Set ℝ) : 0 ≤ P_disc T E := by
  unfold P_disc
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma P_disc_mono (T : ℝ) {E₁ E₂ : Set ℝ} (hsub : E₁ ⊆ E₂) :
    P_disc T E₁ ≤ P_disc T E₂ := by
  unfold P_disc
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hρ).1, hsub (Finset.mem_filter.mp hρ).2⟩

lemma P_disc_union_le (T : ℝ) (E₁ E₂ : Set ℝ) :
    P_disc T (E₁ ∪ E₂) ≤ P_disc T E₁ + P_disc T E₂ := by
  unfold P_disc
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set Z := (Zeta23.zerosIn_finite T (2 * T)).toFinset
  set A := Z.filter (fun ρ => ρ.im ∈ E₁)
  set B := Z.filter (fun ρ => ρ.im ∈ E₂)
  have hsub : Z.filter (fun ρ => ρ.im ∈ E₁ ∪ E₂) ⊆ A ∪ B := by
    intro ρ hρ
    obtain ⟨hZ, hmem⟩ := Finset.mem_filter.mp hρ
    rw [Finset.mem_union]
    rcases hmem with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hZ, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hZ, h2⟩)
  have hunion : ∑ ρ ∈ A ∪ B, (Zeta23.zeroMult ρ : ℝ) ≤
      (∑ ρ ∈ A, (Zeta23.zeroMult ρ : ℝ)) + ∑ ρ ∈ B, (Zeta23.zeroMult ρ : ℝ) := by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun ρ => (Zeta23.zeroMult ρ : ℝ))
    have hnn : 0 ≤ ∑ ρ ∈ A ∩ B, (Zeta23.zeroMult ρ : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans hunion
  convert hle using 1
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

lemma P_disc_iUnion_finset_le {ι : Type*} (s : Finset ι) (T : ℝ) (E : ι → Set ℝ) :
    P_disc T (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P_disc T (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [P_disc]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
      ext x; simp
    rw [heq]
    exact (P_disc_union_le T _ _).trans (add_le_add le_rfl ih)

/-- Continuous Markov inequality on `[T, 2T]` for any nonnegative integrable `f`. -/
lemma markov_cont {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf_nn : ∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Icc T (2 * T)) volume) {E : Set ℝ}
    (hE_meas : MeasurableSet {t ∈ Set.Icc T (2 * T) | t ∈ E})
    {a : ℝ} (ha : 0 < a) (hge : ∀ t ∈ Set.Icc T (2 * T), t ∈ E → a ≤ f t) :
    P_cont T E ≤ E_cont T f / a := by
  unfold P_cont E_cont
  have hS_sub : {t ∈ Set.Icc T (2 * T) | t ∈ E} ⊆ Set.Icc T (2 * T) := fun _ h => h.1
  have hfin : volume {t ∈ Set.Icc T (2 * T) | t ∈ E} ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hS_sub)
  have hstep1 : a * (volume {t ∈ Set.Icc T (2 * T) | t ∈ E}).toReal ≤
      ∫ t in {t ∈ Set.Icc T (2 * T) | t ∈ E}, f t := by
    calc a * (volume {t ∈ Set.Icc T (2 * T) | t ∈ E}).toReal
        = ∫ _ in {t ∈ Set.Icc T (2 * T) | t ∈ E}, a := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      _ ≤ ∫ t in {t ∈ Set.Icc T (2 * T) | t ∈ E}, f t :=
          setIntegral_mono_on (integrableOn_const hfin) (hf_int.mono_set hS_sub) hE_meas
            fun t ht => hge t ht.1 ht.2
  have hstep2 : ∫ t in {t ∈ Set.Icc T (2 * T) | t ∈ E}, f t ≤ ∫ t in Set.Icc T (2 * T), f t :=
    setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Icc hf_nn)
      (Filter.Eventually.of_forall hS_sub)
  have hcomb : a * (volume {t ∈ Set.Icc T (2 * T) | t ∈ E}).toReal ≤ ∫ t in Set.Icc T (2 * T), f t :=
    hstep1.trans hstep2
  rw [le_div_iff₀ ha, mul_assoc, mul_comm _ a, ← mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- Discrete Markov inequality over zeros in `(T, 2T]`. -/
lemma markov_disc (T : ℝ) {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t)
    {E : Set ℝ} {a : ℝ} (ha : 0 < a) (hge : ∀ t ∈ E, a ≤ f t) :
    P_disc T E ≤ E_disc T f / a := by
  unfold P_disc E_disc
  set Z := (Zeta23.zerosIn_finite T (2 * T)).toFinset
  have hsum : a * ∑ ρ ∈ Z.filter (fun ρ => ρ.im ∈ E), (Zeta23.zeroMult ρ : ℝ) ≤
      ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * f ρ.im := by
    rw [Finset.mul_sum]
    calc ∑ ρ ∈ Z.filter (fun ρ => ρ.im ∈ E), a * (Zeta23.zeroMult ρ : ℝ)
        ≤ ∑ ρ ∈ Z.filter (fun ρ => ρ.im ∈ E), (Zeta23.zeroMult ρ : ℝ) * f ρ.im :=
          Finset.sum_le_sum fun ρ hρ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (hge ρ.im (Finset.mem_filter.mp hρ).2) (Nat.cast_nonneg _)
      _ ≤ ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * f ρ.im :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun ρ _ _ => mul_nonneg (Nat.cast_nonneg _) (hf_nn ρ.im)
  by_cases hN : (Zeta23.Ncount T (2 * T) : ℝ) = 0
  · simp [hN]
  · have hNpos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hN)
    rw [div_div, div_le_div_iff₀ hNpos (mul_pos hNpos ha)]
    have hmul := mul_le_mul_of_nonneg_left hsum hNpos.le
    linarith

/-! ## 2. Exact companion-result/BFH Prime-Sum Coefficients & Blocks Wired to `w_lambda` -/

/-- Rescaled Carneiro–Chandee weight `g_lambda lam u = exp (lam * u) * w_lambda lam u`. -/
def g_lambda (lam u : ℝ) : ℝ :=
  u * ∑' j : ℕ, w_lambda_term lam u j

/-- BFH coefficient `a_delta n x δ` matching `2610.27591v1` Lemma 2.1. -/
def a_delta (n : ℕ) (x δ : ℝ) : ℝ :=
  if 2 ≤ n ∧ (n : ℝ) ≤ x then
    g_lambda (δ * Real.log x) (Real.log (n : ℝ) / Real.log x) / Real.log (n : ℝ)
  else 0

/-- BFH prime-sum coefficient `b_delta n x δ = -Λ(n) * a_delta n x δ`. -/
def b_delta (n : ℕ) (x δ : ℝ) : ℝ :=
  -(ArithmeticFunction.vonMangoldt n) * a_delta n x δ

lemma g_lambda_mul_exp_neg (lam u : ℝ) :
    g_lambda lam u * Real.exp (-(lam * u)) = w_lambda lam u := by
  unfold g_lambda w_lambda; ring

/-- Exact identity wiring `b_delta` directly to `w_lambda` in `T2A_BFHLemma21.ccPrimeSum`! -/
lemma b_delta_mul_rpow_eq_neg_w_lambda {n : ℕ} {x δ : ℝ} (hn : 2 ≤ n) (hnx : (n : ℝ) ≤ x) :
    b_delta n x δ * (n : ℝ) ^ (-δ) =
      -(ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        w_lambda (δ * Real.log x) (Real.log (n : ℝ) / Real.log x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_gt1 : 1 < x := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hL : Real.log x ≠ 0 := (Real.log_pos hx_gt1).ne'
  have hpow : (n : ℝ) ^ (-δ) = Real.exp (-(δ * Real.log x * (Real.log (n : ℝ) / Real.log x))) := by
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1
    field_simp [hL]
  unfold b_delta a_delta
  have hcond : 2 ≤ n ∧ (n : ℝ) ≤ x := ⟨hn, hnx⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [hpow]
  calc -(Λ n) * (g_lambda (δ * Real.log x) (Real.log (n : ℝ) / Real.log x) / Real.log (n : ℝ)) *
        Real.exp (-(δ * Real.log x * (Real.log (n : ℝ) / Real.log x)))
      = -(Λ n / Real.log (n : ℝ)) *
          (g_lambda (δ * Real.log x) (Real.log (n : ℝ) / Real.log x) *
            Real.exp (-(δ * Real.log x * (Real.log (n : ℝ) / Real.log x)))) := by ring
    _ = -(Λ n / Real.log (n : ℝ)) *
          w_lambda (δ * Real.log x) (Real.log (n : ℝ) / Real.log x) := by
        rw [g_lambda_mul_exp_neg]

lemma b_delta_prime_mul_rpow {p : ℕ} {x δ : ℝ} (hp : Nat.Prime p) (hpx : (p : ℝ) ≤ x) :
    b_delta p x δ * (p : ℝ) ^ (-δ) =
      -w_lambda (δ * Real.log x) (Real.log (p : ℝ) / Real.log x) := by
  rw [b_delta_mul_rpow_eq_neg_w_lambda hp.two_le hpx, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [div_self hlp]; ring

lemma b_delta_prime_sq_mul_rpow {p : ℕ} {x δ : ℝ} (hp : Nat.Prime p) (hpx : (p : ℝ) ^ 2 ≤ x) :
    b_delta (p ^ 2) x δ * ((p : ℝ) ^ 2) ^ (-δ) =
      -(1 / 2 : ℝ) * w_lambda (δ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) := by
  have hp2_ge2 : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
  have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ x := by simpa [Nat.cast_pow] using hpx
  have h := b_delta_mul_rpow_eq_neg_w_lambda (n := p ^ 2) (x := x) (δ := δ) hp2_ge2 hp2_le
  rw [Nat.cast_pow] at h
  rw [h, ArithmeticFunction.vonMangoldt_apply_pow (by omega : 2 ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Real.log_pow]
  have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hdiv : Real.log (p : ℝ) / ((2 : ℕ) * Real.log (p : ℝ)) = 1 / 2 := by
    push_cast; field_simp [hlp]
  rw [hdiv]; push_cast; ring

/-- Complex Dirichlet coefficient for a prime `p` at cutoff `x` and shift `δ`:
`c_prime x δ p = b_delta p x δ * p^{-δ} = -w_{δ log x}(log p / log x)`. -/
def c_prime (x δ : ℝ) (p : ℕ) : ℂ :=
  ((b_delta p x δ * (p : ℝ) ^ (-δ) : ℝ) : ℂ)

/-- Complex Dirichlet coefficient for a prime square `p²` at cutoff `x` and shift `δ`:
`c_primeSq x δ p = b_delta (p²) x δ * p^{-2δ} = -(1/2) w_{δ log x}(2 log p / log x)`. -/
def c_primeSq (x δ : ℝ) (p : ℕ) : ℂ :=
  ((b_delta (p ^ 2) x δ * ((p : ℝ) ^ 2) ^ (-δ) : ℝ) : ℂ)

/-- Prime set `p ≤ x` as a `Finset ℕ`. -/
def primeSet (x : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime

/-- Prime interval `(y, z]` as a `Finset ℕ`. -/
def primeIoc (y z : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime

lemma primeSet_prime (x : ℝ) : ∀ p ∈ primeSet x, Nat.Prime p :=
  fun _ hp => (Finset.mem_filter.mp hp).2

lemma primeIoc_prime (y z : ℝ) : ∀ p ∈ primeIoc y z, Nat.Prime p :=
  fun _ hp => (Finset.mem_filter.mp hp).2

/-- Full prime polynomial `P_x(δ, s) = ∑_{p ≤ x} b_δ(p; x) p^{-δ} p^{-s}`. -/
def P_x (x δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeSet x, c_prime x δ p * (p : ℂ) ^ (-s)

/-- Full prime-square polynomial `Q_{sq,x}(δ, s) = ∑_{p ≤ √x} b_δ(p²; x) p^{-2δ} (p²)^{-s}`. -/
def Q_sq_x (x δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeSet (Real.sqrt x), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)

/-- Real-part BFH prime sum `S_x(δ, t) = Re (P_x(δ, 1/2 + it) + Q_{sq,x}(δ, 1/2 + it))`. -/
def S_x (x δ t : ℝ) : ℝ :=
  (P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
    Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re

/-- Fixed-`x₀` prime polynomial `P_1(T, δ, s) = P_{x₀(T)}(δ, s)`. -/
def P_1 (T δ : ℝ) (s : ℂ) : ℂ :=
  P_x (x0 T) δ s

/-- Real part `S_1(T, δ, t) = Re P_1(T, δ, 1/2 + i t)`. -/
def S_1 (T δ t : ℝ) : ℝ :=
  (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re

/-- Coefficient-difference polynomial `ΔP(T, x, δ, s)` on `p ≤ x₀(T)`. -/
def Delta_P (T x δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeSet (x0 T), (c_prime x δ p - c_prime (x0 T) δ p) * (p : ℂ) ^ (-s)

/-- Small prime-square polynomial `P_2(T, x, δ, s)` on `p ≤ x₀(T)`. -/
def P_2_x0 (T x δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeSet (x0 T), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)

/-- Tail prime-square polynomial `Q_{sq}^{>x₀}(T, x, δ, s)` on `x₀(T) < p ≤ √x`. -/
def Q_sq_gt_x0 (T x δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeIoc (x0 T) (Real.sqrt x), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)

/-- Mid-range prime block `Q_0^{mid}(T, x, W, δ, s)` on `x₀(T) < p ≤ T^{1/W}`. -/
def Q_0_mid (T x W δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeIoc (x0 T) (T ^ (1 / W)), c_prime x δ p * (p : ℂ) ^ (-s)

/-- Dyadic-exponent prime block `Q_r^{(1)}(T, x, W, δ, r, s)` on `T^{r/W} < p ≤ T^{(r+1)/W}`. -/
def Q_r_1 (T x W δ : ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W)),
    c_prime x δ p * (p : ℂ) ^ (-s)

/-- Exact identity matching `P_x` to `ccPrimePoly` from `T3B_PrimeMomentsPart1B`. -/
lemma P_x_eq_ccPrimePoly {x δ : ℝ} (hx : 2 ≤ x) (s : ℂ) :
    P_x x δ s = ccPrimePoly x (δ * Real.log x) s := by
  unfold P_x ccPrimePoly primeSet c_prime
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr := (Finset.mem_filter.mp hp).2
  have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
    (Nat.floor_le (by linarith))
  rw [b_delta_prime_mul_rpow hpr hpx]

/-- Exact identity matching `Q_sq_x` to `ccPrimeSqPoly` from `T3B_PrimeMomentsPart1B`. -/
lemma Q_sq_x_eq_ccPrimeSqPoly {x δ : ℝ} (hx : 2 ≤ x) (s : ℂ) :
    Q_sq_x x δ s = ccPrimeSqPoly x (δ * Real.log x) s := by
  unfold Q_sq_x ccPrimeSqPoly primeSet c_primeSq
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr := (Finset.mem_filter.mp hp).2
  have hp_le : (p : ℝ) ≤ Real.sqrt x :=
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      (Nat.floor_le (Real.sqrt_nonneg _))
  have hp2_le : (p : ℝ) ^ 2 ≤ x := by
    calc (p : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 2
      _ = x := Real.sq_sqrt (by linarith)
  rw [b_delta_prime_sq_mul_rpow hpr hp2_le]
  congr 1; push_cast; ring

/-- Exact partition of `P_x - P_1` into `Delta_P + Q_0_mid + ∑_{r=1}^{J-1} Q_r_1`. -/
theorem P_x_sub_P_1_eq {T W δ : ℝ} {J : ℕ} (hT : 1 < T) (hW : 0 < W) (hJ : 1 ≤ J)
    (hx0 : 2 ≤ x0 T) (hx0_le : x0 T ≤ T ^ (1 / W)) (s : ℂ) :
    P_x (T ^ ((J : ℝ) / W)) δ s - P_1 T δ s =
      Delta_P T (T ^ ((J : ℝ) / W)) δ s +
      Q_0_mid T (T ^ ((J : ℝ) / W)) W δ s +
      ∑ r ∈ Finset.Ico 1 J, Q_r_1 T (T ^ ((J : ℝ) / W)) W δ r s := by
  set x := T ^ ((J : ℝ) / W)
  have hx1_le : T ^ (1 / W) ≤ x :=
    Real.rpow_le_rpow_of_exponent_le hT.le (div_le_div_of_nonneg_right (by exact_mod_cast hJ) hW.le)
  have hx0_x : x0 T ≤ x := hx0_le.trans hx1_le
  have hpart1 : primeSet x = primeSet (x0 T) ∪ primeIoc (x0 T) x := by
    ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    have hfl : ⌊x0 T⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hx0_x
    have hfl2 : 2 ≤ ⌊x0 T⌋₊ := Nat.le_floor hx0
    constructor
    · rintro ⟨⟨h2, hle⟩, hp⟩
      by_cases h : p ≤ ⌊x0 T⌋₊
      · exact Or.inl ⟨⟨h2, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
    · rintro (⟨⟨h2, hle⟩, hp⟩ | ⟨⟨hgt, hle⟩, hp⟩)
      · exact ⟨⟨h2, hle.trans hfl⟩, hp⟩
      · exact ⟨⟨by omega, hle⟩, hp⟩
  have hd1 : Disjoint (primeSet (x0 T)) (primeIoc (x0 T) x) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hblocks : ∀ m : ℕ, 1 ≤ m →
      primeIoc (T ^ (1 / W)) (T ^ ((m : ℝ) / W)) =
        (Finset.Ico 1 m).biUnion (fun r => primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W))) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [primeIoc]
      · have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.biUnion_insert, ← ih (by omega)]
        ext p
        simp only [primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        have hfl1 : ⌊T ^ (1 / W)⌋₊ ≤ ⌊T ^ ((m : ℝ) / W)⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT.le
            (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ m)) hW.le))
        have hfl2 : ⌊T ^ ((m : ℝ) / W)⌋₊ ≤ ⌊T ^ (((m + 1 : ℕ) : ℝ) / W)⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT.le
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hW.le))
        constructor
        · rintro ⟨⟨hgt, hle⟩, hp⟩
          by_cases h : p ≤ ⌊T ^ ((m : ℝ) / W)⌋₊
          · exact Or.inr ⟨⟨hgt, h⟩, hp⟩
          · exact Or.inl ⟨⟨by omega, hle⟩, hp⟩
        · rintro (⟨⟨hgt, hle⟩, hp⟩ | ⟨⟨hgt, hle⟩, hp⟩)
          · exact ⟨⟨lt_of_le_of_lt hfl1 hgt, hle⟩, hp⟩
          · exact ⟨⟨hgt, hle.trans hfl2⟩, hp⟩
  have hpart2 : primeIoc (x0 T) x =
      primeIoc (x0 T) (T ^ (1 / W)) ∪ primeIoc (T ^ (1 / W)) x := by
    ext p; simp only [primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    have hfl1 : ⌊x0 T⌋₊ ≤ ⌊T ^ (1 / W)⌋₊ := Nat.floor_mono hx0_le
    have hfl2 : ⌊T ^ (1 / W)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hx1_le
    constructor
    · rintro ⟨⟨hgt, hle⟩, hp⟩
      by_cases h : p ≤ ⌊T ^ (1 / W)⌋₊
      · exact Or.inl ⟨⟨hgt, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
    · rintro (⟨⟨hgt, hle⟩, hp⟩ | ⟨⟨hgt, hle⟩, hp⟩)
      · exact ⟨⟨hgt, hle.trans hfl2⟩, hp⟩
      · exact ⟨⟨lt_of_le_of_lt hfl1 hgt, hle⟩, hp⟩
  have hd2 : Disjoint (primeIoc (x0 T) (T ^ (1 / W))) (primeIoc (T ^ (1 / W)) x) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hpw : Set.PairwiseDisjoint (Finset.Ico 1 J : Set ℕ)
      (fun r => primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W))) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    have a := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1
    have b := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfl : ⌊T ^ (((r₁ + 1 : ℕ) : ℝ) / W)⌋₊ ≤ ⌊T ^ ((r₂ : ℝ) / W)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT.le
          (div_le_div_of_nonneg_right (by exact_mod_cast hlt) hW.le))
      omega
    · have hfl : ⌊T ^ (((r₂ + 1 : ℕ) : ℝ) / W)⌋₊ ≤ ⌊T ^ ((r₁ : ℝ) / W)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT.le
          (div_le_div_of_nonneg_right (by exact_mod_cast hgt) hW.le))
      omega
  unfold P_x P_1 Delta_P Q_0_mid Q_r_1
  change (∑ p ∈ primeSet x, c_prime x δ p * (p : ℂ) ^ (-s)) -
      (∑ p ∈ primeSet (x0 T), c_prime (x0 T) δ p * (p : ℂ) ^ (-s)) = _
  rw [hpart1, Finset.sum_union hd1, hpart2, Finset.sum_union hd2, hblocks J hJ,
    Finset.sum_biUnion hpw]
  have hsub : (∑ p ∈ primeSet (x0 T), c_prime x δ p * (p : ℂ) ^ (-s)) -
      (∑ p ∈ primeSet (x0 T), c_prime (x0 T) δ p * (p : ℂ) ^ (-s)) =
      ∑ p ∈ primeSet (x0 T), (c_prime x δ p - c_prime (x0 T) δ p) * (p : ℂ) ^ (-s) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linear_combination hsub

/-- Exact partition of `Q_sq_x` into `P_2_x0 + Q_sq_gt_x0` whenever `2 ≤ x₀(T) ≤ √x`. -/
theorem Q_sq_x_eq_add {T x δ : ℝ} (hx0 : 2 ≤ x0 T) (hx0_sq : x0 T ≤ Real.sqrt x) (s : ℂ) :
    Q_sq_x x δ s = P_2_x0 T x δ s + Q_sq_gt_x0 T x δ s := by
  have hpart : primeSet (Real.sqrt x) = primeSet (x0 T) ∪ primeIoc (x0 T) (Real.sqrt x) := by
    ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    have hfl : ⌊x0 T⌋₊ ≤ ⌊Real.sqrt x⌋₊ := Nat.floor_mono hx0_sq
    have hfl2 : 2 ≤ ⌊x0 T⌋₊ := Nat.le_floor hx0
    constructor
    · rintro ⟨⟨h2, hle⟩, hp⟩
      by_cases h : p ≤ ⌊x0 T⌋₊
      · exact Or.inl ⟨⟨h2, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
    · rintro (⟨⟨h2, hle⟩, hp⟩ | ⟨⟨hgt, hle⟩, hp⟩)
      · exact ⟨⟨h2, hle.trans hfl⟩, hp⟩
      · exact ⟨⟨by omega, hle⟩, hp⟩
  have hd : Disjoint (primeSet (x0 T)) (primeIoc (x0 T) (Real.sqrt x)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  unfold Q_sq_x P_2_x0 Q_sq_gt_x0
  rw [hpart, Finset.sum_union hd]

/-! ## 3. Genuine Product-Measure Steinhaus Model (`E_rand`) -/

/-- Normalized Lebesgue probability measure on `[0, 2π]` for one Steinhaus phase `θ_p`. -/
def steinhausPhaseMeasure : Measure ℝ :=
  (ENNReal.ofReal (1 / (2 * Real.pi))) • MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))

instance : IsProbabilityMeasure steinhausPhaseMeasure := by
  refine ⟨?_⟩
  unfold steinhausPhaseMeasure
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hpi, ENNReal.ofReal_one]

/-- Independent Steinhaus product probability measure on `(p : P) → ℝ`. -/
def steinhausMeasure (P : Finset ℕ) : Measure (P → ℝ) :=
  Measure.pi (fun _ : P => steinhausPhaseMeasure)

instance (P : Finset ℕ) : IsProbabilityMeasure (steinhausMeasure P) := by
  unfold steinhausMeasure; infer_instance

/-- Steinhaus expectation `E_r[F]` with respect to independent uniform phases `θ_p ∈ [0, 2π]`. -/
def E_rand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset ℕ) (F : (P → ℝ) → E) : E :=
  ∫ θ : P → ℝ, F θ ∂(steinhausMeasure P)

/-- Steinhaus random variable `X(p)(θ) = exp(i θ_p)` for `p ∈ P`. -/
def steinhausX {P : Finset ℕ} (p : P) (θ : P → ℝ) : ℂ :=
  Complex.exp ((θ p : ℂ) * Complex.I)

lemma norm_steinhausX {P : Finset ℕ} (p : P) (θ : P → ℝ) : ‖steinhausX p θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (θ p)

/-- Orthogonality of harmonics on `[0, 2π]`: `∫ exp(i k θ) dμ = 1` if `k = 0`, else `0`. -/
lemma integral_steinhausPhase_exp_int (k : ℤ) :
    ∫ θ : ℝ, Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) ∂steinhausPhaseMeasure =
      if k = 0 then 1 else 0 := by
  unfold steinhausPhaseMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    field_simp [hpi]
  · simp only [hk, ↓reduceIte]
    have hk_ne : ((k : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (t : ℂ)) / ((k : ℂ) * Complex.I))
          (Complex.exp (((k : ℝ) * x : ℝ) * Complex.I)) x := fun x _ => by
      have hlin : HasDerivAt (fun t : ℝ => ((k : ℂ) * Complex.I) * (t : ℂ)) ((k : ℂ) * Complex.I) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ((k : ℂ) * Complex.I)
      have hexp := (hlin.cexp).div_const ((k : ℂ) * Complex.I)
      have hval : Complex.exp (((k : ℂ) * Complex.I) * (x : ℂ)) * ((k : ℂ) * Complex.I) / ((k : ℂ) * Complex.I) =
          Complex.exp (((k : ℝ) * x : ℝ) * Complex.I) := by
        rw [mul_div_cancel_right₀ _ hk_ne]
        congr 1; push_cast; ring
      rwa [hval] at hexp
    have hcont : Continuous (fun t : ℝ => Complex.exp (((k : ℝ) * t : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have h2pi : Complex.exp (((k : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show ((k : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, mul_zero]

end

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness: exact `b_delta`–`w_lambda` bridge at `p = 2, x = 4, δ = 1`,
and Steinhaus harmonic orthogonality at `k = 0, 1`. -/
example :
    b_delta 2 4 1 * (2 : ℝ) ^ (-(1 : ℝ)) = -w_lambda (1 * Real.log 4) (Real.log 2 / Real.log 4) ∧
    (∫ θ : ℝ, Complex.exp (((0 : ℤ) * θ : ℝ) * Complex.I) ∂steinhausPhaseMeasure = 1) ∧
    (∫ θ : ℝ, Complex.exp (((1 : ℤ) * θ : ℝ) * Complex.I) ∂steinhausPhaseMeasure = 0) :=
  ⟨b_delta_prime_mul_rpow Nat.prime_two (by norm_num),
   by simp,
   by have h := integral_steinhausPhase_exp_int 1; simpa using h⟩

end MicroWindow.SeamC
