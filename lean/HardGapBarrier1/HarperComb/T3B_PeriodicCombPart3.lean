/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PeriodicCombPart2
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Track 3B — Joint Continuity of `harperMajorantTotal` for Fubini (`T3B_PeriodicCombPart3`)

Proves joint continuity of `(α, τ) ↦ harperMajorantTotal 1 C_sl C_maj T₀ α τ` on the compact
rectangle `[0, 1/4] × [T₀, 2 T₀]` (`continuousOn_harperMajorantTotal_prod`), enabling the exact
Fubini interchange `MeasureTheory.integral_integral_swap` in `T3B_PeriodicComb`:
1. Uniform Weierstrass M-test (`continuousOn_tsum`) for `α ↦ w_lambda (α * L + lambda_unit) u`.
2. Propagation through `ccPrimeCoeff`, `ccPrimeSqCoeff`, `multPow`, `blockExpCoeff`,
   `blockHomCoeff`, `sqHomCoeff`, `dirichletConv`, `multiExpCoeff`, and `dirichletPolyAt`.
3. `continuousOn_harperMajorantTotal_prod` on `Set.Icc 0 (1 / 4) ×ˢ Set.Icc T₀ (2 * T₀)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1 HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Continuity of `w_lambda` and Carneiro–Chandee Coefficients in `α` -/

/-- Uniform Weierstrass M-test: `α ↦ w_lambda (α * L + lambda_unit) u` is continuous on `[0, 1/4]`
for every `L > 0` and `u ∈ (0, 1]`. -/
lemma continuousOn_w_lambda_Icc {L u : ℝ} (hL : 0 < L) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ContinuousOn (fun α : ℝ => w_lambda (α * L + lambda_unit) u) (Set.Icc (0 : ℝ) (1 / 4)) := by
  unfold w_lambda
  have hpref : ContinuousOn (fun α : ℝ => u * Real.exp (-((α * L + lambda_unit) * u)))
      (Set.Icc (0 : ℝ) (1 / 4)) := by fun_prop
  refine hpref.mul ?_
  set q := Real.exp (-lambda_unit)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [lambda_unit_pos])
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hsum_j : Summable (fun j : ℕ => ((j : ℝ) + 1) * q ^ j) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
    have h0 := summable_geometric_of_lt_one hq0 hq1
    refine (h1.add h0).congr fun j => by simp [add_mul]
  let bound : ℕ → ℝ := fun j => (1 / u + 1) * (((j : ℝ) + 1) * q ^ j)
  have hbound_sum : Summable bound := hsum_j.mul_left (1 / u + 1)
  refine continuousOn_tsum (u := bound) (fun j => ?_) hbound_sum (fun j α hα => ?_)
  · unfold w_lambda_term; fun_prop
  · unfold w_lambda_term
    have hlam : lambda_unit ≤ α * L + lambda_unit := by nlinarith [hα.1]
    have hlam_pos : 0 < α * L + lambda_unit := lt_of_lt_of_le lambda_unit_pos hlam
    have hexp_le : Real.exp (-((α * L + lambda_unit) * (j : ℝ))) ≤ q ^ j := by
      have hqj : q ^ j = Real.exp (-(lambda_unit * (j : ℝ))) := by
        simp only [q, ← Real.exp_nat_mul]; congr 1; ring
      rw [hqj]
      exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    have hterm1 : 0 ≤ 1 / (u + (j : ℝ)) := by positivity
    have hterm1_le : 1 / (u + (j : ℝ)) ≤ 1 / u :=
      one_div_le_one_div_of_le hu0 (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hterm2 : 0 ≤ Real.exp (-(2 * (α * L + lambda_unit) * (1 - u))) / ((j : ℝ) + 2 - u) := by
      have hden : 0 < (j : ℝ) + 2 - u := by linarith [Nat.cast_nonneg (α := ℝ) j]
      positivity
    have hterm2_le : Real.exp (-(2 * (α * L + lambda_unit) * (1 - u))) / ((j : ℝ) + 2 - u) ≤ 1 := by
      have hnum : Real.exp (-(2 * (α * L + lambda_unit) * (1 - u))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hden : 1 ≤ (j : ℝ) + 2 - u := by linarith [Nat.cast_nonneg (α := ℝ) j]
      exact div_le_one_of_le₀ (hnum.trans hden) (by linarith)
    have habs_diff : |1 / (u + (j : ℝ)) - Real.exp (-(2 * (α * L + lambda_unit) * (1 - u))) / ((j : ℝ) + 2 - u)| ≤
        1 / u + 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1),
      abs_of_pos (Real.exp_pos _)]
    calc ((j : ℝ) + 1) * Real.exp (-((α * L + lambda_unit) * (j : ℝ))) *
          |1 / (u + (j : ℝ)) - Real.exp (-(2 * (α * L + lambda_unit) * (1 - u))) / ((j : ℝ) + 2 - u)|
        ≤ ((j : ℝ) + 1) * q ^ j * (1 / u + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) habs_diff
            (abs_nonneg _) (by positivity)
      _ = bound j := by simp only [bound]; ring

lemma continuousOn_ccPrimeCoeff_Icc {x : ℝ} {p : ℕ} (hx : 2 ≤ x) (hp2 : 2 ≤ p)
    (hpx : (p : ℝ) ≤ x) :
    ContinuousOn (fun α : ℝ => ccPrimeCoeff x α p) (Set.Icc (0 : ℝ) (1 / 4)) := by
  have hx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hu0 : 0 < Real.log (p : ℝ) / Real.log x := div_pos (Real.log_pos hp_gt1) hx_pos
  have hu1 : Real.log (p : ℝ) / Real.log x ≤ 1 :=
    (div_le_one hx_pos).mpr (Real.log_le_log (by linarith) hpx)
  unfold ccPrimeCoeff
  exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_w_lambda_Icc hx_pos hu0 hu1).neg

lemma continuousOn_ccPrimeSqCoeff_Icc {x : ℝ} {p : ℕ} (hx : 2 ≤ x) (hp2 : 2 ≤ p)
    (hp_sq : (p : ℝ) ≤ Real.sqrt x) :
    ContinuousOn (fun α : ℝ => ccPrimeSqCoeff x α p) (Set.Icc (0 : ℝ) (1 / 4)) := by
  have hx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log x := div_pos (by linarith [Real.log_pos hp_gt1]) hx_pos
  have hu1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
    rw [div_le_one hx_pos]
    have hsq : (p : ℝ) ^ 2 ≤ x := by nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ x)]
    have hlog : Real.log ((p : ℝ) ^ 2) ≤ Real.log x := Real.log_le_log (by positivity) hsq
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  unfold ccPrimeSqCoeff
  exact Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_w_lambda_Icc hx_pos hu0 hu1).div_const 2).neg

/-! ## 2. Continuity Propagation Through Block Polynomials -/

private lemma continuousOn_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x => ∏ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_complex {ι : Type*} {β : Type*} [TopologicalSpace β]
    (s : Finset ι) {f : ι → β → ℂ} {t : Set β}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_real {ι : Type*} {β : Type*} [TopologicalSpace β]
    (s : Finset ι) {f : ι → β → ℝ} {t : Set β}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_multPow {P : Finset ℕ} {c : ℝ → ℕ → ℂ} {t : Set ℝ}
    (hc : ∀ p ∈ P, ContinuousOn (fun α => c α p) t) {n : ℕ} (hn : isSmoothOn P n) :
    ContinuousOn (fun α => multPow (c α) n) t := by
  unfold multPow
  exact continuousOn_finset_prod _ fun p hp => (hc p (hn.2 p hp)).pow _

private lemma continuousOn_blockExpCoeff {P : Finset ℕ} (k : ℝ) (R : ℕ) {c : ℝ → ℕ → ℂ} {t : Set ℝ}
    (hc : ∀ p ∈ P, ContinuousOn (fun α => c α p) t) (n : ℕ) :
    ContinuousOn (fun α => blockExpCoeff P k R (c α) n) t := by
  unfold blockExpCoeff
  by_cases hcond : isSmoothOn P n ∧ n.primeFactorsList.length ≤ R
  · simp only [hcond, and_self, ↓reduceIte]
    exact (continuousOn_const.mul (continuousOn_multPow hc hcond.1)).mul continuousOn_const
  · simp only [hcond, ↓reduceIte]; exact continuousOn_const

private lemma continuousOn_blockHomCoeff {P : Finset ℕ} (m : ℕ) {c : ℝ → ℕ → ℂ} {t : Set ℝ}
    (hc : ∀ p ∈ P, ContinuousOn (fun α => c α p) t) (n : ℕ) :
    ContinuousOn (fun α => blockHomCoeff P m (c α) n) t := by
  unfold blockHomCoeff
  by_cases hcond : isSmoothOn P n ∧ n.primeFactorsList.length = m
  · simp only [hcond, and_self, ↓reduceIte]
    exact (continuousOn_const.mul (continuousOn_multPow hc hcond.1)).mul continuousOn_const
  · simp only [hcond, ↓reduceIte]; exact continuousOn_const

private lemma continuousOn_sqHomCoeff {P : Finset ℕ} (m : ℕ) {c : ℝ → ℕ → ℂ} {t : Set ℝ}
    (hc : ∀ p ∈ P, ContinuousOn (fun α => c α p) t) (n : ℕ) :
    ContinuousOn (fun α => sqHomCoeff P m (c α) n) t := by
  unfold sqHomCoeff
  by_cases hcond : ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m
  · simp only [hcond, ↓reduceIte]
    obtain ⟨q, rfl, hsm, _⟩ := hcond
    have hsq : Nat.sqrt (q ^ 2) = q := by rw [sq]; exact Nat.sqrt_eq q
    rw [hsq]
    exact (continuousOn_const.mul (continuousOn_multPow hc hsm)).mul continuousOn_const
  · simp only [hcond, ↓reduceIte]; exact continuousOn_const

private lemma continuousOn_dirichletConv {a b : ℝ → ℕ → ℂ} {t : Set ℝ}
    (ha : ∀ n, ContinuousOn (fun α => a α n) t) (hb : ∀ n, ContinuousOn (fun α => b α n) t) (n : ℕ) :
    ContinuousOn (fun α => dirichletConv (a α) (b α) n) t := by
  unfold dirichletConv
  exact continuousOn_finset_sum_complex _ fun d _ => (ha d).mul (hb (n / d))

private lemma continuousOn_multiExpCoeff {B : ℕ → Finset ℕ} (k : ℝ) (R : ℕ → ℕ)
    {c : ℝ → ℕ → ℂ} {t : Set ℝ} (ℓ : ℕ)
    (hc : ∀ i < ℓ, ∀ p ∈ B i, ContinuousOn (fun α => c α p) t) :
    ∀ n, ContinuousOn (fun α => multiExpCoeff B k R (c α) ℓ n) t := by
  induction ℓ with
  | zero => intro n; simp only [multiExpCoeff]; exact continuousOn_const
  | succ ℓ ih =>
    intro n
    simp only [multiExpCoeff]
    exact continuousOn_dirichletConv
      (ih fun i hi => hc i (Nat.lt_succ_of_lt hi))
      (continuousOn_blockExpCoeff k (R ℓ) (hc ℓ (Nat.lt_succ_self ℓ))) n

private lemma continuousOn_dirichletPolyAt_prod (X : ℕ) {a : ℝ → ℕ → ℂ} {s₁ s₂ : Set ℝ}
    (ha : ∀ n ∈ Finset.Icc 1 X, ContinuousOn (fun α => a α n) s₁) :
    ContinuousOn
      (fun p : ℝ × ℝ => dirichletPolyAt X (a p.1) (((1 / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I))
      (s₁ ×ˢ s₂) := by
  unfold dirichletPolyAt
  refine continuousOn_finset_sum_complex _ fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : n ≠ 0)
  have h1 : ContinuousOn (fun p : ℝ × ℝ => a p.1 n) (s₁ ×ˢ s₂) :=
    (ha n hn).comp continuousOn_fst (fun p hp => hp.1)
  have h2 : Continuous (fun p : ℝ × ℝ => (n : ℂ) ^ (-((((1 / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))) := by
    simp_rw [Complex.cpow_def_of_ne_zero hn0]; fun_prop
  exact h1.mul h2.continuousOn

/-! ## 3. Joint Continuity of `harperMajorantTotal` on `[0, 1/4] × [T₀, 2 T₀]` -/

private lemma continuousOn_harperSqMajorantAt_prod {C_sl C_maj T₀ : ℝ}
    (hL : HarperLargeT 1 C_sl C_maj T₀) (ℓ : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => harperSqMajorantAt 1 T₀ p.1 ℓ p.2)
      (Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc T₀ (2 * T₀)) := by
  have hT := hL.hT_ee1
  have hx2 := hL.hcutoff_ge2 ℓ
  have hcc_B : ∀ (B : ℕ → Finset ℕ), (∀ i, B i ⊆ harperBlock T₀ i) →
      ∀ i < ℓ + 1, ∀ p ∈ B i, ContinuousOn (fun α => ccPrimeCoeff (harperCutoff T₀ ℓ) α p) (Set.Icc 0 (1 / 4)) := by
    intro B hB i hi p hp
    have hp_in : p ∈ (Finset.range (ℓ + 1)).biUnion (harperBlock T₀) :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hB i hp⟩
    rw [harperBlock_biUnion_eq hT ℓ] at hp_in
    have hmem := Finset.mem_filter.mp hp_in
    exact continuousOn_ccPrimeCoeff_Icc hx2 hmem.2.two_le
      ((by exact_mod_cast (Finset.mem_Icc.mp hmem.1).2 : (p : ℝ) ≤ _).trans (Nat.floor_le (by linarith)))
  have hcc_sq : ∀ m, ∀ p ∈ sqShell (harperCutoff T₀ ℓ) m,
      ContinuousOn (fun α => ccPrimeSqCoeff (harperCutoff T₀ ℓ) α p) (Set.Icc 0 (1 / 4)) := by
    intro m p hp
    have hmem := Finset.mem_filter.mp hp
    have hsq : (p : ℝ) ≤ Real.sqrt (harperCutoff T₀ ℓ) :=
      (by exact_mod_cast ((Finset.mem_Ioc.mp hmem.1).2.trans (min_le_right _ _)) : (p : ℝ) ≤ _).trans
        (Nat.floor_le (Real.sqrt_nonneg _))
    exact continuousOn_ccPrimeSqCoeff_Icc hx2 hmem.2.two_le hsq
  unfold harperSqMajorantAt
  refine ((continuousOn_const.mul ((continuousOn_dirichletPolyAt_prod (harperExpTotalLen 1 T₀ ℓ)
    (a := fun α => harperExpCoeff 1 T₀ α ℓ)
    (s₁ := Set.Icc (0 : ℝ) (1 / 4)) (s₂ := Set.Icc T₀ (2 * T₀)) fun n _ =>
      continuousOn_multiExpCoeff 1 (harperR 1 T₀) (ℓ + 1)
        (hcc_B (harperBlock T₀) (fun _ => Finset.Subset.rfl)) n).norm.pow 2)).add
    (continuousOn_finset_sum_real _ fun m _ =>
      (continuousOn_const.mul ((continuousOn_dirichletPolyAt_prod
        (harperExpTotalLen 1 T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        (a := fun α => dirichletConv (harperExpAboveCoeff 1 T₀ α ℓ m)
          (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α)))
        (s₁ := Set.Icc (0 : ℝ) (1 / 4)) (s₂ := Set.Icc T₀ (2 * T₀)) fun n _ =>
          continuousOn_dirichletConv
            (continuousOn_multiExpCoeff 1 (harperR 1 T₀) (ℓ + 1)
              (hcc_B _ (fun _ => Finset.filter_subset _ _)))
            (continuousOn_sqHomCoeff (sqSmallR m) (hcc_sq m)) n).norm.pow 2)).div_const _)).add
    (continuousOn_finset_sum_real _ fun m _ =>
      ((continuousOn_const.mul (continuousOn_dirichletPolyAt_prod (harperExpTotalLen (2 * 1) T₀ ℓ)
        (a := fun α => harperExpCoeff (2 * 1) T₀ α ℓ)
        (s₁ := Set.Icc (0 : ℝ) (1 / 4)) (s₂ := Set.Icc T₀ (2 * T₀)) fun n _ =>
          continuousOn_multiExpCoeff (2 * 1) (harperR (2 * 1) T₀) (ℓ + 1)
            (hcc_B (harperBlock T₀) (fun _ => Finset.Subset.rfl)) n).norm).mul
        (continuousOn_dirichletPolyAt_prod ((2 ^ (2 * (m + 1))) ^ sqLargeR 1 T₀ m)
          (a := fun α => sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) (sqLargeR 1 T₀ m)
            (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α))
          (s₁ := Set.Icc (0 : ℝ) (1 / 4)) (s₂ := Set.Icc T₀ (2 * T₀)) fun n _ =>
            continuousOn_sqHomCoeff (sqLargeR 1 T₀ m) (hcc_sq m) n).norm).div_const _)

/-- Joint continuity of `(α, τ) ↦ harperMajorantTotal 1 C_sl C_maj T₀ α τ` on the compact rectangle
`[0, 1/4] × [T₀, 2 T₀]`. -/
theorem continuousOn_harperMajorantTotal_prod {C_sl C_maj T₀ : ℝ}
    (hCsl1 : 1 ≤ C_sl) (hL : HarperLargeT 1 C_sl C_maj T₀) :
    ContinuousOn (fun p : ℝ × ℝ => harperMajorantTotal 1 C_sl C_maj T₀ p.1 p.2)
      (Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc T₀ (2 * T₀)) := by
  have hT := hL.hT_ee1
  have hF_cont : ∀ ℓ i : ℕ, i ≤ ℓ →
      ContinuousOn (fun p : ℝ × ℝ => ‖harperF T₀ p.1 ℓ i (((1 / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖)
        (Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc T₀ (2 * T₀)) := by
    intro ℓ i hi
    refine ContinuousOn.norm ?_
    unfold harperF
    apply continuousOn_finset_sum_complex
    intro q hq
    have hq_in : q ∈ (Finset.range (ℓ + 1)).biUnion (harperBlock T₀) :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hq⟩
    rw [harperBlock_biUnion_eq hT ℓ] at hq_in
    have hmem := Finset.mem_filter.mp hq_in
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hmem.2.ne_zero
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ccPrimeCoeff (harperCutoff T₀ ℓ) p.1 q)
        (Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc T₀ (2 * T₀)) :=
      (continuousOn_ccPrimeCoeff_Icc (hL.hcutoff_ge2 ℓ) hmem.2.two_le
        ((by exact_mod_cast (Finset.mem_Icc.mp hmem.1).2 : (q : ℝ) ≤ _).trans
          (Nat.floor_le (by linarith [hL.hcutoff_ge2 ℓ])))).comp
        continuousOn_fst (fun p hp => hp.1)
    have h2 : Continuous (fun p : ℝ × ℝ => (q : ℂ) ^ (-((((1 / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))) := by
      simp_rw [Complex.cpow_def_of_ne_zero hq0]; fun_prop
    exact h1.mul h2.continuousOn
  unfold harperMajorantTotal
  refine (((continuousOn_const.mul (continuousOn_harperSqMajorantAt_prod hL _)).add
    (continuousOn_finset_sum_real _ fun j _ =>
      continuousOn_finset_sum_real _ fun ℓ hℓ =>
        (continuousOn_const.mul (((hF_cont ℓ j (Finset.mem_Ico.mp hℓ).1).pow _).div_const _)).mul
          (continuousOn_harperSqMajorantAt_prod hL _))).add
    (continuousOn_const.mul (continuousOn_finset_sum_real _ fun ℓ _ =>
      ((hF_cont ℓ 0 (Nat.zero_le ℓ)).pow _).div_const _))).add
    (continuousOn_finset_sum_real _ fun V hV => ?_)
  have hV_mem := Finset.mem_Icc.mp hV
  have hV_ge2 : 2 ≤ V := by
    have h1 : (1000 : ℝ) ≤ s0V0 1 T₀ / 2 := le_trans (le_max_left _ _) hL.hV0_big
    have hfl : 2 ≤ ⌊s0V0 1 T₀⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have hV_le : (V : ℝ) ≤ s0VMax C_sl T₀ + 2 := by
    have hceil : (⌈s0VMax C_sl T₀⌉₊ : ℝ) < s0VMax C_sl T₀ + 1 := by
      refine Nat.ceil_lt_add_one ?_
      unfold s0VMax
      have hlogT : 0 < Real.log T₀ := Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)])
      have hll : 0 < Real.log (Real.log T₀) := by linarith [hL.hll_ge2]
      positivity
    have h1 : (V : ℝ) ≤ (⌈s0VMax C_sl T₀⌉₊ : ℝ) := by exact_mod_cast hV_mem.2
    linarith
  have hxV2 : 2 ≤ s0Cutoff C_sl T₀ V := by
    have hTpos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
    have hlogT : 0 < Real.log T₀ := Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)])
    have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
    have h4 : 4 ≤ 4 * C_sl * Real.log T₀ / (V : ℝ) :=
      hL.hVmax_cut.trans (div_le_div_of_nonneg_left (by positivity) hVpos hV_le)
    have hcut : Real.exp 4 ≤ s0Cutoff C_sl T₀ V := by
      unfold s0Cutoff
      rw [Real.rpow_def_of_pos hTpos]
      exact Real.exp_le_exp.mpr (by linarith [show Real.log T₀ * (4 * C_sl / (V : ℝ)) = 4 * C_sl * Real.log T₀ / (V : ℝ) by ring])
    have h2e4 : (2 : ℝ) ≤ Real.exp 4 := (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by norm_num))
    linarith
  have hcc_V : ∀ p ∈ s0PrimeBlock C_sl T₀ V,
      ContinuousOn (fun α => ccPrimeCoeff (s0Cutoff C_sl T₀ V) α p) (Set.Icc 0 (1 / 4)) := fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    exact continuousOn_ccPrimeCoeff_Icc hxV2 hmem.2.two_le
      ((by exact_mod_cast (Finset.mem_Icc.mp hmem.1).2 : (p : ℝ) ≤ _).trans (Nat.floor_le (by linarith)))
  have hcc_Vsq : ∀ p ∈ s0SqTailBlock C_sl T₀ V,
      ContinuousOn (fun α => ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α p) (Set.Icc 0 (1 / 4)) := fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    exact continuousOn_ccPrimeSqCoeff_Icc hxV2 hmem.2.two_le
      ((by exact_mod_cast (Finset.mem_Ioc.mp hmem.1).2 : (p : ℝ) ≤ _).trans (Nat.floor_le (Real.sqrt_nonneg _)))
  have hA := ((continuousOn_dirichletPolyAt_prod (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
      (a := fun α => blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeCoeff (s0Cutoff C_sl T₀ V) α))
      (s₁ := Set.Icc (0 : ℝ) (1 / 4)) (s₂ := Set.Icc T₀ (2 * T₀))
      fun n _ => continuousOn_blockHomCoeff (s0Power C_sl V) hcc_V n).norm.pow 2).div_const
      (((V : ℝ) / 4) ^ (2 * s0Power C_sl V))
  have hB := ((continuousOn_dirichletPolyAt_prod (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
      (a := fun α => sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α))
      (s₁ := Set.Icc (0 : ℝ) (1 / 4)) (s₂ := Set.Icc T₀ (2 * T₀))
      fun n _ => continuousOn_sqHomCoeff (s0Power C_sl V) hcc_Vsq n).norm.pow 2).div_const
      (((V : ℝ) / 8) ^ (2 * s0Power C_sl V))
  exact continuousOn_const.mul (hA.add hB)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `continuousOn_w_lambda_Icc` instantiates at `L = 1, u = 1 / 2`. -/
example : ContinuousOn (fun α : ℝ => w_lambda (α * 1 + lambda_unit) (1 / 2)) (Set.Icc (0 : ℝ) (1 / 4)) :=
  continuousOn_w_lambda_Icc one_pos (by norm_num) (by norm_num)

end HardGapBarrier1.HarperComb
