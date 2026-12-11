/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part6
import HardGapBarrier1.ShellLowerBound.T3D_TotientSecondMoment

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Gap-Chain Parameter Arithmetic)

Pure elementary real-arithmetic lemmas powering the MR16 gap-chain parameter selection in
`T3D_MR_Prop1.lean`:
1. `factorial_ge_div_three_pow`: `(n / 3)^n ≤ n!`.
2. `exists_factorial_dominates`: `∀ A ≥ 1, δ > 0, ∃ D ≥ 2, 2 D A^D / D! ≤ δ`.
3. `sum_inv_sq_range_le_two`: `∑ j < N, 1 / (j + 1)^2 ≤ 2`.
4. `mrB`, `mrG`, `mrU`, `mrV`: the super-exponential MR16 gap-chain log-endpoints and their
   uniform domination lemma `mrU_dominates_all` (`(mrB M₀ (j+1))^8 * (mrG α (j+1))^8 * K₀ ≤ mrU j`)
   for all `j : ℕ`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real

/-- Elementary Stirling-type lower bound `((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ)` for all `n : ℕ`. -/
lemma factorial_ge_div_three_pow (n : ℕ) : ((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hstep : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ 3 := by
          have h1 : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) = 1 + 1 / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']
          rw [h1]
          have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
          rw [← Real.exp_nat_mul] at h2
          have h3 : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_pos.ne'
          rw [h3] at h2
          linarith [Real.exp_one_lt_d9]
        have hrew : (((k + 1 : ℕ) : ℝ) / 3) ^ (k + 1) =
            (((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / 3) ^ k) := by
          rw [pow_succ', ← mul_pow]; congr 2; field_simp [hk_pos.ne']
        rw [hrew, Nat.factorial_succ, Nat.cast_mul]
        calc (((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / 3) ^ k)
            ≤ (((k + 1 : ℕ) : ℝ) / 3) * (3 * (k.factorial : ℝ)) := by
              gcongr
          _ = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by ring

/-- Factorial dominance: for any `A ≥ 1` and `δ > 0`, `∃ D ≥ 2, 2 D A^D / D! ≤ δ`. -/
lemma exists_factorial_dominates {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ D : ℕ, 2 ≤ D ∧ 2 * (D : ℝ) * A ^ D / (D.factorial : ℝ) ≤ δ := by
  set K : ℕ := ⌈4 * A⌉₊ + 2
  have hK_ge2 : 2 ≤ K := by omega
  have hK_ge4A : 4 * A ≤ (K : ℝ) := by
    have : 4 * A ≤ (⌈4 * A⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [K]; push_cast; linarith
  have hdecay_gen : ∀ (K₀ : ℕ), 4 * A ≤ (K₀ : ℝ) → ∀ m : ℕ, A ^ (K₀ + m) / ((K₀ + m).factorial : ℝ) ≤
      (A ^ K₀ / (K₀.factorial : ℝ)) * (1 / 4 : ℝ) ^ m := by
    intro K₀ hK₀ m; induction m with
    | zero => simp
    | succ j ih =>
        have hstep : K₀ + (j + 1) = (K₀ + j) + 1 := by omega
        rw [hstep, pow_succ, Nat.factorial_succ, mul_comm ((K₀ + j) + 1), Nat.cast_mul, mul_div_mul_comm, pow_succ]
        have hratio : A / (((K₀ + j) + 1 : ℕ) : ℝ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          push_cast; linarith
        have hfac_pos : (0 : ℝ) < ((K₀ + j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hA_nn : 0 ≤ A := by linarith
        have hlhs_nn : 0 ≤ A ^ (K₀ + j) / ((K₀ + j).factorial : ℝ) := div_nonneg (pow_nonneg hA_nn _) hfac_pos.le
        have hrat_nn : 0 ≤ A / (((K₀ + j) + 1 : ℕ) : ℝ) := div_nonneg hA_nn (by positivity)
        have hmul := mul_le_mul ih hratio hrat_nn (le_trans hlhs_nn ih)
        rw [mul_assoc] at hmul
        exact hmul
  have hdecay := hdecay_gen K hK_ge4A
  have h2pow : ∀ m : ℕ, (m + 1 : ℝ) ≤ (2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ j ih =>
        rw [pow_succ]; push_cast
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        linarith
  set C₀ : ℝ := 2 * ((K : ℝ) + 1) * (A ^ K / (K.factorial : ℝ))
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  let m : ℕ := ⌈C₀ / δ⌉₊ + 1
  refine ⟨K + m, by omega, ?_⟩
  have hm_ge : C₀ / δ ≤ (2 : ℝ) ^ m := by
    have h1 : C₀ / δ ≤ (m : ℝ) := by
      have := Nat.le_ceil (C₀ / δ); dsimp only [m]; push_cast; linarith
    linarith [h2pow m]
  have hlin_m : ((K + m : ℕ) : ℝ) * (1 / 4 : ℝ) ^ m ≤ ((K : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
    have h1 : ((K + m : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * ((m : ℝ) + 1) := by
      push_cast; nlinarith
    have h2 : ((m : ℝ) + 1) * (1 / 4 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m := by
      have hpow : (1 / 4 : ℝ) ^ m = ((1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ m) := by
        rw [← mul_pow]; norm_num
      rw [hpow, ← mul_assoc]
      have h3 : ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m ≤ 1 := by
        rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
        exact h2pow m
      exact mul_le_of_le_one_left (by positivity) h3
    calc ((K + m : ℕ) : ℝ) * (1 / 4 : ℝ) ^ m
        ≤ (((K : ℝ) + 1) * ((m : ℝ) + 1)) * (1 / 4 : ℝ) ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((K : ℝ) + 1) * (((m : ℝ) + 1) * (1 / 4 : ℝ) ^ m) := by ring
      _ ≤ ((K : ℝ) + 1) * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc 2 * ((K + m : ℕ) : ℝ) * A ^ (K + m) / ((K + m).factorial : ℝ)
      = 2 * ((K + m : ℕ) : ℝ) * (A ^ (K + m) / ((K + m).factorial : ℝ)) := by ring
    _ ≤ 2 * ((K + m : ℕ) : ℝ) * ((A ^ K / (K.factorial : ℝ)) * (1 / 4 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (hdecay m) (by positivity)
    _ = 2 * (A ^ K / (K.factorial : ℝ)) * (((K + m : ℕ) : ℝ) * (1 / 4 : ℝ) ^ m) := by ring
    _ ≤ 2 * (A ^ K / (K.factorial : ℝ)) * (((K : ℝ) + 1) * (1 / 2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hlin_m (by positivity)
    _ = C₀ / (2 : ℝ) ^ m := by dsimp only [C₀]; rw [one_div, inv_pow]; ring
    _ ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ hδ).mp hm_ge
        linarith

/-- Shifted reciprocal-square sum bound `∑ j ∈ Finset.range N, 1 / (j + 1)^2 ≤ 2`. -/
lemma sum_inv_sq_range_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  have heq : ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 =
      ∑ n ∈ Finset.Ioc 0 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
    refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_Ioc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
    · intro j₁ _ j₂ _ h; dsimp only at h; omega
    · intro n hn; have hI := Finset.mem_Ioc.mp hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro _ _; rfl
  rw [heq]; exact sum_Ioc_zero_inv_sq_le_two N

/-- Elementary geometric tail bound `∑ j ∈ Finset.range N, (1 / 3)^((j + 1)) ≤ 1`. -/
lemma sum_geom_third_le_one (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 3 : ℝ) ^ (j + 1) ≤ 1 := by
  induction N with
  | zero => simp
  | succ k ih =>
      have hexact : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 3 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ n) := by
        intro n; induction n with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ]; ring
      rw [hexact (k + 1)]
      linarith [show (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (k + 1) by positivity]

/-- Exponential growth beats any fixed power: for `x ≥ 0` and `k : ℕ`, `x^k ≤ k! * exp x`. -/
lemma pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx k
  rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm] at h

/-- MR16 gap-chain base ratio `B(j) = exp(M₀ * (j + 1)^2)`. -/
noncomputable def mrB (M₀ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (M₀ * ((j + 1 : ℕ) : ℝ) ^ 2)

/-- MR16 gap-chain gap multiplier `g(j) = 100 * (j + 3)^2 / α_max`. -/
noncomputable def mrG (α_max : ℝ) (j : ℕ) : ℝ :=
  100 * ((j + 3 : ℕ) : ℝ) ^ 2 / α_max

/-- MR16 gap-chain recursive log-left-endpoint `u(j)`. -/
noncomputable def mrU (M₀ α_max u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | j + 1 => mrG α_max j * mrB M₀ j * mrU M₀ α_max u₀ j

/-- MR16 gap-chain log-right-endpoint `v(j) = B(j) * u(j)`. -/
noncomputable def mrV (M₀ α_max u₀ : ℝ) (j : ℕ) : ℝ :=
  mrB M₀ j * mrU M₀ α_max u₀ j

lemma mrB_ge_exp_sixty {M₀ : ℝ} (hM₀ : 60 ≤ M₀) (j : ℕ) : Real.exp 60 ≤ mrB M₀ j := by
  unfold mrB
  refine Real.exp_le_exp.mpr ?_
  have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j + 1))
  nlinarith

lemma mrB_mono {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : mrB M₀ j₁ ≤ mrB M₀ j₂ := by
  unfold mrB; refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hM₀)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : j₁ + 1 ≤ j₂ + 1)) 2

lemma mrG_mono {α_max : ℝ} (hα : 0 < α_max) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : mrG α_max j₁ ≤ mrG α_max j₂ := by
  unfold mrG; refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hα.le
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : j₁ + 3 ≤ j₂ + 3)) 2

lemma mrG_ge_one {α_max : ℝ} (hα : 0 < α_max) (hα1 : α_max ≤ 1) (j : ℕ) : 100 ≤ mrG α_max j := by
  unfold mrG; rw [le_div_iff₀ hα]
  have hj : (1 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j + 3))
  nlinarith

lemma mrU_ge_two_pow {M₀ α_max u₀ : ℝ} (hM₀ : 60 ≤ M₀) (hα : 0 < α_max) (hα1 : α_max ≤ 1)
    (hu₀ : 1 ≤ u₀) (j : ℕ) : (2 : ℝ) ^ j * u₀ ≤ mrU M₀ α_max u₀ j := by
  induction j with
  | zero => simp [mrU]
  | succ k ih =>
      simp only [mrU, pow_succ]
      have hG := mrG_ge_one hα hα1 k
      have hB : 2 ≤ mrB M₀ k := by
        have := mrB_ge_exp_sixty hM₀ k
        have h2 : (2 : ℝ) ≤ Real.exp 60 := by linarith [Real.add_one_le_exp (60 : ℝ)]
        linarith
      have hprod : 2 ≤ mrG α_max k * mrB M₀ k := by nlinarith
      calc (2 : ℝ) ^ k * 2 * u₀ = 2 * ((2 : ℝ) ^ k * u₀) := by ring
        _ ≤ (mrG α_max k * mrB M₀ k) * mrU M₀ α_max u₀ k := mul_le_mul hprod ih (by positivity) (by positivity)

lemma mrU_mono {M₀ α_max u₀ : ℝ} (hM₀ : 60 ≤ M₀) (hα : 0 < α_max) (hα1 : α_max ≤ 1)
    (hu₀ : 1 ≤ u₀) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : mrU M₀ α_max u₀ j₁ ≤ mrU M₀ α_max u₀ j₂ := by
  induction j₂ with
  | zero =>
      have : j₁ = 0 := by omega
      subst this; exact le_rfl
  | succ k ih =>
      by_cases heq : j₁ = k + 1
      · subst heq; exact le_rfl
      · have h1 := ih (by omega)
        have hstep : mrU M₀ α_max u₀ k ≤ mrU M₀ α_max u₀ (k + 1) := by
          simp only [mrU]
          have hG := mrG_ge_one hα hα1 k
          have hB : 1 ≤ mrB M₀ k := by linarith [mrB_ge_exp_sixty hM₀ k, Real.add_one_le_exp (60 : ℝ)]
          have hu_nn : 0 ≤ mrU M₀ α_max u₀ k := le_trans (by positivity) (mrU_ge_two_pow hM₀ hα hα1 hu₀ k)
          have hGB : 1 ≤ mrG α_max k * mrB M₀ k := by nlinarith
          nlinarith
        exact h1.trans hstep

/-- **Uniform Super-Exponential Domination (`mrU_dominates_all`):**
Once `u₀ ≥ (mrB M₀ 26)^12 * (mrG α_max 26)^12 * K₀`, we have
`(mrB M₀ (j + 1))^12 * (mrG α_max (j + 1))^12 * K₀ ≤ mrU M₀ α_max u₀ j` for EVERY `j : ℕ`! -/
theorem mrU_dominates_all {M₀ α_max u₀ K₀ : ℝ} (hM₀ : 60 ≤ M₀) (hα : 0 < α_max) (hα1 : α_max ≤ 1)
    (hK₀ : 1 ≤ K₀) (hu₀_ge : (mrB M₀ 26) ^ 12 * (mrG α_max 26) ^ 12 * K₀ ≤ u₀) (j : ℕ) :
    (mrB M₀ (j + 1)) ^ 12 * (mrG α_max (j + 1)) ^ 12 * K₀ ≤ mrU M₀ α_max u₀ j := by
  have hu₀_ge1 : 1 ≤ u₀ := by
    have hB : 1 ≤ mrB M₀ 26 := by linarith [mrB_ge_exp_sixty hM₀ 26, Real.add_one_le_exp (60 : ℝ)]
    have hG : 1 ≤ mrG α_max 26 := by linarith [mrG_ge_one hα hα1 26]
    have h1 : 1 ≤ (mrB M₀ 26) ^ 12 := one_le_pow₀ hB
    have h2 : 1 ≤ (mrG α_max 26) ^ 12 := one_le_pow₀ hG
    have h12 : 1 ≤ (mrB M₀ 26) ^ 12 * (mrG α_max 26) ^ 12 := by nlinarith
    nlinarith
  induction j with
  | zero =>
      simp only [mrU]
      have hB : mrB M₀ 1 ≤ mrB M₀ 26 := mrB_mono (by linarith) (by omega)
      have hG : mrG α_max 1 ≤ mrG α_max 26 := mrG_mono hα (by omega)
      have h1 : (mrB M₀ 1) ^ 12 * (mrG α_max 1) ^ 12 * K₀ ≤ (mrB M₀ 26) ^ 12 * (mrG α_max 26) ^ 12 * K₀ := by
        have hBp : 0 ≤ mrB M₀ 1 := by unfold mrB; positivity
        have hGp : 0 ≤ mrG α_max 1 := by unfold mrG; positivity
        gcongr
      exact h1.trans hu₀_ge
  | succ k ih =>
      by_cases hk25 : k < 25
      · have hB : mrB M₀ (k + 2) ≤ mrB M₀ 26 := mrB_mono (by linarith) (by omega)
        have hG : mrG α_max (k + 2) ≤ mrG α_max 26 := mrG_mono hα (by omega)
        have h1 : (mrB M₀ (k + 2)) ^ 12 * (mrG α_max (k + 2)) ^ 12 * K₀ ≤ (mrB M₀ 26) ^ 12 * (mrG α_max 26) ^ 12 * K₀ := by
          have hBp : 0 ≤ mrB M₀ (k + 2) := by unfold mrB; positivity
          have hGp : 0 ≤ mrG α_max (k + 2) := by unfold mrG; positivity
          gcongr
        have hu : u₀ ≤ mrU M₀ α_max u₀ (k + 1) := mrU_mono hM₀ hα hα1 hu₀_ge1 (Nat.zero_le _)
        exact (h1.trans hu₀_ge).trans hu
      · have hk_ge25 : 25 ≤ k := by omega
        simp only [mrU]
        have hB_step : (mrB M₀ (k + 2)) ^ 12 ≤ mrB M₀ k * (mrB M₀ (k + 1)) ^ 12 := by
          unfold mrB
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hk_r : (25 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge25
          have hpoly : 12 * (((k : ℝ) + 2 + 1) ^ 2) ≤ ((k : ℝ) + 1) ^ 2 + 12 * (((k : ℝ) + 1 + 1) ^ 2) := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hpoly (by linarith : 0 ≤ M₀)
          push_cast; linarith
        have hG_step : (mrG α_max (k + 2)) ^ 12 ≤ mrG α_max k * (mrG α_max (k + 1)) ^ 12 := by
          have hratio : mrG α_max (k + 2) ≤ 2 * mrG α_max (k + 1) := by
            unfold mrG
            rw [mul_div_assoc', div_le_div_iff_of_pos_right hα]
            have hk_r : (25 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge25
            push_cast; nlinarith
          have hpow : (mrG α_max (k + 2)) ^ 12 ≤ 4096 * (mrG α_max (k + 1)) ^ 12 := by
            calc (mrG α_max (k + 2)) ^ 12 ≤ (2 * mrG α_max (k + 1)) ^ 12 :=
                  pow_le_pow_left₀ (by unfold mrG; positivity) hratio 12
              _ = 4096 * (mrG α_max (k + 1)) ^ 12 := by rw [mul_pow]; norm_num
          have hG_ge4096 : 4096 ≤ mrG α_max k := by
            unfold mrG; rw [le_div_iff₀ hα]
            have hk_r : (25 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge25
            push_cast; nlinarith
          exact hpow.trans (mul_le_mul_of_nonneg_right hG_ge4096 (by unfold mrG; positivity))
        calc (mrB M₀ (k + 2)) ^ 12 * (mrG α_max (k + 2)) ^ 12 * K₀
            ≤ (mrB M₀ k * (mrB M₀ (k + 1)) ^ 12) * (mrG α_max k * (mrG α_max (k + 1)) ^ 12) * K₀ := by
              have : 0 ≤ mrB M₀ (k + 2) := by unfold mrB; positivity
              have : 0 ≤ mrG α_max (k + 2) := by unfold mrG; positivity
              have : 0 ≤ mrB M₀ k := by unfold mrB; positivity
              have : 0 ≤ mrB M₀ (k + 1) := by unfold mrB; positivity
              gcongr
          _ = mrG α_max k * mrB M₀ k * ((mrB M₀ (k + 1)) ^ 12 * (mrG α_max (k + 1)) ^ 12 * K₀) := by ring
          _ ≤ mrG α_max k * mrB M₀ k * mrU M₀ α_max u₀ k := by
              have : 0 ≤ mrG α_max k := by unfold mrG; positivity
              have : 0 ≤ mrB M₀ k := by unfold mrB; positivity
              gcongr

/-- Non-vacuity witness for `T3D_MR_Prop1Chain`. -/
example : ((3 : ℝ) / 3) ^ 3 ≤ ((3 : ℕ).factorial : ℝ) :=
  factorial_ge_div_three_pow 3

end HardGapBarrier1.ShellLowerBound
