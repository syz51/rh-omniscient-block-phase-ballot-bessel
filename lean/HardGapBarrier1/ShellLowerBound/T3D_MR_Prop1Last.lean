/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Step

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 Helpers (`T3D_MR_Prop1Last`)

Provides helper lemmas for `mr16_prop1_rh`:
- `continuous_muChiPoly`: continuity of `muChiPoly χ X`
- `interval_floor_exp_props`: floor/log inequalities for `[⌊exp u⌋₊, ⌊exp (B * u)⌋₊]`
- `first_interval_decay`: `j = 0` bound from `small_first_interval_l2_bound`
- `exists_last_interval_threshold`: `j = J + 1` threshold `X_last` for `large_last_interval_l2_bound_rh`
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- `muChiPoly χ X` is continuous in `t : ℝ`. -/
lemma continuous_muChiPoly {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) :
    Continuous (muChiPoly χ X) := by
  unfold muChiPoly
  have hgen : ∀ S : Finset ℕ, (∀ n ∈ S, n ≠ 0) →
      Continuous (fun t : ℝ => ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)) := by
    intro S
    refine Finset.induction_on S (fun _ => by simpa using continuous_const) (fun a s ha ih hne => ?_)
    have hsum : (fun t : ℝ => ∑ n ∈ insert a s, ((ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)) =
        fun (t : ℝ) => (((ArithmeticFunction.moebius a : ℂ) * χ a / (a : ℂ)) * (a : ℂ) ^ (-(t : ℂ) * I)) +
          ∑ n ∈ s, ((ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) := by
      funext t; exact Finset.sum_insert ha
    rw [hsum]
    have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hne a (Finset.mem_insert_self a s))
    exact (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl ha_ne))).add
      (ih fun n hn => hne n (Finset.mem_insert_of_mem hn))
  exact hgen _ fun n hn => by have := (Finset.mem_Ioc.mp hn).1; omega

/-- For `u ≥ 10` and `B ≥ exp 60`, `P = ⌊exp u⌋₊`, `Q = ⌊exp (B * u)⌋₊` satisfy all
basic positivity, ordering, and `log(log Q / log P)` bounds. -/
lemma interval_floor_exp_props {u B : ℝ} (hu : 10 ≤ u) (hB : Real.exp 60 ≤ B) :
    4 ≤ ⌊Real.exp u⌋₊ ∧ ⌊Real.exp u⌋₊ ≤ ⌊Real.exp (B * u)⌋₊ ∧
    (1 / 2 : ℝ) * Real.exp u ≤ (⌊Real.exp u⌋₊ : ℝ) ∧ (⌊Real.exp u⌋₊ : ℝ) ≤ Real.exp u ∧
    (1 / 2 : ℝ) * Real.exp (B * u) ≤ (⌊Real.exp (B * u)⌋₊ : ℝ) ∧ (⌊Real.exp (B * u)⌋₊ : ℝ) ≤ Real.exp (B * u) ∧
    u / 2 ≤ Real.log (⌊Real.exp u⌋₊ : ℝ) ∧ Real.log (⌊Real.exp u⌋₊ : ℝ) ≤ u ∧
    (B * u) / 2 ≤ Real.log (⌊Real.exp (B * u)⌋₊ : ℝ) ∧ Real.log (⌊Real.exp (B * u)⌋₊ : ℝ) ≤ B * u ∧
    Real.log B - 1 ≤ Real.log (Real.log (⌊Real.exp (B * u)⌋₊ : ℝ) / Real.log (⌊Real.exp u⌋₊ : ℝ)) ∧
    Real.log (Real.log (⌊Real.exp (B * u)⌋₊ : ℝ) / Real.log (⌊Real.exp u⌋₊ : ℝ)) ≤ Real.log B + 1 := by
  have hB_ge2 : 2 ≤ B := by linarith [Real.add_one_le_exp (60 : ℝ)]
  have hBu : 10 ≤ B * u := by nlinarith
  have hfloor : ∀ w : ℝ, 10 ≤ w →
      4 ≤ ⌊Real.exp w⌋₊ ∧ (1 / 2 : ℝ) * Real.exp w ≤ (⌊Real.exp w⌋₊ : ℝ) ∧
      (⌊Real.exp w⌋₊ : ℝ) ≤ Real.exp w ∧ w / 2 ≤ Real.log (⌊Real.exp w⌋₊ : ℝ) ∧
      Real.log (⌊Real.exp w⌋₊ : ℝ) ≤ w := fun w hw => by
    have hexp : 11 ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
    have hfl_ge : (1 / 2 : ℝ) * Real.exp w ≤ (⌊Real.exp w⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp w)]
    have hfl_le : (⌊Real.exp w⌋₊ : ℝ) ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
    have h4 : 4 ≤ ⌊Real.exp w⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hlog_ge : w / 2 ≤ Real.log (⌊Real.exp w⌋₊ : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hfl_ge
      rw [Real.log_mul (by norm_num) (Real.exp_pos w).ne', Real.log_exp] at h1
      have hlog2 : Real.log (1 / 2 : ℝ) ≥ -1 := by
        rw [one_div, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hlog_le : Real.log (⌊Real.exp w⌋₊ : ℝ) ≤ w := by
      have h1 := Real.log_le_log (by positivity) hfl_le
      rwa [Real.log_exp] at h1
    exact ⟨h4, hfl_ge, hfl_le, hlog_ge, hlog_le⟩
  have hP := hfloor u hu
  have hQ := hfloor (B * u) hBu
  have hPQ : ⌊Real.exp u⌋₊ ≤ ⌊Real.exp (B * u)⌋₊ := Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
  have hrat_lo : B / 2 ≤ Real.log (⌊Real.exp (B * u)⌋₊ : ℝ) / Real.log (⌊Real.exp u⌋₊ : ℝ) := by
    have h1 : (B * u / 2) / u ≤ Real.log (⌊Real.exp (B * u)⌋₊ : ℝ) / Real.log (⌊Real.exp u⌋₊ : ℝ) :=
      div_le_div₀ (by positivity) hQ.2.2.2.1 (by linarith [hP.2.2.2.1]) hP.2.2.2.2
    linarith [show (B * u / 2) / u = B / 2 by field_simp [(by linarith : u ≠ 0)]]
  have hrat_hi : Real.log (⌊Real.exp (B * u)⌋₊ : ℝ) / Real.log (⌊Real.exp u⌋₊ : ℝ) ≤ 2 * B := by
    have h1 : Real.log (⌊Real.exp (B * u)⌋₊ : ℝ) / Real.log (⌊Real.exp u⌋₊ : ℝ) ≤ (B * u) / (u / 2) :=
      div_le_div₀ (by positivity) hQ.2.2.2.2 (by linarith) hP.2.2.2.1
    linarith [show (B * u) / (u / 2) = 2 * B by field_simp [(by linarith : u ≠ 0)]]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrat_pos : 0 < Real.log (⌊Real.exp (B * u)⌋₊ : ℝ) / Real.log (⌊Real.exp u⌋₊ : ℝ) :=
    div_pos (by linarith [hQ.2.2.2.1]) (by linarith [hP.2.2.2.1])
  have hll_lo : Real.log B - 1 ≤ Real.log (Real.log (⌊Real.exp (B * u)⌋₊ : ℝ) / Real.log (⌊Real.exp u⌋₊ : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hrat_lo
    rw [Real.log_div (by linarith) (by norm_num)] at h1; linarith
  have hll_hi : Real.log (Real.log (⌊Real.exp (B * u)⌋₊ : ℝ) / Real.log (⌊Real.exp u⌋₊ : ℝ)) ≤ Real.log B + 1 := by
    have h1 := Real.log_le_log hrat_pos hrat_hi
    rw [Real.log_mul (by norm_num) (by linarith)] at h1; linarith
  exact ⟨hP.1, hPQ, hP.2.1, hP.2.2.1, hQ.2.1, hQ.2.2.1, hP.2.2.2.1, hP.2.2.2.2,
    hQ.2.2.2.1, hQ.2.2.2.2, hll_lo, hll_hi⟩

/-- First-interval (`j = 0`) decay bound turning `small_first_interval_l2_bound` into `≤ ε₀`. -/
lemma first_interval_decay {P₀ Q₀ Δ₀ : ℕ} {u₀ B₀ α₀ H X C₁ ε₀ : ℝ}
    (hu₀ : 10 ≤ u₀) (hB₀ : Real.exp 60 ≤ B₀) (hα₀ : 0 < α₀) (hC₁ : 0 < C₁) (hε₀ : 0 < ε₀)
    (hΔ₀ : 1 ≤ Δ₀) (hH : 16 ≤ H) (hXH : H ^ 2 ≤ X)
    (hP₀ : P₀ = ⌊Real.exp u₀⌋₊) (hQ₀ : Q₀ = ⌊Real.exp (B₀ * u₀)⌋₊)
    (hBu₀ : B₀ * u₀ = (1 / 2 : ℝ) * Real.log H)
    (hdom : 48 * C₁ * ((Δ₀ : ℝ) ^ 2) * B₀ ^ 2 * (4 / α₀) ^ 2 + 1 / ε₀ ≤ (5 / 4 : ℝ) * α₀ * u₀) :
    C₁ * ((bucketCount P₀ Q₀ Δ₀ : ℝ) ^ 2) * (P₀ : ℝ) ^ (-2 * α₀) *
      (((X / H + 2) + 1) * (3 * (Q₀ : ℝ)) / X + 2) ≤ ε₀ := by
  have hp := interval_floor_exp_props hu₀ hB₀
  rw [← hP₀, ← hQ₀] at hp
  have hX_pos : 0 < X := by nlinarith
  have hH_pos : 0 < H := by linarith
  have hQ₀_le_sqrtH : (Q₀ : ℝ) ≤ H ^ (1 / 2 : ℝ) := by
    refine hp.2.2.2.2.2.1.trans_eq ?_
    rw [hBu₀, Real.rpow_def_of_pos hH_pos]; congr 1; ring
  have hQ₀_fac : ((X / H + 2) + 1) * (3 * (Q₀ : ℝ)) / X + 2 ≤ 6 := by
    have hsqrt_le_H : H ^ (1 / 2 : ℝ) ≤ H := by
      calc H ^ (1 / 2 : ℝ) ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = H := Real.rpow_one H
    have h1 : ((X / H + 2) + 1) * (3 * (Q₀ : ℝ)) / X = 3 * (Q₀ : ℝ) / H + 9 * (Q₀ : ℝ) / X := by
      field_simp [hX_pos.ne', hH_pos.ne']; ring
    have h2 : 3 * (Q₀ : ℝ) / H ≤ 3 := by rw [div_le_iff₀ hH_pos]; linarith
    have h3 : 9 * (Q₀ : ℝ) / X ≤ 1 := by rw [div_le_iff₀ hX_pos]; nlinarith
    linarith
  have hR₀ : (bucketCount P₀ Q₀ Δ₀ : ℝ) ≤ 2 * (Δ₀ : ℝ) * (B₀ * u₀) := by
    unfold bucketCount
    have hlog_le : Real.log ((Q₀ : ℝ) / (P₀ : ℝ)) ≤ B₀ * u₀ := by
      calc Real.log ((Q₀ : ℝ) / (P₀ : ℝ)) ≤ Real.log (Q₀ : ℝ) :=
            Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < Q₀)) (by exact_mod_cast (by omega : 0 < P₀)))
              (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ P₀)))
        _ ≤ B₀ * u₀ := hp.2.2.2.2.2.2.2.2.2.1
    have hΔr : (1 : ℝ) ≤ (Δ₀ : ℝ) := by exact_mod_cast hΔ₀
    have hB_ge2 : 2 ≤ B₀ := by linarith [Real.add_one_le_exp (60 : ℝ)]
    have hBu : 10 ≤ B₀ * u₀ := by nlinarith
    have hnn : 0 ≤ (Δ₀ : ℝ) * Real.log ((Q₀ : ℝ) / (P₀ : ℝ)) :=
      mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div (by exact_mod_cast (by omega : 0 < P₀))).mpr (by exact_mod_cast hp.2.1)))
    have hceil := (Nat.ceil_lt_add_one hnn).le
    push_cast; nlinarith [mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ (Δ₀ : ℝ))]
  have hP₀_neg : (P₀ : ℝ) ^ (-2 * α₀) ≤ Real.exp (-(3 / 2 : ℝ) * α₀ * u₀) := by
    have hP_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (by omega : 0 < P₀)
    have hlogP : (3 / 4 : ℝ) * u₀ ≤ Real.log (P₀ : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hp.2.2.1
      rw [Real.log_mul (by norm_num) (Real.exp_pos u₀).ne', Real.log_exp] at h1
      have hlog2 : Real.log (1 / 2 : ℝ) ≥ -1 := by
        rw [one_div, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [Real.rpow_def_of_pos hP_pos]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hu2 : u₀ ^ 2 ≤ 2 * (4 / α₀) ^ 2 * Real.exp ((α₀ / 4) * u₀) := by
    have h2 := pow_le_factorial_mul_exp (show 0 ≤ (α₀ / 4) * u₀ by positivity) 2
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac2, mul_pow] at h2
    have hinv : (4 / α₀) ^ 2 * (α₀ / 4) ^ 2 = 1 := by rw [← mul_pow]; field_simp [hα₀.ne']
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (4 / α₀) ^ 2 by positivity)
    linarith [show (4 / α₀) ^ 2 * ((α₀ / 4) ^ 2 * u₀ ^ 2) = u₀ ^ 2 by rw [← mul_assoc, hinv, one_mul],
      show (4 / α₀) ^ 2 * (2 * Real.exp ((α₀ / 4) * u₀)) = 2 * (4 / α₀) ^ 2 * Real.exp ((α₀ / 4) * u₀) by ring]
  set F₁ : ℝ := 48 * C₁ * ((Δ₀ : ℝ) ^ 2) * B₀ ^ 2 * (4 / α₀) ^ 2
  have hF₁_exp : F₁ ≤ Real.exp F₁ := by linarith [Real.add_one_le_exp F₁]
  have hP0_rpow_nn : 0 ≤ (P₀ : ℝ) ^ (-2 * α₀) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc C₁ * ((bucketCount P₀ Q₀ Δ₀ : ℝ) ^ 2) * (P₀ : ℝ) ^ (-2 * α₀) * (((X / H + 2) + 1) * (3 * (Q₀ : ℝ)) / X + 2)
      ≤ C₁ * (2 * (Δ₀ : ℝ) * (B₀ * u₀)) ^ 2 * Real.exp (-(3 / 2 : ℝ) * α₀ * u₀) * 6 := by gcongr
    _ = 24 * C₁ * ((Δ₀ : ℝ) ^ 2) * B₀ ^ 2 * u₀ ^ 2 * Real.exp (-(3 / 2 : ℝ) * α₀ * u₀) := by ring
    _ ≤ 24 * C₁ * ((Δ₀ : ℝ) ^ 2) * B₀ ^ 2 * (2 * (4 / α₀) ^ 2 * Real.exp ((α₀ / 4) * u₀)) *
          Real.exp (-(3 / 2 : ℝ) * α₀ * u₀) := by gcongr
    _ = F₁ * Real.exp ((α₀ / 4) * u₀) * Real.exp (-(3 / 2 : ℝ) * α₀ * u₀) := by dsimp only [F₁]; ring
    _ ≤ Real.exp F₁ * Real.exp ((α₀ / 4) * u₀) * Real.exp (-(3 / 2 : ℝ) * α₀ * u₀) := by gcongr
    _ = Real.exp (F₁ + (α₀ / 4) * u₀ + (-(3 / 2 : ℝ) * α₀ * u₀)) := by simp only [← Real.exp_add]
    _ ≤ Real.exp (-(1 / ε₀)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ ε₀ := by rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hε₀, ← one_div]; linarith [Real.add_one_le_exp (1 / ε₀)]

private lemma last_interval_U_le_one {a b X C_U : ℝ} {P Q Δ_last k_ub : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hb_le : b ≤ 1 / 4) (ha_le_b : a ≤ b)
    (hX : 10000 ≤ X) (_hP4 : 4 ≤ P) (hP_ge : (1 / 2 : ℝ) * X ^ a ≤ (P : ℝ))
    (hlogP : a * Real.log X / 2 ≤ Real.log (P : ℝ)) (hQ_le : (Q : ℝ) ≤ X ^ b)
    (hR_le : (bucketCount P Q Δ_last : ℝ) ≤ 2 * (Δ_last : ℝ) * (b * Real.log X))
    (hΔ : 1 ≤ Δ_last) (hk_ub : k_ub = ⌊2 / a⌋₊ + 1)
    (hCU_eq : C_U = 24 * (Δ_last : ℝ) * (2 + ((k_ub : ℝ) * 2) ^ 2) * (k_ub.factorial : ℝ) * (18 : ℝ) ^ k_ub)
    (hL3 : 6 * C_U * (32 / (3 * a)) ^ 3 ≤ Real.log X) :
    let R := bucketCount P Q Δ_last
    let kmax := ⌊Real.log X / Real.log (P : ℝ)⌋₊ + 1
    let α_max := a / 16
    let U_bd := (R : ℝ) * ((3 * (Q : ℝ) * X) ^ (2 * α_max)) *
        (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * (18 : ℝ) ^ kmax
    U_bd * Real.log (X + 2) / (P : ℝ) ^ (1 / 4 : ℝ) ≤ 1 := by
  intro R kmax α_max U_bd
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hCU_pos : 0 < C_U := by rw [hCU_eq]; positivity
  have hk_le : kmax ≤ k_ub := by
    rw [hk_ub]; dsimp only [kmax]
    refine Nat.succ_le_succ (Nat.floor_mono ?_)
    have h1 : Real.log X / Real.log (P : ℝ) ≤ Real.log X / (a * Real.log X / 2) :=
      div_le_div_of_nonneg_left hlogX_pos.le (by positivity) hlogP
    have h2 : Real.log X / (a * Real.log X / 2) = 2 / a := by field_simp [ha.ne', hlogX_pos.ne']
    linarith
  have hlogX2 : Real.log (X + 2) ≤ 2 * Real.log X := by
    calc Real.log (X + 2) ≤ Real.log (X * X) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log X := by rw [Real.log_mul hX_pos.ne' hX_pos.ne']; ring
  have h3QX : (3 * (Q : ℝ) * X) ^ (2 * α_max) ≤ 3 * X ^ ((5 / 32 : ℝ) * a) := by
    have h1 : 3 * (Q : ℝ) * X ≤ 3 * X ^ (1 + b) := by
      rw [Real.rpow_add hX_pos, Real.rpow_one]; nlinarith
    have h2a_le1 : 2 * α_max ≤ 1 := by dsimp only [α_max]; linarith
    have h3pow : (3 : ℝ) ^ (2 * α_max) ≤ 3 := by
      calc (3 : ℝ) ^ (2 * α_max) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2a_le1
        _ = 3 := Real.rpow_one 3
    have hexp_le : (1 + b) * (2 * α_max) ≤ (5 / 32 : ℝ) * a := by dsimp only [α_max]; nlinarith
    calc (3 * (Q : ℝ) * X) ^ (2 * α_max) ≤ (3 * X ^ (1 + b)) ^ (2 * α_max) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (3 : ℝ) ^ (2 * α_max) * (X ^ (1 + b)) ^ (2 * α_max) := Real.mul_rpow (by norm_num) (by positivity)
      _ = (3 : ℝ) ^ (2 * α_max) * X ^ ((1 + b) * (2 * α_max)) := by rw [← Real.rpow_mul hX_pos.le]
      _ ≤ 3 * X ^ ((5 / 32 : ℝ) * a) := mul_le_mul h3pow
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le) (by positivity) (by norm_num)
  have hP14 : (1 / 2 : ℝ) * X ^ ((8 / 32 : ℝ) * a) ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
    have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    calc (1 / 2 : ℝ) * X ^ ((8 / 32 : ℝ) * a)
        = (1 / 2 : ℝ) * (X ^ a) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hX_pos.le]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * (X ^ a) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = ((1 / 2 : ℝ) * X ^ a) ^ (1 / 4 : ℝ) := (Real.mul_rpow (by norm_num) (by positivity)).symm
      _ ≤ (P : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hP_ge (by norm_num)
  have hU_num : U_bd * Real.log (X + 2) ≤ (C_U / 2) * (Real.log X) ^ 2 * X ^ ((5 / 32 : ℝ) * a) := by
    have hRb : (R : ℝ) ≤ 2 * (Δ_last : ℝ) * Real.log X := hR_le.trans (by
      have : b * Real.log X ≤ Real.log X := by nlinarith
      have : (0 : ℝ) ≤ 2 * (Δ_last : ℝ) := by positivity
      nlinarith)
    have hk_r : (kmax : ℝ) ≤ (k_ub : ℝ) := Nat.cast_le.mpr hk_le
    have hfac : (kmax.factorial : ℝ) ≤ (k_ub.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hk_le)
    have h18 : (18 : ℝ) ^ kmax ≤ (18 : ℝ) ^ k_ub := pow_le_pow_right₀ (by norm_num) hk_le
    have hlogX2_nn : 0 ≤ Real.log (X + 2) := Real.log_nonneg (by linarith)
    dsimp only [U_bd]
    calc (R : ℝ) * ((3 * (Q : ℝ) * X) ^ (2 * α_max)) * (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * (18 : ℝ) ^ kmax *
          Real.log (X + 2)
        ≤ (2 * (Δ_last : ℝ) * Real.log X) * (3 * X ^ ((5 / 32 : ℝ) * a)) * (2 + ((k_ub : ℝ) * 2) ^ 2) *
            (k_ub.factorial : ℝ) * (18 : ℝ) ^ k_ub * (2 * Real.log X) := by gcongr
      _ = (C_U / 2) * (Real.log X) ^ 2 * X ^ ((5 / 32 : ℝ) * a) := by rw [hCU_eq]; ring
  have hpow3 : (Real.log X) ^ 2 / X ^ ((3 / 32 : ℝ) * a) ≤ 1 / C_U := by
    have h3 := pow_le_factorial_mul_exp (show 0 ≤ ((3 / 32 : ℝ) * a) * Real.log X by positivity) 3
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3, mul_pow] at h3
    have hexp_eq : Real.exp (((3 / 32 : ℝ) * a) * Real.log X) = X ^ ((3 / 32 : ℝ) * a) := by
      rw [Real.rpow_def_of_pos hX_pos]; congr 1; ring
    rw [hexp_eq] at h3
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hX_pos _) hCU_pos]
    have hinv : ((3 / 32 : ℝ) * a) ^ 3 * (32 / (3 * a)) ^ 3 = 1 := by rw [← mul_pow]; field_simp [ha.ne']
    have hmul := mul_le_mul_of_nonneg_left hL3 (show 0 ≤ (Real.log X) ^ 2 * ((3 / 32 : ℝ) * a) ^ 3 by positivity)
    have hLHS : (Real.log X) ^ 2 * ((3 / 32 : ℝ) * a) ^ 3 * (6 * C_U * (32 / (3 * a)) ^ 3) =
        6 * ((Real.log X) ^ 2 * C_U) := by
      calc _ = 6 * ((Real.log X) ^ 2 * C_U) * (((3 / 32 : ℝ) * a) ^ 3 * (32 / (3 * a)) ^ 3) := by ring
        _ = 6 * ((Real.log X) ^ 2 * C_U) := by rw [hinv, mul_one]
    have hRHS : (Real.log X) ^ 2 * ((3 / 32 : ℝ) * a) ^ 3 * Real.log X =
        ((3 / 32 : ℝ) * a) ^ 3 * (Real.log X) ^ 3 := by ring
    linarith
  calc U_bd * Real.log (X + 2) / (P : ℝ) ^ (1 / 4 : ℝ)
      ≤ ((C_U / 2) * (Real.log X) ^ 2 * X ^ ((5 / 32 : ℝ) * a)) / ((1 / 2 : ℝ) * X ^ ((8 / 32 : ℝ) * a)) :=
        div_le_div₀ (by positivity) hU_num (by positivity) hP14
    _ = C_U * ((Real.log X) ^ 2 / X ^ ((3 / 32 : ℝ) * a)) := by
        have hsub : X ^ ((8 / 32 : ℝ) * a) = X ^ ((5 / 32 : ℝ) * a) * X ^ ((3 / 32 : ℝ) * a) := by
          rw [← Real.rpow_add hX_pos]; congr 1; ring
        rw [hsub]; field_simp [(Real.rpow_pos_of_pos hX_pos _).ne']
    _ ≤ C_U * (1 / C_U) := mul_le_mul_of_nonneg_left hpow3 hCU_pos.le
    _ = 1 := mul_one_div_cancel hCU_pos.ne'

private lemma last_interval_Ecof_le {C_h c_h δ_cof M_P M_last_ub A_cof a X : ℝ} {P Q D_last : ℕ}
    (hCh : 0 < C_h) (hch : 0 < c_h) (hδ_pos : 0 < δ_cof) (hMub_ge1 : 1 ≤ M_last_ub)
    (hD : 2 ≤ D_last) (ha : 0 < a) (hX : 10000 ≤ X)
    (hA_eq : A_cof = (D_last : ℝ) * (1 + M_last_ub) ^ D_last)
    (hMP_nn : 0 ≤ M_P) (hMP_le : M_P ≤ M_last_ub)
    (hP_ge_lin : (a * Real.log X) / 2 ≤ (P : ℝ))
    (hbase_ge : X ^ (1 / 4 : ℝ) ≤ X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))
    (htail_le : 2 * (D_last : ℝ) * (4 * M_last_ub) ^ D_last / (D_last.factorial : ℝ) ≤ δ_cof)
    (hL1 : 4 * (2 * C_h * A_cof / δ_cof) ^ (1 / c_h) ≤ Real.log X)
    (hL2 : 8 * (D_last : ℝ) * A_cof / (a * δ_cof) ≤ Real.log X) :
    (D_last : ℝ) * (1 + M_P) ^ D_last *
        (C_h * (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))) ^ (-c_h) + 2 * (D_last : ℝ) / (P : ℝ)) +
        2 * (D_last : ℝ) * (4 : ℝ) ^ D_last * M_P ^ D_last / (D_last.factorial : ℝ) ≤ 2 * δ_cof := by
  have hX_pos : 0 < X := by linarith
  have hAcof_pos : 0 < A_cof := by rw [hA_eq]; positivity
  have hterm_tail : 2 * (D_last : ℝ) * (4 : ℝ) ^ D_last * M_P ^ D_last / (D_last.factorial : ℝ) ≤ δ_cof := by
    have h1 : (4 : ℝ) ^ D_last * M_P ^ D_last ≤ (4 * M_last_ub) ^ D_last := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) D_last
    calc 2 * (D_last : ℝ) * (4 : ℝ) ^ D_last * M_P ^ D_last / (D_last.factorial : ℝ)
        = 2 * (D_last : ℝ) * ((4 : ℝ) ^ D_last * M_P ^ D_last) / (D_last.factorial : ℝ) := by ring
      _ ≤ 2 * (D_last : ℝ) * (4 * M_last_ub) ^ D_last / (D_last.factorial : ℝ) := by gcongr
      _ ≤ δ_cof := htail_le
  have hlog_ge : (1 / 4 : ℝ) * Real.log X ≤ Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1)) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hbase_ge
    rwa [Real.log_rpow hX_pos] at h1
  have hlp : 0 < (1 / 4 : ℝ) * Real.log X := by linarith [Real.log_pos (by linarith : 1 < X)]
  have hCh_bd : C_h * (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))) ^ (-c_h) ≤ δ_cof / (2 * A_cof) := by
    have hpow1 : (2 * C_h * A_cof / δ_cof) ≤ ((1 / 4 : ℝ) * Real.log X) ^ c_h := by
      have h2 := Real.rpow_le_rpow (by positivity) (by linarith : (2 * C_h * A_cof / δ_cof) ^ (1 / c_h) ≤ (1 / 4 : ℝ) * Real.log X) hch.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hch.ne', Real.rpow_one] at h2
    have hpow2 : (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))) ^ (-c_h) ≤ ((1 / 4 : ℝ) * Real.log X) ^ (-c_h) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hlp.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlp c_h) (Real.rpow_le_rpow hlp.le hlog_ge hch.le)
    calc C_h * (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))) ^ (-c_h)
        ≤ C_h * ((1 / 4 : ℝ) * Real.log X) ^ (-c_h) := mul_le_mul_of_nonneg_left hpow2 hCh.le
      _ = C_h / ((1 / 4 : ℝ) * Real.log X) ^ c_h := by rw [Real.rpow_neg hlp.le, ← div_eq_mul_inv]
      _ ≤ C_h / (2 * C_h * A_cof / δ_cof) := div_le_div_of_nonneg_left hCh.le (by positivity) hpow1
      _ = δ_cof / (2 * A_cof) := by field_simp [hCh.ne', hAcof_pos.ne', hδ_pos.ne']
  have hP_bd : 2 * (D_last : ℝ) / (P : ℝ) ≤ δ_cof / (2 * A_cof) := by
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    calc 2 * (D_last : ℝ) / (P : ℝ) ≤ 2 * (D_last : ℝ) / ((a * Real.log X) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hP_ge_lin
      _ ≤ δ_cof / (2 * A_cof) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := (div_le_iff₀ (by positivity)).mp hL2; linarith
  have hA_le : (D_last : ℝ) * (1 + M_P) ^ D_last ≤ A_cof := by rw [hA_eq]; gcongr
  have hnn_sum : 0 ≤ C_h * (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))) ^ (-c_h) + 2 * (D_last : ℝ) / (P : ℝ) :=
    add_nonneg (mul_nonneg hCh.le (Real.rpow_nonneg (by linarith) _)) (by positivity)
  have hmain : (D_last : ℝ) * (1 + M_P) ^ D_last *
      (C_h * (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))) ^ (-c_h) + 2 * (D_last : ℝ) / (P : ℝ)) ≤ δ_cof := by
    calc _ ≤ A_cof * (δ_cof / (2 * A_cof) + δ_cof / (2 * A_cof)) := mul_le_mul hA_le (add_le_add hCh_bd hP_bd) hnn_sum hAcof_pos.le
      _ = δ_cof := by field_simp [hAcof_pos.ne']; ring
  linarith

private lemma last_interval_geom_bounds {b X : ℝ} {Q D_last : ℕ}
    (hb : b = 1 / (2 * (D_last : ℝ))) (hD : 2 ≤ D_last) (hX : 10000 ≤ X)
    (hQ4 : 4 ≤ Q) (hQ_le : (Q : ℝ) ≤ X ^ b) :
    16 * (3 * (Q : ℝ)) * (Q : ℝ) ^ (D_last - 1) ≤ X ∧
    (Q : ℝ) ^ 3 ≤ X ∧
    X / 9 ≤ (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1)) ^ 2 ∧
    X ^ (1 / 4 : ℝ) ≤ X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1) := by
  have hX_pos : 0 < X := by linarith
  have hb_le : b ≤ 1 / 4 := by
    rw [hb, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hD2 : (2 : ℝ) ≤ (D_last : ℝ) := by exact_mod_cast hD
    linarith
  have hQD_le : (Q : ℝ) ^ D_last ≤ X ^ (1 / 2 : ℝ) := by
    have hD_ne : (D_last : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (Q : ℝ) ^ D_last ≤ (X ^ b) ^ D_last := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le D_last
      _ = X ^ (b * (D_last : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      _ = X ^ (1 / 2 : ℝ) := by congr 1; rw [hb]; field_simp [hD_ne]
  have hQpow_mul : (Q : ℝ) * (Q : ℝ) ^ (D_last - 1) = (Q : ℝ) ^ D_last := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ D_last)]
  have hXhalf_le : 48 * X ^ (1 / 2 : ℝ) ≤ X := by
    have hsq : (48 * X ^ (1 / 2 : ℝ)) ^ 2 ≤ X ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ (1 / 2 : ℝ)), ← Real.rpow_mul hX_pos.le]; norm_num; nlinarith
    nlinarith [sq_nonneg (X - 48 * X ^ (1 / 2 : ℝ)), Real.rpow_nonneg hX_pos.le (1 / 2 : ℝ)]
  have h16Q : 16 * (3 * (Q : ℝ)) * (Q : ℝ) ^ (D_last - 1) ≤ X := by
    have : 16 * (3 * (Q : ℝ)) * (Q : ℝ) ^ (D_last - 1) = 48 * (Q : ℝ) ^ D_last := by rw [← hQpow_mul]; ring
    linarith [mul_le_mul_of_nonneg_left hQD_le (by norm_num : (0 : ℝ) ≤ 48)]
  have hQ3 : (Q : ℝ) ^ 3 ≤ X := by
    calc (Q : ℝ) ^ 3 ≤ (X ^ b) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 3
      _ = X ^ (3 * b) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one X
  have hbase_ge : X ^ (1 / 2 : ℝ) / 3 ≤ X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_div, show 3 * (Q : ℝ) * (Q : ℝ) ^ (D_last - 1) = 3 * (Q : ℝ) ^ D_last by rw [← hQpow_mul]; ring]
    calc X ^ (1 / 2 : ℝ) / 3 = X / (3 * X ^ (1 / 2 : ℝ)) := by
          rw [div_eq_div_iff (by norm_num) (by positivity)]
          rw [show X ^ (1 / 2 : ℝ) * (3 * X ^ (1 / 2 : ℝ)) = 3 * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) by ring,
            ← Real.rpow_add hX_pos]; norm_num; ring
      _ ≤ X / (3 * (Q : ℝ) ^ D_last) := div_le_div_of_nonneg_left hX_pos.le (by positivity) (by linarith)
  have hX9 : X / 9 ≤ (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1)) ^ 2 := by
    calc X / 9 = (X ^ (1 / 2 : ℝ) / 3) ^ 2 := by
          rw [div_pow, ← Real.rpow_natCast (X ^ (1 / 2 : ℝ)), ← Real.rpow_mul hX_pos.le]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase_ge 2
  have hbase_ge_X14 : X ^ (1 / 4 : ℝ) ≤ X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1) := by
    refine le_trans ?_ hbase_ge
    have h3 : 3 ≤ X ^ (1 / 4 : ℝ) := by
      have h4 : (3 : ℝ) ^ 4 ≤ (X ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast (X ^ (1 / 4 : ℝ)), ← Real.rpow_mul hX_pos.le]; norm_num; linarith
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hX_pos.le _) (by norm_num : 4 ≠ 0); linarith
    rw [le_div_iff₀ (by norm_num)]
    calc X ^ (1 / 4 : ℝ) * 3 ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = X ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
  exact ⟨h16Q, hQ3, hX9, hbase_ge_X14⟩

/-- Final-interval (`j = J + 1`) decay bound turning `large_last_interval_l2_bound_rh` into `≤ ε₀`
for sufficiently large `X ≥ X_last`. -/
lemma exists_last_interval_threshold {C_last c_h C_h B_last M_last_ub δ_cof ε₀ : ℝ}
    {D_last Δ_last : ℕ}
    (hClast : 0 < C_last) (hch : 0 < c_h) (hCh : 0 < C_h) (hBlast : Real.exp 60 ≤ B_last)
    (hD : 2 ≤ D_last) (hΔ : 1 ≤ Δ_last) (hMub : Real.log B_last + 46 ≤ M_last_ub)
    (hδ_pos : 0 < δ_cof) (_hε₀ : 0 < ε₀)
    (htail_le : 2 * (D_last : ℝ) * (4 * M_last_ub) ^ D_last / (D_last.factorial : ℝ) ≤ δ_cof)
    (hcof_tot : C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub * (2 * δ_cof) ^ 2 * 2 ≤ ε₀) :
    let b : ℝ := 1 / (2 * (D_last : ℝ))
    let a : ℝ := b / B_last
    let α_max : ℝ := a / 16
    ∃ X_last : ℝ, 10000 ≤ X_last ∧
      ∀ X : ℝ, X_last ≤ X →
        let P := ⌊Real.exp (a * Real.log X)⌋₊
        let Q := ⌊Real.exp (b * Real.log X)⌋₊
        let R := bucketCount P Q Δ_last
        let M_P := ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        let kmax := ⌊Real.log X / Real.log (P : ℝ)⌋₊ + 1
        let E_cof := (D_last : ℝ) * (1 + M_P) ^ D_last *
            (C_h * (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))) ^ (-c_h) + 2 * (D_last : ℝ) / (P : ℝ)) +
            2 * (D_last : ℝ) * (4 : ℝ) ^ D_last * M_P ^ D_last / (D_last.factorial : ℝ)
        let U_bd := (R : ℝ) * ((3 * (Q : ℝ) * X) ^ (2 * α_max)) *
            (2 + ((kmax : ℝ) * 2) ^ 2) * (kmax.factorial : ℝ) * (18 : ℝ) ^ kmax
        10 ≤ a * Real.log X ∧
        16 * (3 * (Q : ℝ)) * (Q : ℝ) ^ (D_last - 1) ≤ X ∧
        (Q : ℝ) ^ 3 ≤ X ∧
        X / 9 ≤ (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1)) ^ 2 ∧
        C_last * ((R : ℝ) / Real.log (P : ℝ)) * M_P * E_cof ^ 2 *
          (1 + U_bd * Real.log (X + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) ≤ ε₀ := by
  intro b a α_max
  have hB_pos : 0 < B_last := lt_of_lt_of_le (Real.exp_pos 60) hBlast
  have hB_ge2 : 2 ≤ B_last := by linarith [Real.add_one_le_exp (60 : ℝ)]
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hb_le : b ≤ 1 / 4 := by
    dsimp only [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hD2 : (2 : ℝ) ≤ (D_last : ℝ) := by exact_mod_cast hD
    linarith
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_le_b : a ≤ b := div_le_self hb_pos.le (by linarith)
  have hMub_ge1 : 1 ≤ M_last_ub := by
    have : 60 ≤ Real.log B_last := by have := Real.log_le_log (Real.exp_pos 60) hBlast; rwa [Real.log_exp] at this
    linarith
  set A_cof : ℝ := (D_last : ℝ) * (1 + M_last_ub) ^ D_last
  set k_ub : ℕ := ⌊2 / a⌋₊ + 1
  set C_U : ℝ := 24 * (Δ_last : ℝ) * (2 + ((k_ub : ℝ) * 2) ^ 2) * (k_ub.factorial : ℝ) * (18 : ℝ) ^ k_ub
  set L_X : ℝ := max (100 / a) (max (4 * (2 * C_h * A_cof / δ_cof) ^ (1 / c_h) + 10)
    (max (8 * (D_last : ℝ) * A_cof / (a * δ_cof) + 10) (6 * C_U * (32 / (3 * a)) ^ 3 + 10)))
  refine ⟨max 10000 (Real.exp L_X), le_max_left _ _, fun X hX => ?_⟩
  intro P Q R M_P kmax E_cof U_bd
  have hX_ge : 10000 ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hlogX_ge : L_X ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos L_X) ((le_max_right _ _).trans hX); rwa [Real.log_exp] at this
  have hau : 10 ≤ a * Real.log X := by
    have := (div_le_iff₀ ha_pos).mp ((le_max_left _ _).trans hlogX_ge); linarith
  have hBu : B_last * (a * Real.log X) = b * Real.log X := by dsimp only [a]; field_simp [hB_pos.ne']
  have hp := interval_floor_exp_props hau hBlast
  rw [hBu] at hp
  have hQ_le_Xb : (Q : ℝ) ≤ X ^ b := by
    refine hp.2.2.2.2.2.1.trans_eq ?_; rw [Real.rpow_def_of_pos hX_pos]; congr 1; ring
  have hP_ge_Xa : (1 / 2 : ℝ) * X ^ a ≤ (P : ℝ) := by
    refine le_trans (le_of_eq ?_) hp.2.2.1
    rw [Real.rpow_def_of_pos hX_pos]; congr 2; ring
  obtain ⟨h16Q, hQ3, hX9, hbase_ge_X14⟩ := last_interval_geom_bounds rfl hD hX_ge (hp.1.trans hp.2.1) hQ_le_Xb
  have hMP_le : M_P ≤ M_last_ub := by linarith [sum_primes_inv_Icc_le hp.1 hp.2.1, hp.2.2.2.2.2.2.2.2.2.2.2]
  have hR_le : (R : ℝ) ≤ 2 * (Δ_last : ℝ) * (b * Real.log X) := by
    unfold R bucketCount
    have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by have := hp.1; omega)
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by have := hp.1; have := hp.2.1; omega)
    have hlog_le : Real.log ((Q : ℝ) / (P : ℝ)) ≤ b * Real.log X := by
      calc Real.log ((Q : ℝ) / (P : ℝ)) ≤ Real.log (Q : ℝ) :=
            Real.log_le_log (div_pos hQpos hPpos) (div_le_self hQpos.le (by exact_mod_cast (by have := hp.1; omega : 1 ≤ P)))
        _ ≤ b * Real.log X := hp.2.2.2.2.2.2.2.2.2.1
    have hnn : 0 ≤ (Δ_last : ℝ) * Real.log ((Q : ℝ) / (P : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div hPpos).mpr (Nat.cast_le.mpr hp.2.1)))
    have hΔr : (1 : ℝ) ≤ (Δ_last : ℝ) := by exact_mod_cast hΔ
    have hbu : 10 ≤ b * Real.log X := by
      have : 2 * (a * Real.log X) ≤ B_last * (a * Real.log X) :=
        mul_le_mul_of_nonneg_right hB_ge2 (by linarith only [hau])
      linarith only [hau, hBu, this]
    have hceil := (Nat.ceil_lt_add_one hnn).le
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by linarith only [hΔr] : 0 ≤ (Δ_last : ℝ))
    push_cast; nlinarith only [hceil, hΔr, hbu, hmul]
  have hR_div_logP : (R : ℝ) / Real.log (P : ℝ) ≤ 4 * (Δ_last : ℝ) * B_last := by
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have h1 : (R : ℝ) / Real.log (P : ℝ) ≤ (2 * (Δ_last : ℝ) * (b * Real.log X)) / (a * Real.log X / 2) :=
      div_le_div₀ (by positivity) hR_le (by linarith) hp.2.2.2.2.2.2.1
    have h2 : (2 * (Δ_last : ℝ) * (b * Real.log X)) / (a * Real.log X / 2) = 4 * (Δ_last : ℝ) * B_last := by
      dsimp only [a]; field_simp [hb_pos.ne', hB_pos.ne', (Real.log_pos (by linarith : 1 < X)).ne']; ring
    linarith
  have hMP_nn : 0 ≤ M_P := Finset.sum_nonneg fun _ _ => by positivity
  have hEcof_le : E_cof ≤ 2 * δ_cof :=
    last_interval_Ecof_le hCh hch hδ_pos hMub_ge1 hD ha_pos hX_ge rfl hMP_nn hMP_le
      (by linarith [hp.2.2.1, Real.add_one_le_exp (a * Real.log X)]) hbase_ge_X14 htail_le
      (by have := (le_max_left _ _).trans ((le_max_right _ _).trans hlogX_ge); linarith)
      (by have := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogX_ge)); linarith)
  have hU_le1 : U_bd * Real.log (X + 2) / (P : ℝ) ^ (1 / 4 : ℝ) ≤ 1 :=
    last_interval_U_le_one ha_pos hb_pos hb_le ha_le_b hX_ge hp.1 hP_ge_Xa hp.2.2.2.2.2.2.1 hQ_le_Xb hR_le hΔ rfl rfl
      (by have := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogX_ge)); linarith)
  refine ⟨hau, h16Q, hQ3, hX9, ?_⟩
  have hEcof_nn : 0 ≤ E_cof := by
    have hrp : 0 ≤ (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))) ^ (-c_h) :=
      Real.rpow_nonneg (Real.log_nonneg (le_trans (Real.one_le_rpow (by linarith only [hX_ge]) (by norm_num)) hbase_ge_X14)) _
    have h1 : 0 ≤ (D_last : ℝ) * (1 + M_P) ^ D_last *
        (C_h * (Real.log (X / (3 * (Q : ℝ)) / (Q : ℝ) ^ (D_last - 1))) ^ (-c_h) + 2 * (D_last : ℝ) / (P : ℝ)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hMP_nn]) D_last))
        (add_nonneg (mul_nonneg hCh.le hrp) (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    have h2 : 0 ≤ 2 * (D_last : ℝ) * (4 : ℝ) ^ D_last * M_P ^ D_last / (D_last.factorial : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) D_last)) (pow_nonneg hMP_nn D_last))
        (Nat.cast_nonneg _)
    exact add_nonneg h1 h2
  have hU_nn : 0 ≤ U_bd :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _))
      (by linarith only [sq_nonneg ((kmax : ℝ) * 2)])) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) kmax)
  have hU_term_nn : 0 ≤ 1 + U_bd * Real.log (X + 2) / (P : ℝ) ^ (1 / 4 : ℝ) :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg hU_nn (Real.log_nonneg (by linarith only [hX_ge]))) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hstep1 : C_last * ((R : ℝ) / Real.log (P : ℝ)) * M_P * E_cof ^ 2 *
      (1 + U_bd * Real.log (X + 2) / (P : ℝ) ^ (1 / 4 : ℝ)) ≤
      C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub * (2 * δ_cof) ^ 2 * (1 + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hR_div_logP hClast.le
    have h2 := mul_le_mul h1 hMP_le hMP_nn (by positivity)
    have h3 := mul_le_mul h2 (pow_le_pow_left₀ hEcof_nn hEcof_le 2) (sq_nonneg _) (by positivity)
    exact mul_le_mul h3 (add_le_add le_rfl hU_le1) hU_term_nn (by positivity)
  have hrew : C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub * (2 * δ_cof) ^ 2 * (1 + 1) =
    C_last * (4 * (Δ_last : ℝ) * B_last) * M_last_ub * (2 * δ_cof) ^ 2 * 2 := by ring
  linarith only [hcof_tot, hstep1, hrew]

/-- Non-vacuity witness for `T3D_MR_Prop1Last`. -/
example : Continuous (muChiPoly (1 : DirichletCharacter ℂ 1) 16) :=
  continuous_muChiPoly (1 : DirichletCharacter ℂ 1) 16

end HardGapBarrier1.ShellLowerBound
