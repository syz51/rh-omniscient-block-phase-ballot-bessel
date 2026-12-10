/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `google-deepmind/formal-papers`@91adefe6461210c45db016e24d90cbff62062886 (`PaperLib/NumberTheory/SmoothNumbers/DivisorTotient.lean`).
Local modifications: second half of split (`DivisorTotientBounds`) under `PaperLib` in namespace `PaperLib.SmoothNumbers`; converted `module`/`public` syntax to non-module Lean `v4.36.0`; added non-vacuity `example` witness.
-/
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotientCore

namespace PaperLib.SmoothNumbers

/-! ### Totient Ratio Bounds and Second Moment of the Divisor--Totient Weight -/

section DivisorTotientSecondMoment

namespace Nat

/-- Euler's prime-factor product formula for the ratio $d / \varphi(d)$: for every nonzero
natural number $d$,
$\frac{d}{\varphi(d)} = \prod_{p \mid d} \frac{p}{p - 1}$. -/
theorem div_totient_eq_prod_primeFactors {d : ℕ} (hd : d ≠ 0) :
    (d : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have htot_ne : (d.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  have hprod_p1_ne : (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have heq_nat := congr_arg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors d)
  simp only [Nat.cast_mul, Nat.cast_prod] at heq_nat
  have hp1_cast : ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    simpa using Nat.cast_sub (R := ℝ) (Nat.prime_of_mem_primeFactors hp).one_le
  rw [hp1_cast] at heq_nat
  rw [Finset.prod_div_distrib, div_eq_div_iff htot_ne hprod_p1_ne]
  linarith

/-- Squarefree-divisor upper bound on $(d / \varphi(d))^2$: for every nonzero natural number $d$,
$\left(\frac{d}{\varphi(d)}\right)^2 \le \sum_{a \mid d} \frac{8^{\omega(a)}}{a}$. -/
theorem div_totient_sq_le_sum_divisors {d : ℕ} (hd : d ≠ 0) :
    ((d : ℝ) / (d.totient : ℝ)) ^ 2 ≤
      ∑ a ∈ d.divisors, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) := by
  rw [div_totient_eq_prod_primeFactors hd, ← Finset.prod_pow]
  calc
    ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2
      ≤ ∏ p ∈ d.primeFactors, (1 + 8 / (p : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun p _ ↦ sq_nonneg ((p : ℝ) / ((p : ℝ) - 1)))
          fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hp_pos : (0 : ℝ) < p := by linarith
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [div_pow, one_add_div hp_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hp1_pos) hp_pos]
        nlinarith [sq_nonneg ((p : ℝ) - 2)]
    _ = ∑ a ∈ d.divisors.filter Squarefree, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) :=
        prod_primeFactors_one_add_div_eq_sum_filter_squarefree 8 hd
    _ ≤ ∑ a ∈ d.divisors, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity

/-- For every nonzero natural number $a$, the number of subsets of distinct prime factors of $a$
is bounded by the number of positive divisors of $a$: $2^{\omega(a)} \le \tau(a)$. -/
theorem two_pow_card_primeFactors_le_card_divisors {a : ℕ} (ha : a ≠ 0) :
    2 ^ a.primeFactors.card ≤ a.divisors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun s ↦ ∏ p ∈ s, p)
    (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_powerset] at hs
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨(Finset.prod_dvd_prod_of_subset s a.primeFactors id hs).trans
      (Nat.prod_primeFactors_dvd a), ha⟩
  · rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
    dsimp only at h
    have h₁ : (∏ p ∈ s₁, p).primeFactors = s₁ :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₁ hp)
    have h₂ : (∏ p ∈ s₂, p).primeFactors = s₂ :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₂ hp)
    rw [← h₁, ← h₂, h]

/-- Explicit constant $C_\ast := 243\, C_{1/10}^5$ bounding
$\sum_{1 \le d \le \lfloor X \rfloor_+} \tau(d)^2 d / \varphi(d)^2$ by $C_\ast (\log(X + 2))^4$
for all $X \ge 1$. -/
noncomputable def divisorTotientSecondMomentConst : ℝ :=
  243 * (divisorRpowBoundConst (1 / 10)) ^ 5

/-- Explicit closed-form definition of `Nat.divisorTotientSecondMomentConst`. -/
lemma divisorTotientSecondMomentConst_def :
    divisorTotientSecondMomentConst = 243 * (divisorRpowBoundConst (1 / 10)) ^ 5 :=
  rfl

/-- The constant `Nat.divisorTotientSecondMomentConst` is strictly positive. -/
lemma divisorTotientSecondMomentConst_pos : 0 < divisorTotientSecondMomentConst := by
  rw [divisorTotientSecondMomentConst_def]
  have := divisorRpowBoundConst_pos (by norm_num : (0 : ℝ) < 1 / 10)
  positivity

/-- Natural-endpoint bound on the second moment of $\tau(d) \sqrt{d} / \varphi(d)$: for every
integer $M \ge 1$,
$\sum_{d=1}^M \frac{\tau(d)^2 d}{\varphi(d)^2}
  \le 3 C_{1/10}^5 (\log M + 1)^4$. -/
theorem sum_Icc_card_divisors_sq_mul_div_totient_sq_le_of_nat {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2 ≤
      3 * (divisorRpowBoundConst (1 / 10)) ^ 5 * (Real.log (M : ℝ) + 1) ^ 4 := by
  have h1 : ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2 ≤
      ∑ d ∈ Finset.Icc 1 M, ∑ a ∈ d.divisors,
        ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
          (((a * (d / a)).divisors.card : ℝ) ^ 2 / ((a * (d / a) : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hrewrite : ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2 =
        ((d : ℝ) / (d.totient : ℝ)) ^ 2 * ((d.divisors.card : ℝ) ^ 2 / (d : ℝ)) := by
      field_simp [hd_ne]
    rw [hrewrite]
    calc
      ((d : ℝ) / (d.totient : ℝ)) ^ 2 * ((d.divisors.card : ℝ) ^ 2 / (d : ℝ))
        ≤ (∑ a ∈ d.divisors, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
            ((d.divisors.card : ℝ) ^ 2 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (div_totient_sq_le_sum_divisors hd_pos.ne') (by positivity)
      _ = ∑ a ∈ d.divisors,
            ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
              (((a * (d / a)).divisors.card : ℝ) ^ 2 / ((a * (d / a) : ℕ) : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
  rw [sum_Icc_sum_divisors M (fun a q ↦ ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
    (((a * q).divisors.card : ℝ) ^ 2 / ((a * q : ℕ) : ℝ)))] at h1
  let f : ℕ → ℝ :=
    fun a ↦ ((8 : ℝ) ^ a.primeFactors.card * (a.divisors.card : ℝ) ^ 2) / (a : ℝ) ^ 2
  let g : ℕ → ℝ := fun q ↦ (q.divisors.card : ℝ) ^ 2 / (q : ℝ)
  have hf_nn : ∀ a, 0 ≤ f a := fun a ↦ by dsimp [f]; positivity
  have hg_nn : ∀ q, 0 ≤ g q := fun q ↦ by dsimp [g]; positivity
  have h2 : ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a),
      ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
        (((a * q).divisors.card : ℝ) ^ 2 / ((a * q : ℕ) : ℝ)) ≤
      (∑ a ∈ Finset.Icc 1 M, f a) * (∑ q ∈ Finset.Icc 1 M, g q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    calc
      ∑ q ∈ Finset.Icc 1 (M / a), ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
          (((a * q).divisors.card : ℝ) ^ 2 / ((a * q : ℕ) : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 (M / a), f a * g q := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          dsimp [f, g]
          have hsub : ((a * q).divisors.card : ℝ) ^ 2 ≤
              (a.divisors.card : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast card_divisors_mul_le a q) 2
          calc
            ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
                (((a * q).divisors.card : ℝ) ^ 2 / ((a * q : ℕ) : ℝ))
              ≤ ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
                  (((a.divisors.card : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ 2) /
                    ((a * q : ℕ) : ℝ)) := by
                gcongr
            _ = (((8 : ℝ) ^ a.primeFactors.card * (a.divisors.card : ℝ) ^ 2) / (a : ℝ) ^ 2) *
                  ((q.divisors.card : ℝ) ^ 2 / (q : ℝ)) := by
                push_cast
                ring
      _ = f a * ∑ q ∈ Finset.Icc 1 (M / a), g q := (Finset.mul_sum _ _ _).symm
      _ ≤ f a * ∑ q ∈ Finset.Icc 1 M, g q :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self M a)) fun _ _ _ ↦ hg_nn _)
            (hf_nn a)
  set C := divisorRpowBoundConst (1 / 10)
  have hC_pos : 0 < C := divisorRpowBoundConst_pos (by norm_num)
  have hf_sum : ∑ a ∈ Finset.Icc 1 M, f a ≤ 3 * C ^ 5 := by
    calc
      ∑ a ∈ Finset.Icc 1 M, f a
        ≤ ∑ a ∈ Finset.Icc 1 M, C ^ 5 * (1 / ((a : ℝ) * Real.sqrt a)) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
          have h8 : (8 : ℝ) ^ a.primeFactors.card ≤ (a.divisors.card : ℝ) ^ 3 := by
            have h2pow : (2 : ℝ) ^ a.primeFactors.card ≤ a.divisors.card := by
              exact_mod_cast two_pow_card_primeFactors_le_card_divisors (by omega)
            calc
              (8 : ℝ) ^ a.primeFactors.card = ((2 : ℝ) ^ a.primeFactors.card) ^ 3 := by
                rw [← pow_mul, mul_comm, pow_mul]
                norm_num
              _ ≤ (a.divisors.card : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h2pow 3
          have hdiv5 : (a.divisors.card : ℝ) ^ 5 ≤ C ^ 5 * Real.sqrt a := by
            have htau := card_divisors_le_divisorRpowBoundConst_mul_rpow
              (by norm_num : (0 : ℝ) < 1 / 10) a
            have hpow5 := pow_le_pow_left₀ (Nat.cast_nonneg _) htau 5
            rw [mul_pow, ← Real.rpow_natCast ((a : ℝ) ^ (1 / 10 : ℝ)) 5,
              ← Real.rpow_mul ha_pos.le] at hpow5
            have hsqrt : (a : ℝ) ^ ((1 / 10 : ℝ) * (5 : ℕ)) = Real.sqrt a := by
              rw [Real.sqrt_eq_rpow]
              congr 1
              norm_num
            rwa [hsqrt] at hpow5
          dsimp [f]
          calc
            ((8 : ℝ) ^ a.primeFactors.card * (a.divisors.card : ℝ) ^ 2) / (a : ℝ) ^ 2
              ≤ ((a.divisors.card : ℝ) ^ 3 * (a.divisors.card : ℝ) ^ 2) / (a : ℝ) ^ 2 := by
                gcongr
            _ = (a.divisors.card : ℝ) ^ 5 / (a : ℝ) ^ 2 := by ring
            _ ≤ (C ^ 5 * Real.sqrt a) / (a : ℝ) ^ 2 := by gcongr
            _ = C ^ 5 * (1 / ((a : ℝ) * Real.sqrt a)) := by
                have hsp : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
                field_simp [ha_pos.ne', hsp.ne']
                nlinarith [Real.mul_self_sqrt ha_pos.le]
      _ = C ^ 5 * ∑ a ∈ Finset.Icc 1 M, 1 / ((a : ℝ) * Real.sqrt a) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C ^ 5 * 3 :=
          mul_le_mul_of_nonneg_left (Real.sum_Icc_one_inv_mul_sqrt_le M) (by positivity)
      _ = 3 * C ^ 5 := by ring
  have hg_sum : ∑ q ∈ Finset.Icc 1 M, g q ≤ (Real.log (M : ℝ) + 1) ^ 4 := by
    simpa [g] using sum_Icc_card_divisors_pow_div_le hM 2
  exact h1.trans (h2.trans ((mul_le_mul hf_sum hg_sum
    (Finset.sum_nonneg fun _ _ ↦ hg_nn _) (by positivity)).trans_eq (by ring)))

/-- Unconditional upper bound on the divisor--totient second moment up to $X \ge 1$:
$\sum_{d=1}^{\lfloor X \rfloor_+} \frac{\tau(d)^2 d}{\varphi(d)^2}
  \le C_\ast (\log(X + 2))^4$. -/
theorem sum_Icc_floor_card_divisors_sq_mul_div_totient_sq_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2 ≤
      divisorTotientSecondMomentConst * (Real.log (X + 2)) ^ 4 := by
  have hC_pos : 0 < divisorRpowBoundConst (1 / 10) := divisorRpowBoundConst_pos (by norm_num)
  have hfX1 : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff X).mpr hX
  have hlog_ge : 1 / 2 ≤ Real.log (X + 2) := by
    have h12 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h12.trans (Real.log_le_log two_pos (by linarith))
  have hlog_fX : Real.log (⌊X⌋₊ : ℝ) + 1 ≤ 3 * Real.log (X + 2) := by
    have hle : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log (X + 2) :=
      Real.log_le_log (by positivity) ((Nat.floor_le (by linarith)).trans (by linarith))
    linarith
  have hpow4 : (Real.log (⌊X⌋₊ : ℝ) + 1) ^ 4 ≤ 81 * (Real.log (X + 2)) ^ 4 := by
    calc
      (Real.log (⌊X⌋₊ : ℝ) + 1) ^ 4 ≤ (3 * Real.log (X + 2)) ^ 4 :=
        pow_le_pow_left₀ (add_nonneg (Real.log_natCast_nonneg _) zero_le_one) hlog_fX 4
      _ = 81 * (Real.log (X + 2)) ^ 4 := by ring
  calc
    ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2
      ≤ 3 * (divisorRpowBoundConst (1 / 10)) ^ 5 * (Real.log (⌊X⌋₊ : ℝ) + 1) ^ 4 :=
        sum_Icc_card_divisors_sq_mul_div_totient_sq_le_of_nat hfX1
    _ ≤ 3 * (divisorRpowBoundConst (1 / 10)) ^ 5 * (81 * (Real.log (X + 2)) ^ 4) :=
        mul_le_mul_of_nonneg_left hpow4 (by positivity)
    _ = divisorTotientSecondMomentConst * (Real.log (X + 2)) ^ 4 := by
        rw [divisorTotientSecondMomentConst_def]
        ring

/-- Existential form of the divisor--totient second moment bound: there exists $C > 0$ such that
for all $X \ge 1$,
$\sum_{d=1}^{\lfloor X \rfloor_+} \frac{\tau(d)^2 d}{\varphi(d)^2}
  \le C (\log(X + 2))^4$. -/
theorem exists_sum_Icc_floor_card_divisors_sq_mul_div_totient_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2 ≤
        C * (Real.log (X + 2)) ^ 4 :=
  ⟨divisorTotientSecondMomentConst, divisorTotientSecondMomentConst_pos,
    fun _ hX ↦ sum_Icc_floor_card_divisors_sq_mul_div_totient_sq_le hX⟩

end Nat

end DivisorTotientSecondMoment

example : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
    ∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
      ((d.divisors.card : ℝ) ^ 2) * (d : ℝ) / (Nat.totient d : ℝ) ^ 2 ≤
      C * (Real.log (X + 2)) ^ 4 :=
  Nat.exists_sum_Icc_floor_card_divisors_sq_mul_div_totient_sq_le

end PaperLib.SmoothNumbers
