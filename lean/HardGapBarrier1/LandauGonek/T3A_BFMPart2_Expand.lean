/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_GonekFormula
import HardGapBarrier1.LandauGonek.T3A_BFMPart1B_Sigma3
import HardGapBarrier1.T1_Defs
import FormalMath.Zeta23.RvM.Statement
import FormalMath.Zeta23.GammaFacts.Complete
import FormalMath.Zeta23.ChebyshevPart2

/-!
# Track 3A — `BFM` `2310.03949v1` Thm. 3.1 Expansion & Shift Rewrite

Dirichlet-polynomial definitions and exact expansion under `RiemannHypothesis` supporting
`T3A_BFMShiftedMoment.lean`:
- This module: `dirichletPolyAt`, `dirichletPolyDiag`, `dirichletPolyShift`,
  `dirichletPoly_sq_expand_of_RH`, and `shift_re_eq_divisibility_sum`.
- Downstream (`T3A_BFMShiftedMoment.lean`): `bfm_shifted_moment_Ncount`, `bfm_shifted_moment_rvm`,
  `bfm_harper_prime_shift_bound`, `bfm_homogeneous_shift_eq_zero`, and `bfm_homogeneous_moment`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset

namespace HardGapBarrier1.LandauGonek

noncomputable section

/-! ## 1. Dirichlet Polynomials & Exact Expansion under `RiemannHypothesis` -/

/-- Dirichlet polynomial `A(s) = ∑_{1 ≤ n ≤ X} a_n n^{-s}`. -/
def dirichletPolyAt (X : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, a n * (n : ℂ) ^ (-s)

/-- Diagonal mean-square weight `∑_{1 ≤ n ≤ X} |a_n|² / n`. -/
def dirichletPolyDiag (X : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 / (n : ℝ)

/-- Landau–Gonek prime-power shift `∑_{n=1}^X ∑_{k=2}^{⌊X/n⌋} Re(a_{kn} conj(a_n)) Λ(k) / (k n)`. -/
def dirichletPolyShift (X : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 2 (X / n),
    (a (k * n) * starRingEnd ℂ (a n)).re * Λ k / ((k * n : ℕ) : ℝ)

lemma dirichletPolyDiag_nonneg (X : ℕ) (a : ℕ → ℂ) : 0 ≤ dirichletPolyDiag X a :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Pointwise expansion of `|A(ρ)|²` on `Re ρ = 1 / 2` (so `1 - ρ = conj ρ`). -/
lemma norm_dirichletPolyAt_sq_of_re_half (X : ℕ) (a : ℕ → ℂ) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖dirichletPolyAt X a ρ‖ ^ 2 =
      dirichletPolyDiag X a +
      2 * (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        (a n * starRingEnd ℂ (a m) / (m : ℂ)) * ((m : ℂ) / (n : ℂ)) ^ ρ).re := by
  have hconj_ρ : starRingEnd ℂ ρ = 1 - ρ := by
    apply Complex.ext
    · simp [hρ]; norm_num
    · simp
  have hcpow_conj : ∀ n : ℕ, 1 ≤ n → starRingEnd ℂ ((n : ℂ) ^ (-ρ)) = (n : ℂ) ^ (ρ - 1) := fun n hn => by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne,
      ← Complex.exp_conj, map_mul, map_neg, hconj_ρ,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hnpos.le, Complex.conj_ofReal]
    congr 1; ring
  have hterm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (a n * (n : ℂ) ^ (-ρ)) * starRingEnd ℂ (a m * (m : ℂ) ^ (-ρ)) =
        (a n * starRingEnd ℂ (a m) / (m : ℂ)) * ((m : ℂ) / (n : ℂ)) ^ ρ := fun m n hm hn => by
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [map_mul, hcpow_conj m hm]
    have hpow : (n : ℂ) ^ (-ρ) * (m : ℂ) ^ (ρ - 1) = (m : ℂ)⁻¹ * ((m : ℂ) / (n : ℂ)) ^ ρ := by
      have hdiv_ne : (m : ℂ) / (n : ℂ) ≠ 0 := div_ne_zero hm_ne hn_ne
      rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hm_ne,
        Complex.cpow_def_of_ne_zero hdiv_ne]
      have hlog_div : Complex.log ((m : ℂ) / (n : ℂ)) = Complex.log (m : ℂ) - Complex.log (n : ℂ) := by
        rw [show (m : ℂ) / (n : ℂ) = (((m : ℝ) / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_log (div_pos hm_pos hn_pos).le, Real.log_div hm_pos.ne' hn_pos.ne',
          Complex.ofReal_sub, Complex.ofReal_log hm_pos.le, Complex.ofReal_log hn_pos.le]
        push_cast; rfl
      rw [hlog_div, ← Complex.exp_add]
      have hm1 : (m : ℂ)⁻¹ = Complex.exp (-Complex.log (m : ℂ)) := by
        rw [Complex.exp_neg, Complex.exp_log hm_ne]
      rw [hm1, ← Complex.exp_add]; congr 1; ring
    calc (a n * (n : ℂ) ^ (-ρ)) * (starRingEnd ℂ (a m) * (m : ℂ) ^ (ρ - 1))
        = a n * starRingEnd ℂ (a m) * ((n : ℂ) ^ (-ρ) * (m : ℂ) ^ (ρ - 1)) := by ring
      _ = a n * starRingEnd ℂ (a m) * ((m : ℂ)⁻¹ * ((m : ℂ) / (n : ℂ)) ^ ρ) := by rw [hpow]
      _ = (a n * starRingEnd ℂ (a m) / (m : ℂ)) * ((m : ℂ) / (n : ℂ)) ^ ρ := by rw [div_eq_mul_inv]; ring
  -- Expand ‖∑ f n‖² = (∑ f n * conj(∑ f m)).re = ∑_n ‖f n‖² + 2 * Re ∑_{n < m} f n * conj(f m)
  set f : ℕ → ℂ := fun n => a n * (n : ℂ) ^ (-ρ)
  have hsq : (‖∑ n ∈ Finset.Icc 1 X, f n‖ ^ 2 : ℝ) =
      (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X, f n * starRingEnd ℂ (f m)).re := by
    have hmul : (∑ n ∈ Finset.Icc 1 X, f n) * starRingEnd ℂ (∑ m ∈ Finset.Icc 1 X, f m) =
        ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X, f n * starRingEnd ℂ (f m) := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _
    have hnorm := Complex.mul_conj (∑ n ∈ Finset.Icc 1 X, f n)
    rw [hmul] at hnorm
    have hre := congrArg Complex.re hnorm
    rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
    exact hre.symm
  -- Split double sum into n = m, n < m, m < n
  have hsplit_inner : ∀ n ∈ Finset.Icc 1 X,
      ∑ m ∈ Finset.Icc 1 X, f n * starRingEnd ℂ (f m) =
        f n * starRingEnd ℂ (f n) +
        (∑ m ∈ Finset.Icc (n + 1) X, f n * starRingEnd ℂ (f m)) +
        (∑ m ∈ Finset.Icc 1 (n - 1), f n * starRingEnd ℂ (f m)) := fun n hn => by
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hpart : Finset.Icc 1 X = ({n} ∪ Finset.Icc (n + 1) X) ∪ Finset.Icc 1 (n - 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hd1 : Disjoint ({n} : Finset ℕ) (Finset.Icc (n + 1) X) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
    have hd2 : Disjoint ({n} ∪ Finset.Icc (n + 1) X) (Finset.Icc 1 (n - 1)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hm1 hm2; omega
    rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hswap : (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 (n - 1), f n * starRingEnd ℂ (f m)) =
      starRingEnd ℂ (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, f n * starRingEnd ℂ (f m)) := by
    rw [map_sum]
    simp_rw [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm (starRingEnd ℂ (f _))]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨n, m⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
    · intro ⟨n₁, m₁⟩ _ ⟨n₂, m₂⟩ _ h; simp only [Sigma.mk.injEq] at h
      exact Sigma.ext (eq_of_heq h.2) (heq_of_eq h.1)
    · intro ⟨m, n⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact ⟨⟨n, m⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩
    · intro ⟨n, m⟩ _; rfl
  have hdiag : (∑ n ∈ Finset.Icc 1 X, f n * starRingEnd ℂ (f n)).re = dirichletPolyDiag X a := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [hterm n n hn1 hn1, div_self (Nat.cast_ne_zero.mpr (by omega)), Complex.one_cpow, mul_one,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
      div_eq_mul_inv]
  have hoff : (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, f n * starRingEnd ℂ (f m)) =
      ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        (a n * starRingEnd ℂ (a m) / (m : ℂ)) * ((m : ℂ) / (n : ℂ)) ^ ρ := by
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
    exact hterm m n (by have := (Finset.mem_Icc.mp hn).1; have := (Finset.mem_Icc.mp hm).1; omega)
      (Finset.mem_Icc.mp hn).1
  unfold dirichletPolyAt
  rw [hsq, Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hswap, Complex.add_re, Complex.add_re, Complex.conj_re, hdiag, hoff]
  ring

/-- Exact zero-sum expansion of `∑_{T₀ < γ ≤ 2 T₀} m_ρ |A(ρ)|²` under `RiemannHypothesis`. -/
theorem dirichletPoly_sq_expand_of_RH (hRH : RiemannHypothesis) (X : ℕ) (T₀ : ℝ) (a : ℕ → ℂ) :
    ∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 =
      (Zeta23.Ncount T₀ (2 * T₀) : ℝ) * dirichletPolyDiag X a +
      2 * (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        (a n * starRingEnd ℂ (a m) / (m : ℂ)) *
          zeroSum T₀ (2 * T₀) (fun ρ => ((m : ℂ) / (n : ℂ)) ^ ρ)).re := by
  set Z := (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset
  have hN : (Zeta23.Ncount T₀ (2 * T₀) : ℝ) = ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) := by
    rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₀ (2 * T₀))]
    push_cast; rfl
  have hexp : ∀ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 =
      (Zeta23.zeroMult ρ : ℝ) * dirichletPolyDiag X a +
      2 * (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        (a n * starRingEnd ℂ (a m) / (m : ℂ)) *
          ((Zeta23.zeroMult ρ : ℂ) * ((m : ℂ) / (n : ℂ)) ^ ρ)).re := fun ρ hρ => by
    have hnt : Zeta23.IsNontrivialZero ρ := ((Zeta23.zerosIn_finite T₀ (2 * T₀)).mem_toFinset.mp hρ).1
    have hre : ρ.re = 1 / 2 := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hnt
    rw [norm_dirichletPolyAt_sq_of_re_half X a hre, mul_add]
    congr 1
    rw [← mul_assoc, mul_comm (Zeta23.zeroMult ρ : ℝ) 2, mul_assoc]
    congr 1
    have hpull : (Zeta23.zeroMult ρ : ℝ) *
        (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
          (a n * starRingEnd ℂ (a m) / (m : ℂ)) * ((m : ℂ) / (n : ℂ)) ^ ρ).re =
        (((Zeta23.zeroMult ρ : ℂ) *
          ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
            (a n * starRingEnd ℂ (a m) / (m : ℂ)) * ((m : ℂ) / (n : ℂ)) ^ ρ)).re := by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [hpull]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← hN, ← Finset.mul_sum]
  congr 2
  rw [← Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [zeroSum_eq_sum, Finset.mul_sum]

/-! ## 2. `BFM` `2310.03949v1` Theorem 3.1 (Exact `Ncount` & `RvM` Forms) -/

/-- Algebra identity turning the divisibility main term `∑_{n < m ≤ X, n ∣ m} a_n conj(a_m) Λ(m/n) / m`
into `dirichletPolyShift X a`. -/
lemma shift_re_eq_divisibility_sum (X : ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
      (a n * starRingEnd ℂ (a m) / (m : ℂ)) *
        ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ)).re =
      dirichletPolyShift X a := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
  rw [Complex.re_sum]
  -- Filter to multiples m = k * n with 2 ≤ k ≤ X / n
  have hfilt : (∑ m ∈ Finset.Icc (n + 1) X,
      ((a n * starRingEnd ℂ (a m) / (m : ℂ)) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ)).re) =
      ∑ m ∈ (Finset.Icc (n + 1) X).filter (fun m => n ∣ m),
        (a m * starRingEnd ℂ (a n)).re * Λ (m / n) / (m : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (n + 1) X) (fun m => n ∣ m)]
    have h0 : ∑ m ∈ (Finset.Icc (n + 1) X).filter (fun m => ¬(n ∣ m)),
        ((a n * starRingEnd ℂ (a m) / (m : ℂ)) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ)).re = 0 :=
      Finset.sum_eq_zero fun m hm => by simp [(Finset.mem_filter.mp hm).2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdvd : n ∣ m := (Finset.mem_filter.mp hm).2
    rw [ite_eq_left_iff.mpr fun h => absurd hdvd h]
    have hre_conj : (a n * starRingEnd ℂ (a m)).re = (a m * starRingEnd ℂ (a n)).re := by
      rw [← Complex.conj_re (a m * starRingEnd ℂ (a n)), map_mul, Complex.conj_conj, mul_comm]
    have hterm_eq : (a n * starRingEnd ℂ (a m) / (m : ℂ)) * ((Λ (m / n) : ℝ) : ℂ) =
        ((Λ (m / n) / (m : ℝ) : ℝ) : ℂ) * (a n * starRingEnd ℂ (a m)) := by
      rw [Complex.ofReal_div, Complex.ofReal_natCast]; ring
    rw [hterm_eq, Complex.re_ofReal_mul, hre_conj]; ring
  rw [hfilt]
  refine Finset.sum_bij (fun m _ => m / n) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hmIcc, hdvd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hnm, hmX⟩ := Finset.mem_Icc.mp hmIcc
    rw [Finset.mem_Icc]
    refine ⟨?_, Nat.div_le_div_right hmX⟩
    obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left k (by omega)]
    by_contra hlt; push Not at hlt
    have : k ≤ 1 := by omega
    have : n * k ≤ n * 1 := Nat.mul_le_mul_left n this
    omega
  · intro m₁ hm₁ m₂ hm₂ heq
    have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2
    have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2
    rw [← h1, ← h2, heq]
  · intro k hk
    obtain ⟨hk2, hkX⟩ := Finset.mem_Icc.mp hk
    refine ⟨k * n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨k, mul_comm k n⟩⟩,
      Nat.mul_div_cancel k (by omega)⟩
    · nlinarith
    · exact (Nat.mul_le_mul_right n hkX).trans (Nat.div_mul_le_self X n)
  · intro m hm
    have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
    rw [mul_comm (m / n) n, h1]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `dirichletPolyDiag_nonneg` at `X = 2` and `a = 1`. -/
example : 0 ≤ dirichletPolyDiag 2 (fun _ => (1 : ℂ)) :=
  dirichletPolyDiag_nonneg 2 (fun _ => 1)

end HardGapBarrier1.LandauGonek
