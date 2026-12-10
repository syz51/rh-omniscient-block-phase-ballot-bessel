/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_BFMPart2_Expand
import FormalMath.Zeta23.RvM.Statement
import FormalMath.Zeta23.GammaFacts.Complete
import FormalMath.Zeta23.ChebyshevPart2

/-!
# Track 3A — `BFM` `2310.03949v1` Thm. 3.1 Shifted Dirichlet-Polynomial Mean-Value Theorem

100%-Pure-Mathlib proof of the Bui–Florea–Milinovich (`2310.03949v1` Thm. 3.1) shifted
discrete mean-value theorem on the dyadic zero window `T₀ < γ ≤ 2 T₀` under `RiemannHypothesis`,
together with the Track-3B (`HarperComb`) corollaries:
- `bfm_shifted_moment_Ncount` & `bfm_shifted_moment_rvm` (`BFM` Thm. 3.1),
- `bfm_harper_prime_shift_bound` (Harper holomorphic `E_I` prime-power shift via Mertens),
- `bfm_homogeneous_shift_eq_zero` & `bfm_homogeneous_moment` (homogeneous degree-`m` vanishing).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset

namespace HardGapBarrier1.LandauGonek

noncomputable section

/-- **`BFM` `2310.03949v1` Theorem 3.1 (exact `Ncount` form)**, 100% Pure-Mathlib under
`RiemannHypothesis`: for all `2 ≤ X`, `10 ≤ T₀`, and arbitrary `a : ℕ → ℂ`,
`∑_{T₀ < γ ≤ 2 T₀} m_ρ |A(ρ)|² = N(T₀, 2T₀) ∑ |a_n|²/n - (T₀/π) Re ∑_{kn ≤ X} a_{kn} conj(a_n) Λ(k)/(kn) + O(X (log(X T₀))² ∑ |a_n|²/n)`. -/
theorem bfm_shifted_moment_Ncount :
    ∃ C : ℝ, 0 < C ∧ (RiemannHypothesis → ∀ (X : ℕ) (T₀ : ℝ) (a : ℕ → ℂ),
      2 ≤ X → 10 ≤ T₀ →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2) -
        ((Zeta23.Ncount T₀ (2 * T₀) : ℝ) * dirichletPolyDiag X a -
          (T₀ / Real.pi) * dirichletPolyShift X a)| ≤
        C * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * dirichletPolyDiag X a) := by
  obtain ⟨CLG, hCLG_pos, hLG⟩ := landau_gonek_rat
  refine ⟨2000 * CLG, by positivity, fun hRH X T₀ a hX hT₀ => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogXT₀_pos : 0 < Real.log ((X : ℝ) * T₀) := Real.log_pos (by nlinarith)
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log ((X : ℝ) * T₀) :=
    Real.log_le_log hXpos (by nlinarith)
  have hlog2T₀_le : Real.log (2 * T₀) ≤ Real.log ((X : ℝ) * T₀) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog2XT₀_le : Real.log (2 * (X : ℝ) * T₀) ≤ 2 * Real.log ((X : ℝ) * T₀) := by
    have hXT₀_ge2 : (2 : ℝ) ≤ (X : ℝ) * T₀ := by nlinarith
    have hsq : 2 * (X : ℝ) * T₀ ≤ ((X : ℝ) * T₀) ^ (2 : ℕ) := by
      calc 2 * (X : ℝ) * T₀ = 2 * ((X : ℝ) * T₀) := by ring
        _ ≤ ((X : ℝ) * T₀) * ((X : ℝ) * T₀) := mul_le_mul_of_nonneg_right hXT₀_ge2 (by positivity)
        _ = ((X : ℝ) * T₀) ^ (2 : ℕ) := by ring
    calc Real.log (2 * (X : ℝ) * T₀) ≤ Real.log (((X : ℝ) * T₀) ^ (2 : ℕ)) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log ((X : ℝ) * T₀) := by rw [Real.log_pow]; push_cast; ring
  have hll_le : Real.log (Real.log (3 * (X : ℝ))) ≤ 4 * Real.sqrt (Real.log (X : ℝ)) := by
    have hlog3X : Real.log (3 * (X : ℝ)) ≤ 3 * Real.log (X : ℝ) := by
      have hsq : 3 ≤ (X : ℝ) ^ (2 : ℕ) := by nlinarith
      have h3 : 3 * (X : ℝ) ≤ (X : ℝ) ^ (3 : ℕ) := by
        calc 3 * (X : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) * (X : ℝ) := mul_le_mul_of_nonneg_right hsq hXpos.le
          _ = (X : ℝ) ^ (3 : ℕ) := by ring
      calc Real.log (3 * (X : ℝ)) ≤ Real.log ((X : ℝ) ^ (3 : ℕ)) := Real.log_le_log (by positivity) h3
        _ = 3 * Real.log (X : ℝ) := by rw [Real.log_pow]; push_cast; ring
    have hsq3 : Real.sqrt (3 * Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num)]
      have h3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
    calc Real.log (Real.log (3 * (X : ℝ)))
        ≤ Real.log (3 * Real.log (X : ℝ)) := Real.log_le_log (Real.log_pos (by linarith)) hlog3X
      _ = 2 * Real.log (Real.sqrt (3 * Real.log (X : ℝ))) := by
          rw [Real.log_sqrt (by positivity)]; ring
      _ ≤ 2 * (Real.sqrt (3 * Real.log (X : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))) (by norm_num)
      _ ≤ 4 * Real.sqrt (Real.log (X : ℝ)) := by linarith
  -- Rewrite the LHS difference using dirichletPoly_sq_expand_of_RH + shift_re_eq_divisibility_sum
  have hdiff_eq :
      (∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2) -
      ((Zeta23.Ncount T₀ (2 * T₀) : ℝ) * dirichletPolyDiag X a -
        (T₀ / Real.pi) * dirichletPolyShift X a) =
      2 * (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        (a n * starRingEnd ℂ (a m) / (m : ℂ)) *
          (zeroSum T₀ (2 * T₀) (fun ρ => ((m : ℂ) / (n : ℂ)) ^ ρ) +
            ((T₀ / (2 * Real.pi) : ℝ) : ℂ) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ))).re := by
    rw [dirichletPoly_sq_expand_of_RH hRH X T₀ a]
    have hshift : (T₀ / Real.pi) * dirichletPolyShift X a =
        2 * (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
          (a n * starRingEnd ℂ (a m) / (m : ℂ)) *
            (((T₀ / (2 * Real.pi) : ℝ) : ℂ) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ))).re := by
      rw [← shift_re_eq_divisibility_sum X a]
      have hpull : (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
            (a n * starRingEnd ℂ (a m) / (m : ℂ)) *
              (((T₀ / (2 * Real.pi) : ℝ) : ℂ) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ))) =
          ((T₀ / (2 * Real.pi) : ℝ) : ℂ) *
            ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
              (a n * starRingEnd ℂ (a m) / (m : ℂ)) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hpull, Complex.re_ofReal_mul]; ring
    rw [hshift]
    have hadd : (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
          (a n * starRingEnd ℂ (a m) / (m : ℂ)) *
            (zeroSum T₀ (2 * T₀) (fun ρ => ((m : ℂ) / (n : ℂ)) ^ ρ) +
              ((T₀ / (2 * Real.pi) : ℝ) : ℂ) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ))) =
        (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
          (a n * starRingEnd ℂ (a m) / (m : ℂ)) *
            zeroSum T₀ (2 * T₀) (fun ρ => ((m : ℂ) / (n : ℂ)) ^ ρ)) +
        (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
          (a n * starRingEnd ℂ (a m) / (m : ℂ)) *
            (((T₀ / (2 * Real.pi) : ℝ) : ℂ) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hadd, Complex.add_re]; ring
  rw [hdiff_eq, abs_mul, abs_of_pos two_pos]
  -- Bound each off-diagonal term by landau_gonek_rat and sum via Σ₂, Σ₃, Σ₄
  have hnorm_sum :
      |(∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        (a n * starRingEnd ℂ (a m) / (m : ℂ)) *
          (zeroSum T₀ (2 * T₀) (fun ρ => ((m : ℂ) / (n : ℂ)) ^ ρ) +
            ((T₀ / (2 * Real.pi) : ℝ) : ℂ) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ))).re| ≤
      CLG * (2 * Real.log ((X : ℝ) * T₀) * (4 * Real.sqrt (Real.log (X : ℝ))) *
          (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ * ‖a n‖ / (n : ℝ)) +
        (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
          ‖a m‖ * ‖a n‖ * Real.log ((m : ℝ) / (n : ℝ)) /
            ((n : ℝ) * distNearestPrimePow ((m : ℝ) / (n : ℝ)))) +
        Real.log ((X : ℝ) * T₀) *
          (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
            ‖a m‖ * ‖a n‖ / ((m : ℝ) * Real.log ((m : ℝ) / (n : ℝ))))) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hinner : ∀ n ∈ Finset.Icc 1 X,
        ‖∑ m ∈ Finset.Icc (n + 1) X,
          (a n * starRingEnd ℂ (a m) / (m : ℂ)) *
            (zeroSum T₀ (2 * T₀) (fun ρ => ((m : ℂ) / (n : ℂ)) ^ ρ) +
              ((T₀ / (2 * Real.pi) : ℝ) : ℂ) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ))‖ ≤
        ∑ m ∈ Finset.Icc (n + 1) X, CLG * (
          2 * Real.log ((X : ℝ) * T₀) * (4 * Real.sqrt (Real.log (X : ℝ))) * (‖a m‖ * ‖a n‖ / (n : ℝ)) +
          ‖a m‖ * ‖a n‖ * Real.log ((m : ℝ) / (n : ℝ)) /
            ((n : ℝ) * distNearestPrimePow ((m : ℝ) / (n : ℝ))) +
          Real.log ((X : ℝ) * T₀) * (‖a m‖ * ‖a n‖ / ((m : ℝ) * Real.log ((m : ℝ) / (n : ℝ))))) := by
      intro n hn
      obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      obtain ⟨hnm, hmX⟩ := Finset.mem_Icc.mp hm
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      set y : ℝ := (m : ℝ) / (n : ℝ)
      have hy1 : 1 < y := (one_lt_div hn_pos).mpr (by exact_mod_cast hnm)
      have hyX : y ≤ (X : ℝ) := (div_le_iff₀ hn_pos).mpr
        (by nlinarith [show (m : ℝ) ≤ (X : ℝ) by exact_mod_cast hmX, show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1])
      have hrat := hLG m n T₀ hn1 hnm hT₀
      have hcoef : ‖a n * starRingEnd ℂ (a m) / (m : ℂ)‖ = ‖a m‖ * ‖a n‖ / (m : ℝ) := by
        rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast, mul_comm]
      rw [norm_mul, hcoef]
      have h1 : y * Real.log (2 * y * T₀) * Real.log (Real.log (3 * y)) ≤
          y * (2 * Real.log ((X : ℝ) * T₀)) * (4 * Real.sqrt (Real.log (X : ℝ))) := by
        have hl1 : Real.log (2 * y * T₀) ≤ 2 * Real.log ((X : ℝ) * T₀) :=
          (Real.log_le_log (by positivity) (by nlinarith)).trans hlog2XT₀_le
        have hl2 : Real.log (Real.log (3 * y)) ≤ 4 * Real.sqrt (Real.log (X : ℝ)) :=
          (Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) (by linarith))).trans hll_le
        have hl1_nn : 0 ≤ Real.log (2 * y * T₀) := Real.log_nonneg (by nlinarith)
        have hl2_nn : 0 ≤ Real.log (Real.log (3 * y)) := Real.log_nonneg (by
          have : Real.exp 1 ≤ 3 * y := by linarith [Real.exp_one_lt_d9]
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (3 * y) := Real.log_le_log (Real.exp_pos 1) this)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hl1 (by positivity)) hl2 hl2_nn (by positivity)
      have h2 : Real.log y * min T₀ (y / distNearestPrimePow y) ≤ Real.log y * (y / distNearestPrimePow y) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.log_pos hy1).le
      have h3 : Real.log (2 * T₀) * min T₀ (1 / Real.log y) ≤ Real.log ((X : ℝ) * T₀) * (1 / Real.log y) :=
        mul_le_mul hlog2T₀_le (min_le_right _ _) (le_min (by linarith) (div_nonneg zero_le_one (Real.log_pos hy1).le))
          hlogXT₀_pos.le
      have hcomb : ‖zeroSum T₀ (2 * T₀) (fun ρ => ((m : ℂ) / (n : ℂ)) ^ ρ) +
            ((T₀ / (2 * Real.pi) : ℝ) : ℂ) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ)‖ ≤
          CLG * (y * (2 * Real.log ((X : ℝ) * T₀)) * (4 * Real.sqrt (Real.log (X : ℝ))) +
            Real.log y * (y / distNearestPrimePow y) +
            Real.log ((X : ℝ) * T₀) * (1 / Real.log y)) := by
        dsimp only at hrat
        exact hrat.trans (mul_le_mul_of_nonneg_left (by linarith) hCLG_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (mul_nonneg (norm_nonneg (a m)) (norm_nonneg (a n))) hm_pos.le)
      have halg : ‖a m‖ * ‖a n‖ / (m : ℝ) *
          (CLG * (y * (2 * Real.log ((X : ℝ) * T₀)) * (4 * Real.sqrt (Real.log (X : ℝ))) +
            Real.log y * (y / distNearestPrimePow y) +
            Real.log ((X : ℝ) * T₀) * (1 / Real.log y))) =
          CLG * (2 * Real.log ((X : ℝ) * T₀) * (4 * Real.sqrt (Real.log (X : ℝ))) * (‖a m‖ * ‖a n‖ / (n : ℝ)) +
            ‖a m‖ * ‖a n‖ * Real.log ((m : ℝ) / (n : ℝ)) /
              ((n : ℝ) * distNearestPrimePow ((m : ℝ) / (n : ℝ))) +
            Real.log ((X : ℝ) * T₀) * (‖a m‖ * ‖a n‖ / ((m : ℝ) * Real.log ((m : ℝ) / (n : ℝ))))) := by
        simp only [y]; field_simp
      linarith
    refine (Finset.sum_le_sum hinner).trans_eq ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  set S := dirichletPolyDiag X a
  have hS_nn : 0 ≤ S := dirichletPolyDiag_nonneg X a
  have hσ2 : _ ≤ 2 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) * S := bfm_sigma2_bound hX a
  have hσ3 : _ ≤ 600 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * S := bfm_sigma3_bound hX a
  have hσ4 : _ ≤ 3 * (X : ℝ) * Real.log (X : ℝ) * S := bfm_sigma4_bound hX a
  have hlog_mul_S : ∀ c : ℝ, 0 ≤ c → c * (X : ℝ) * Real.log ((X : ℝ) * T₀) * Real.log (X : ℝ) * S ≤
      c * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * S := fun c hc => by
    have h1 := mul_le_mul_of_nonneg_left hlogX_le (by positivity : 0 ≤ c * (X : ℝ) * Real.log ((X : ℝ) * T₀))
    calc c * (X : ℝ) * Real.log ((X : ℝ) * T₀) * Real.log (X : ℝ) * S
        ≤ c * (X : ℝ) * Real.log ((X : ℝ) * T₀) * Real.log ((X : ℝ) * T₀) * S := mul_le_mul_of_nonneg_right h1 hS_nn
      _ = c * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * S := by ring
  have hterm2 : 2 * Real.log ((X : ℝ) * T₀) * (4 * Real.sqrt (Real.log (X : ℝ))) *
      (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ * ‖a n‖ / (n : ℝ)) ≤
      16 * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * S := by
    have hmul := mul_le_mul_of_nonneg_left hσ2 (by positivity : 0 ≤ 2 * Real.log ((X : ℝ) * T₀) * (4 * Real.sqrt (Real.log (X : ℝ))))
    have hrew : 2 * Real.log ((X : ℝ) * T₀) * (4 * Real.sqrt (Real.log (X : ℝ))) *
        (2 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) * S) =
        16 * (X : ℝ) * Real.log ((X : ℝ) * T₀) * Real.log (X : ℝ) * S := by
      calc _ = 16 * (X : ℝ) * Real.log ((X : ℝ) * T₀) * (Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ))) * S := by ring
        _ = _ := by rw [Real.mul_self_sqrt hlogX_pos.le]
    exact (hmul.trans_eq hrew).trans (hlog_mul_S 16 (by norm_num))
  have hterm3 : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        ‖a m‖ * ‖a n‖ * Real.log ((m : ℝ) / (n : ℝ)) /
          ((n : ℝ) * distNearestPrimePow ((m : ℝ) / (n : ℝ))) ≤
      600 * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * S :=
    hσ3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) hS_nn)
  have hterm4 : Real.log ((X : ℝ) * T₀) *
      (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        ‖a m‖ * ‖a n‖ / ((m : ℝ) * Real.log ((m : ℝ) / (n : ℝ)))) ≤
      3 * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * S :=
    ((mul_le_mul_of_nonneg_left hσ4 hlogXT₀_pos.le).trans_eq (by ring)).trans (hlog_mul_S 3 (by norm_num))
  have htot := hnorm_sum.trans (mul_le_mul_of_nonneg_left (show _ ≤ 619 * ((X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * S) by linarith) hCLG_pos.le)
  have hpos : 0 ≤ CLG * ((X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * S) := by positivity
  calc 2 * _ ≤ 2 * (CLG * (619 * ((X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * S))) := mul_le_mul_of_nonneg_left htot (by norm_num)
    _ = 1238 * (CLG * ((X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * S)) := by ring
    _ ≤ 2000 * (CLG * ((X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * S)) := by linarith
    _ = 2000 * CLG * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * S := by ring

/-- **`BFM` `2310.03949v1` Theorem 3.1 (Riemann–von Mangoldt asymptotic form)** using
`Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts`. -/
theorem bfm_shifted_moment_rvm :
    ∃ C T_min : ℝ, 0 < C ∧ 10 ≤ T_min ∧ (RiemannHypothesis → ∀ (X : ℕ) (T₀ : ℝ) (a : ℕ → ℂ),
      2 ≤ X → T_min ≤ T₀ →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2) -
        (T₀ / (2 * Real.pi) * Zeta23.ell1 T₀ * dirichletPolyDiag X a -
          (T₀ / Real.pi) * dirichletPolyShift X a)| ≤
        C * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * dirichletPolyDiag X a) := by
  obtain ⟨C1, hC1, hBFM⟩ := bfm_shifted_moment_Ncount
  obtain ⟨C2, T2, hRvM⟩ := (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts).main
  refine ⟨C1 + |C2| + 1, max 10 T2, by positivity, le_max_left _ _, fun hRH X T₀ a hX hT₀ => ?_⟩
  have hT10 : 10 ≤ T₀ := (le_max_left _ _).trans hT₀
  have hT2 : T2 ≤ T₀ := (le_max_right _ _).trans hT₀
  have h1 := hBFM hRH X T₀ a hX hT10
  have h2 := hRvM T₀ hT2
  rw [Zeta23.zetaZeroConfig_N] at h2
  have hS_nn : 0 ≤ dirichletPolyDiag X a := dirichletPolyDiag_nonneg X a
  have hlog_le : Real.log T₀ ≤ (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 := by
    have hlog1 : 1 ≤ Real.log ((X : ℝ) * T₀) := by
      have : Real.exp 1 ≤ (X : ℝ) * T₀ := by
        have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        nlinarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((X : ℝ) * T₀) := Real.log_le_log (Real.exp_pos 1) this
    have hlog_m : Real.log T₀ ≤ Real.log ((X : ℝ) * T₀) :=
      Real.log_le_log (by linarith) (by nlinarith [show (2 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX])
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    nlinarith
  have hdiff_split :
      (∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2) -
      (T₀ / (2 * Real.pi) * Zeta23.ell1 T₀ * dirichletPolyDiag X a -
        (T₀ / Real.pi) * dirichletPolyShift X a) =
      ((∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2) -
        ((Zeta23.Ncount T₀ (2 * T₀) : ℝ) * dirichletPolyDiag X a -
          (T₀ / Real.pi) * dirichletPolyShift X a)) +
      ((Zeta23.Ncount T₀ (2 * T₀) : ℝ) - T₀ / (2 * Real.pi) * Zeta23.ell1 T₀) *
        dirichletPolyDiag X a := by ring
  rw [hdiff_split]
  have htri := abs_add_le
    ((∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
      (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2) -
      ((Zeta23.Ncount T₀ (2 * T₀) : ℝ) * dirichletPolyDiag X a -
        (T₀ / Real.pi) * dirichletPolyShift X a))
    (((Zeta23.Ncount T₀ (2 * T₀) : ℝ) - T₀ / (2 * Real.pi) * Zeta23.ell1 T₀) *
      dirichletPolyDiag X a)
  rw [abs_mul, abs_of_nonneg hS_nn] at htri
  have h2' : |(Zeta23.Ncount T₀ (2 * T₀) : ℝ) - T₀ / (2 * Real.pi) * Zeta23.ell1 T₀| ≤
      (|C2| + 1) * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 := by
    have hC2_le : C2 * Real.log T₀ ≤ |C2| * Real.log T₀ :=
      mul_le_mul_of_nonneg_right (le_abs_self C2) (Real.log_nonneg (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ |C2| + 1)
    have hlogT0 : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
    nlinarith
  have h2S := mul_le_mul_of_nonneg_right h2' hS_nn
  linarith

/-! ## 3. Track 3B (`HarperComb`) Corollaries -/

/-- **Track 3B Corollary 1 (Harper Holomorphic `E_I` Prime-Shift Bound)**:
If `a` is `B`-smooth (`1 ≤ B`) and satisfies the Harper factorial prime-power recursion
`a n ≠ 0 → ‖a (p^r * n)‖ ≤ (k^r / r!) * ‖a n‖` (`k ≥ 0`), then
`|dirichletPolyShift X a| ≤ (k * (log B + log 4 + 4) + 100 * k² * exp(k/2)) * dirichletPolyDiag X a`. -/
theorem bfm_harper_prime_shift_bound {X : ℕ} {B k : ℝ} (hB : 1 ≤ B) (hk : 0 ≤ k) (a : ℕ → ℂ)
    (hsmooth : ∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0)
    (hrec : ∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
      ‖a (p ^ r * n)‖ ≤ k ^ r / (Nat.factorial r : ℝ) * ‖a n‖) :
    |dirichletPolyShift X a| ≤
      (k * (Real.log B + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2)) *
        dirichletPolyDiag X a := by
  have hS_nn : 0 ≤ dirichletPolyDiag X a := dirichletPolyDiag_nonneg X a
  -- Bound inner sum over q ∈ Icc 2 (X / n) uniformly in n ∈ Icc 1 X
  have hinner : ∀ n ∈ Finset.Icc 1 X,
      |∑ q ∈ Finset.Icc 2 (X / n), (a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| ≤
        (k * (Real.log B + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2)) *
          (‖a n‖ ^ 2 / (n : ℝ)) := by
    intro n hn
    by_cases han : a n = 0
    · simp [han]
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    set I := Finset.Icc 2 (X / n)
    rw [← Finset.sum_filter_add_sum_filter_not I Nat.Prime]
    -- 1. Primes q = p ≤ B: bounded by k * (log B + log 4 + 4) * (|a_n|²/n) via Mertens' theorem
    have hprimes : ∑ p ∈ I.filter Nat.Prime,
        |(a (p * n) * starRingEnd ℂ (a n)).re * Λ p / ((p * n : ℕ) : ℝ)| ≤
        k * (Real.log B + Real.log 4 + 4) * (‖a n‖ ^ 2 / (n : ℝ)) := by
      have hsub : (I.filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ B) ⊆ Finset.Ioc 0 ⌊B⌋₊ := fun p hp => by
        obtain ⟨hpI, hle⟩ := Finset.mem_filter.mp hp
        have hp_pr := (Finset.mem_filter.mp hpI).2
        rw [Finset.mem_Ioc]
        exact ⟨hp_pr.pos, Nat.le_floor hle⟩
      rw [← Finset.sum_filter_add_sum_filter_not (I.filter Nat.Prime) (fun p : ℕ => (p : ℝ) ≤ B)]
      have hbig0 : ∑ p ∈ (I.filter Nat.Prime).filter (fun p : ℕ => ¬((p : ℝ) ≤ B)),
          |(a (p * n) * starRingEnd ℂ (a n)).re * Λ p / ((p * n : ℕ) : ℝ)| = 0 :=
        Finset.sum_eq_zero fun p hp => by
          obtain ⟨hpI, hgt⟩ := Finset.mem_filter.mp hp
          have hp_pr := (Finset.mem_filter.mp hpI).2
          have ha0 : a (p * n) = 0 := hsmooth (p * n) ⟨p, hp_pr, dvd_mul_right p n, not_le.mp hgt⟩
          simp [ha0]
      rw [hbig0, add_zero]
      have hterm : ∀ p ∈ (I.filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ B),
          |(a (p * n) * starRingEnd ℂ (a n)).re * Λ p / ((p * n : ℕ) : ℝ)| ≤
            (k * (‖a n‖ ^ 2 / (n : ℝ))) * (Λ p / (p : ℝ)) := fun p hp => by
        have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hrec1 := hrec p 1 n hp_pr le_rfl hn1 han
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hrec1
        have hre : |(a (p * n) * starRingEnd ℂ (a n)).re| ≤ k * ‖a n‖ ^ 2 := by
          calc |(a (p * n) * starRingEnd ℂ (a n)).re|
              ≤ ‖a (p * n) * starRingEnd ℂ (a n)‖ := Complex.abs_re_le_norm _
            _ = ‖a (p * n)‖ * ‖a n‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ (k * ‖a n‖) * ‖a n‖ := mul_le_mul_of_nonneg_right hrec1 (norm_nonneg _)
            _ = k * ‖a n‖ ^ 2 := by ring
        rw [abs_div, abs_mul, abs_of_nonneg (a := Λ p) ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_nonneg (a := ((p * n : ℕ) : ℝ)) (Nat.cast_nonneg _), Nat.cast_mul]
        calc |(a (p * n) * starRingEnd ℂ (a n)).re| * Λ p / ((p : ℝ) * (n : ℝ))
            ≤ (k * ‖a n‖ ^ 2) * Λ p / ((p : ℝ) * (n : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hre ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
          _ = (k * (‖a n‖ ^ 2 / (n : ℝ))) * (Λ p / (p : ℝ)) := by ring
      have hmert := Zeta23.Cheb.mertensFirst hB
      have hmert_hi : ∑ p ∈ Finset.Ioc 0 ⌊B⌋₊, Λ p / (p : ℝ) ≤ Real.log B + Real.log 4 + 4 := by
        linarith [(abs_le.mp hmert).2]
      calc _ ≤ ∑ p ∈ (I.filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ B),
              (k * (‖a n‖ ^ 2 / (n : ℝ))) * (Λ p / (p : ℝ)) := Finset.sum_le_sum hterm
        _ = (k * (‖a n‖ ^ 2 / (n : ℝ))) * ∑ p ∈ (I.filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ B), Λ p / (p : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (k * (‖a n‖ ^ 2 / (n : ℝ))) * ∑ p ∈ Finset.Ioc 0 ⌊B⌋₊, Λ p / (p : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)) (by positivity)
        _ ≤ (k * (‖a n‖ ^ 2 / (n : ℝ))) * (Real.log B + Real.log 4 + 4) :=
            mul_le_mul_of_nonneg_left hmert_hi (by positivity)
        _ = k * (Real.log B + Real.log 4 + 4) * (‖a n‖ ^ 2 / (n : ℝ)) := by ring
    -- 2. Proper prime powers q = p^r (r ≥ 2): bounded by 100 * k² * exp(k/2) * (|a_n|²/n)
    have hpp : ∑ q ∈ I.filter (fun q => ¬Nat.Prime q),
        |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| ≤
        100 * k ^ 2 * Real.exp (k / 2) * (‖a n‖ ^ 2 / (n : ℝ)) := by
      set P2 := (I.filter (fun q => ¬Nat.Prime q)).filter IsPrimePow
      have hfilt : ∑ q ∈ I.filter (fun q => ¬Nat.Prime q),
          |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| =
          ∑ q ∈ P2, |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| := by
        rw [← Finset.sum_filter_add_sum_filter_not (I.filter (fun q => ¬Nat.Prime q)) IsPrimePow]
        have h0 : ∑ q ∈ (I.filter (fun q => ¬Nat.Prime q)).filter (fun q => ¬IsPrimePow q),
            |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| = 0 :=
          Finset.sum_eq_zero fun q hq => by
            rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hq).2]; simp
        rw [h0, add_zero]
      rw [hfilt]
      -- Inject q = p^r ∈ P2 via q ↦ (p, r - 2) into (Icc 2 X) × (range (X + 1))
      set φ : ℕ → ℕ × ℕ := fun q => (q.minFac, q.factorization q.minFac - 2)
      set box : Finset (ℕ × ℕ) := Finset.Icc 2 (X + 2) ×ˢ Finset.range (X + 2)
      have hmaps : ∀ q ∈ P2, φ q ∈ box := fun q hq => by
        have hppq := (Finset.mem_filter.mp hq).2
        have hqI := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        obtain ⟨p, r, hp, hr0, hpr⟩ := (isPrimePow_nat_iff q).mp hppq
        have hmf : q.minFac = p := by rw [← hpr, minFac_prime_pow hp (by omega)]
        have hfac : q.factorization p = r := by rw [← hpr, hp.factorization_pow]; simp
        have hqX : q ≤ X := (Finset.mem_Icc.mp hqI).2.trans (Nat.div_le_self X n)
        have hp_le : p ≤ X + 2 := by
          have : p ≤ p ^ r := Nat.le_self_pow (by omega) p
          omega
        have hr_lt : r - 2 < X + 2 := by
          have : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
          have : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
          omega
        simp only [box, φ, hmf, hfac, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
        exact ⟨⟨hp.two_le, hp_le⟩, hr_lt⟩
      have hinj : Set.InjOn φ (P2 : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq => by
        obtain ⟨p₁, r₁, hp₁, hr₁, hpr₁⟩ := (isPrimePow_nat_iff q₁).mp (Finset.mem_filter.mp hq₁).2
        obtain ⟨p₂, r₂, hp₂, hr₂, hpr₂⟩ := (isPrimePow_nat_iff q₂).mp (Finset.mem_filter.mp hq₂).2
        have hnot₁ : ¬Nat.Prime q₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
        have hnot₂ : ¬Nat.Prime q₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
        have hr1_ge : 2 ≤ r₁ := by
          by_contra hlt; push Not at hlt; have : r₁ = 1 := by omega
          subst this; rw [pow_one] at hpr₁; exact hnot₁ (hpr₁ ▸ hp₁)
        have hr2_ge : 2 ≤ r₂ := by
          by_contra hlt; push Not at hlt; have : r₂ = 1 := by omega
          subst this; rw [pow_one] at hpr₂; exact hnot₂ (hpr₂ ▸ hp₂)
        have hmf₁ : q₁.minFac = p₁ := by rw [← hpr₁, minFac_prime_pow hp₁ (by omega)]
        have hmf₂ : q₂.minFac = p₂ := by rw [← hpr₂, minFac_prime_pow hp₂ (by omega)]
        have hfac₁ : q₁.factorization p₁ = r₁ := by rw [← hpr₁, hp₁.factorization_pow]; simp
        have hfac₂ : q₂.factorization p₂ = r₂ := by rw [← hpr₂, hp₂.factorization_pow]; simp
        simp only [φ, hmf₁, hmf₂, hfac₁, hfac₂, Prod.mk.injEq] at heq
        rw [← hpr₁, ← hpr₂, heq.1, show r₁ = r₂ by omega]
      have hterm : ∀ q ∈ P2,
          |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| ≤
            k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) *
              ((Λ (φ q).1 / ((φ q).1 : ℝ) ^ (3 / 2 : ℝ)) *
                ((k / 2) ^ (φ q).2 / (Nat.factorial (φ q).2 : ℝ))) := fun q hq => by
        obtain ⟨p, r, hp, hr0, hpr⟩ := (isPrimePow_nat_iff q).mp (Finset.mem_filter.mp hq).2
        have hnot : ¬Nat.Prime q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        have hr2 : 2 ≤ r := by
          by_contra hlt; push Not at hlt; have : r = 1 := by omega
          subst this; rw [pow_one] at hpr; exact hnot (hpr ▸ hp)
        have hmf : q.minFac = p := by rw [← hpr, minFac_prime_pow hp (by omega)]
        have hfac : q.factorization p = r := by rw [← hpr, hp.factorization_pow]; simp
        have hrec_q := hrec p r n hp (by omega) hn1 han
        rw [hpr] at hrec_q
        have hre : |(a (q * n) * starRingEnd ℂ (a n)).re| ≤
            (k ^ r / (Nat.factorial r : ℝ)) * ‖a n‖ ^ 2 := by
          calc |(a (q * n) * starRingEnd ℂ (a n)).re|
              ≤ ‖a (q * n)‖ * ‖a n‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
            _ ≤ (k ^ r / (Nat.factorial r : ℝ) * ‖a n‖) * ‖a n‖ := mul_le_mul_of_nonneg_right hrec_q (norm_nonneg _)
            _ = (k ^ r / (Nat.factorial r : ℝ)) * ‖a n‖ ^ 2 := by ring
        have hΛeq : Λ q = Λ p := by
          rw [← hpr, ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hp]
        -- p^r ≥ p^(3/2) * 2^(r - 2) and r! ≥ (r - 2)!
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hpr_ge : (p : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (r - 2) ≤ (q : ℝ) := by
          have hr_eq : r = 2 + (r - 2) := by omega
          have hq_eq : (q : ℝ) = (p : ℝ) ^ (2 : ℕ) * (p : ℝ) ^ (r - 2) := by
            rw [← hpr, Nat.cast_pow, ← pow_add, ← hr_eq]
          rw [hq_eq]
          have hp2_ge : (p : ℝ) ^ (3 / 2 : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          exact mul_le_mul hp2_ge (pow_le_pow_left₀ (by norm_num) hp2 (r - 2)) (by positivity) (by positivity)
        have hfac_ge : (Nat.factorial (r - 2) : ℝ) ≤ (Nat.factorial r : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega : r - 2 ≤ r)
        have hkr : k ^ r = k ^ 2 * k ^ (r - 2) := by rw [← pow_add, show 2 + (r - 2) = r by omega]
        have hfrac_le : (k ^ r / (Nat.factorial r : ℝ)) / (q : ℝ) ≤
            k ^ 2 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) * ((k / 2) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ)) := by
          rw [hkr, div_pow]
          have h1 : k ^ 2 * k ^ (r - 2) / (Nat.factorial r : ℝ) ≤
              k ^ 2 * k ^ (r - 2) / (Nat.factorial (r - 2) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
          have h2 : (k ^ 2 * k ^ (r - 2) / (Nat.factorial (r - 2) : ℝ)) / (q : ℝ) ≤
              (k ^ 2 * k ^ (r - 2) / (Nat.factorial (r - 2) : ℝ)) / ((p : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (r - 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpr_ge
          have h3 := (div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (q : ℝ))).trans h2
          convert h3 using 1; field_simp
        simp only [φ, hmf, hfac]
        rw [abs_div, abs_mul, abs_of_nonneg (a := Λ q) ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_nonneg (a := ((q * n : ℕ) : ℝ)) (Nat.cast_nonneg _), Nat.cast_mul, hΛeq]
        have hΛp : 0 ≤ Λ p := ArithmeticFunction.vonMangoldt_nonneg
        calc |(a (q * n) * starRingEnd ℂ (a n)).re| * Λ p / ((q : ℝ) * (n : ℝ))
            ≤ (k ^ r / (Nat.factorial r : ℝ) * ‖a n‖ ^ 2) * Λ p / ((q : ℝ) * (n : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hre hΛp) (by positivity)
          _ = (k ^ r / (Nat.factorial r : ℝ) / (q : ℝ)) * (‖a n‖ ^ 2 / (n : ℝ)) * Λ p := by ring
          _ ≤ (k ^ 2 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) * ((k / 2) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ))) *
                (‖a n‖ ^ 2 / (n : ℝ)) * Λ p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac_le (div_nonneg (sq_nonneg _) hn_pos.le)) hΛp
          _ = k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) * (Λ p / (p : ℝ) ^ (3 / 2 : ℝ) * ((k / 2) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ))) := by ring
      -- Sum over box = (∑_{p ∈ Icc 2 (X+2)} Λ p / p^(3/2)) * (∑_{j < X+2} (k/2)^j / j!) ≤ 100 * exp(k/2)
      have hsum_p : ∑ p ∈ Finset.Icc 2 (X + 2), Λ p / (p : ℝ) ^ (3 / 2 : ℝ) ≤ 100 := by
        have hle := (summable_vonMangoldt_div_rpow (by norm_num : (1 : ℝ) < 3 / 2)).sum_le_tsum
          (Finset.Icc 2 (X + 2)) fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have hts := sum_vonMangoldt_rpow_le (c := 3 / 2) (by norm_num) le_rfl
        linarith
      have hsum_j : ∑ j ∈ Finset.range (X + 2), (k / 2) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp (k / 2) :=
        Real.sum_le_exp_of_nonneg (by positivity) (X + 2)
      calc ∑ q ∈ P2, |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)|
          ≤ ∑ q ∈ P2, k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) *
              ((Λ (φ q).1 / ((φ q).1 : ℝ) ^ (3 / 2 : ℝ)) * ((k / 2) ^ (φ q).2 / (Nat.factorial (φ q).2 : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) * ∑ t ∈ P2.image φ,
              (Λ t.1 / (t.1 : ℝ) ^ (3 / 2 : ℝ)) * ((k / 2) ^ t.2 / (Nat.factorial t.2 : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_image hinj]
        _ ≤ k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) * ∑ t ∈ box,
              (Λ t.1 / (t.1 : ℝ) ^ (3 / 2 : ℝ)) * ((k / 2) ^ t.2 / (Nat.factorial t.2 : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ =>
              mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity)
        _ = k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) *
              ((∑ p ∈ Finset.Icc 2 (X + 2), Λ p / (p : ℝ) ^ (3 / 2 : ℝ)) *
                (∑ j ∈ Finset.range (X + 2), (k / 2) ^ j / (Nat.factorial j : ℝ))) := by
            congr 1; rw [Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
        _ ≤ k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) * (100 * Real.exp (k / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hsum_p hsum_j (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
        _ = 100 * k ^ 2 * Real.exp (k / 2) * (‖a n‖ ^ 2 / (n : ℝ)) := by ring
    linarith
  calc |dirichletPolyShift X a|
      ≤ ∑ n ∈ Finset.Icc 1 X, |∑ q ∈ Finset.Icc 2 (X / n),
          (a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 X,
          (k * (Real.log B + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2)) * (‖a n‖ ^ 2 / (n : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = (k * (Real.log B + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2)) * dirichletPolyDiag X a :=
        (Finset.mul_sum _ _ _).symm

/-- **Track 3B Corollary 2 (Homogeneous Degree-`m` Dirichlet Polynomials)**:
If `a` is supported strictly on integers with exact total prime-factor multiplicity `Ω(n) = m`
(such as `(F_{j+1,ℓ})^{m_{j+1}}`), then the Landau–Gonek prime-power shift vanishes identically! -/
theorem bfm_homogeneous_shift_eq_zero {X m : ℕ} (a : ℕ → ℂ)
    (hhom : ∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) :
    dirichletPolyShift X a = 0 := by
  unfold dirichletPolyShift
  refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun k hk => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  by_cases hlen : n.primeFactorsList.length = m
  · have hkn_ne : (k * n).primeFactorsList.length ≠ m := by
      have hperm := Nat.perm_primeFactorsList_mul (by omega : k ≠ 0) (by omega : n ≠ 0)
      have hlen_mul : (k * n).primeFactorsList.length = k.primeFactorsList.length + n.primeFactorsList.length := by
        simpa [List.length_append] using hperm.length_eq
      have hk_pos : 1 ≤ k.primeFactorsList.length := by
        have hmem : k.minFac ∈ k.primeFactorsList :=
          Nat.mem_primeFactorsList (by omega) |>.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k⟩
        exact List.length_pos_of_mem hmem
      omega
    rw [hhom (k * n) hkn_ne]; simp
  · rw [hhom n hlen]; simp

/-- Homogeneous-degree discrete moment under `RiemannHypothesis`: zero prime shift! -/
theorem bfm_homogeneous_moment :
    ∃ C : ℝ, 0 < C ∧ (RiemannHypothesis → ∀ (X m : ℕ) (T₀ : ℝ) (a : ℕ → ℂ),
      2 ≤ X → 10 ≤ T₀ →
      (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2) -
        (Zeta23.Ncount T₀ (2 * T₀) : ℝ) * dirichletPolyDiag X a| ≤
        C * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * dirichletPolyDiag X a) := by
  obtain ⟨C, hC, hBFM⟩ := bfm_shifted_moment_Ncount
  refine ⟨C, hC, fun hRH X m T₀ a hX hT₀ hhom => ?_⟩
  have h := hBFM hRH X T₀ a hX hT₀
  rw [bfm_homogeneous_shift_eq_zero a hhom, mul_zero, sub_zero] at h
  exact h

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfm_homogeneous_shift_eq_zero` on `m = 1` (prime-supported polynomial). -/
example (X : ℕ) :
    dirichletPolyShift X (fun n => if n.primeFactorsList.length = 1 then (1 : ℂ) else 0) = 0 :=
  bfm_homogeneous_shift_eq_zero _ fun _ hn => ite_eq_right_iff.mpr fun h => absurd h hn

end HardGapBarrier1.LandauGonek
