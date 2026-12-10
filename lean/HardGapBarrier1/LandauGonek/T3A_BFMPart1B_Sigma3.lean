/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_BFMPart1A_Aux

/-!
# Track 3A — BFM `2310.03949v1` Thm. 3.1 `Σ₃` Nearest-Prime-Power Error Bound

Proves `bfm_sigma3_bound` (`BFM` eq. 3.2 via Euclidean decomposition `m = q n + r`,
`|r| ≤ n / 2`, and AM–GM parameter `Δ = log X`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Real Finset

namespace HardGapBarrier1.LandauGonek

noncomputable section

lemma natAbs_cast_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem bfm_sigma3_bound {X : ℕ} (hX : 2 ≤ X) (a : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        ‖a m‖ * ‖a n‖ * Real.log ((m : ℝ) / (n : ℝ)) /
          ((n : ℝ) * distNearestPrimePow ((m : ℝ) / (n : ℝ))) ≤
      600 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
        ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 / (n : ℝ) := by
  set S : ℝ := ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 / (n : ℝ)
  set Δ : ℝ := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : 0 < Δ := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  set w : ℕ → ℕ → ℝ := fun n m =>
    Real.log ((m : ℝ) / (n : ℝ)) / ((n : ℝ) * distNearestPrimePow ((m : ℝ) / (n : ℝ)))
  have hw_nn : ∀ n m : ℕ, 1 ≤ n → n < m → 0 ≤ w n m := fun n m hn hnm => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact div_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr (by exact_mod_cast hnm.le)))
      (mul_nonneg hn_pos.le (distNearestPrimePow_pos _).le)
  -- AM-GM split: Σ₃ ≤ (Δ / 2) * Σ₃₁ + (1 / (2 * Δ)) * Σ₃₂
  set S31 : ℝ := ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 * ∑ m ∈ Finset.Icc (n + 1) X, w n m
  set S32 : ℝ := ∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2 * ∑ n ∈ Finset.Icc 1 (m - 1), w n m
  have hsplit : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ * ‖a n‖ * w n m ≤
      (Δ / 2) * S31 + (1 / (2 * Δ)) * S32 := by
    have hpt : ∀ n ∈ Finset.Icc 1 X, ∀ m ∈ Finset.Icc (n + 1) X,
        ‖a m‖ * ‖a n‖ * w n m ≤
          (Δ / 2) * (‖a n‖ ^ 2 * w n m) + (1 / (2 * Δ)) * (‖a m‖ ^ 2 * w n m) := fun n hn m hm => by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnm : n < m := (Finset.mem_Icc.mp hm).1
      have hamgm : ‖a m‖ * ‖a n‖ ≤ (Δ / 2) * ‖a n‖ ^ 2 + (1 / (2 * Δ)) * ‖a m‖ ^ 2 := by
        have hsq : 0 ≤ (Δ * ‖a n‖ - ‖a m‖) ^ 2 := sq_nonneg _
        have h1 : 2 * Δ * (‖a m‖ * ‖a n‖) ≤ Δ ^ 2 * ‖a n‖ ^ 2 + ‖a m‖ ^ 2 := by nlinarith
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Δ)
        calc ‖a m‖ * ‖a n‖ = (2 * Δ * (‖a m‖ * ‖a n‖)) / (2 * Δ) := by field_simp
          _ ≤ (Δ ^ 2 * ‖a n‖ ^ 2 + ‖a m‖ ^ 2) / (2 * Δ) := h2
          _ = (Δ / 2) * ‖a n‖ ^ 2 + (1 / (2 * Δ)) * ‖a m‖ ^ 2 := by field_simp
      have := mul_le_mul_of_nonneg_right hamgm (hw_nn n m hn1 hnm)
      linarith
    have hA : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a n‖ ^ 2 * w n m = S31 :=
      Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
    have hB : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ ^ 2 * w n m = S32 := by
      have hswap : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ ^ 2 * w n m =
          ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 (m - 1), ‖a m‖ ^ 2 * w n m := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨n, m⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
        · intro ⟨n₁, m₁⟩ _ ⟨n₂, m₂⟩ _ h; simp only [Sigma.mk.injEq] at h
          exact Sigma.ext (eq_of_heq h.2) (heq_of_eq h.1)
        · intro ⟨m, n⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
          exact ⟨⟨n, m⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩
        · intro ⟨n, m⟩ _; rfl
      rw [hswap]
      exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    calc ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ * ‖a n‖ * w n m
        ≤ ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
            ((Δ / 2) * (‖a n‖ ^ 2 * w n m) + (1 / (2 * Δ)) * (‖a m‖ ^ 2 * w n m)) :=
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => hpt n hn m hm
      _ = (Δ / 2) * (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a n‖ ^ 2 * w n m) +
          (1 / (2 * Δ)) * (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ ^ 2 * w n m) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (Δ / 2) * S31 + (1 / (2 * Δ)) * S32 := by rw [hA, hB]
  -- Bound inner sum of Σ₃₁: for fixed n ∈ [1, X], ∑_{m=n+1}^X w n m ≤ 1000 * X * Δ / n
  have hinner31 : ∀ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, w n m ≤ 1000 * (X : ℝ) * Δ / (n : ℝ) := by
    intro n hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set qOf : ℕ → ℕ := fun m => (m + n / 2) / n
    set rOf : ℕ → ℤ := fun m => (m : ℤ) - (qOf m : ℤ) * (n : ℤ)
    set M := Finset.Icc (n + 1) X
    rw [← Finset.sum_filter_add_sum_filter_not M (fun m => IsPrimePow (qOf m) ∧ rOf m ≠ 0)]
    -- Case B (¬(IsPrimePow q ∧ r ≠ 0)): dist ≥ 1/2, so w n m ≤ 2 * Δ / n, at most X terms
    have hB : ∑ m ∈ M.filter (fun m => ¬(IsPrimePow (qOf m) ∧ rOf m ≠ 0)), w n m ≤
        2 * (X : ℝ) * Δ / (n : ℝ) := by
      have hterm : ∀ m ∈ M.filter (fun m => ¬(IsPrimePow (qOf m) ∧ rOf m ≠ 0)),
          w n m ≤ 2 * Δ / (n : ℝ) := fun m hm => by
        obtain ⟨hmM, hnot⟩ := Finset.mem_filter.mp hm
        have hnm : n < m := (Finset.mem_Icc.mp hmM).1
        have hmX : m ≤ X := (Finset.mem_Icc.mp hmM).2
        have hcases := distNearestPrimePow_rat_cases hn1 hnm
        have h12 : (1 / 2 : ℝ) ≤ distNearestPrimePow ((m : ℝ) / (n : ℝ)) := by
          rcases hcases.2.2 with ⟨hpp, hr0, _⟩ | h12
          · exact absurd ⟨hpp, hr0⟩ hnot
          · exact h12
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hlog : Real.log ((m : ℝ) / (n : ℝ)) ≤ Δ :=
          Real.log_le_log (div_pos hm_pos hn_pos) ((div_le_iff₀ hn_pos).mpr
            (by nlinarith [show (m : ℝ) ≤ (X : ℝ) by exact_mod_cast hmX, show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]))
        calc w n m ≤ Δ / ((n : ℝ) * (1 / 2 : ℝ)) :=
              div_le_div₀ hlogX_pos.le hlog (by positivity) (mul_le_mul_of_nonneg_left h12 hn_pos.le)
          _ = 2 * Δ / (n : ℝ) := by ring
      have hcard : (M.filter (fun m => ¬(IsPrimePow (qOf m) ∧ rOf m ≠ 0))).card ≤ X :=
        (Finset.card_filter_le _ _).trans (by simp only [M, Nat.card_Icc]; omega)
      calc _ ≤ ∑ _m ∈ M.filter (fun m => ¬(IsPrimePow (qOf m) ∧ rOf m ≠ 0)), 2 * Δ / (n : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((M.filter (fun m => ¬(IsPrimePow (qOf m) ∧ rOf m ≠ 0))).card : ℝ) * (2 * Δ / (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X : ℝ) * (2 * Δ / (n : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 2 * (X : ℝ) * Δ / (n : ℝ) := by ring
    -- Case A (IsPrimePow q ∧ r ≠ 0): inject m ↦ (q, (r > 0), |r|) into Q × Bool × Icc 1 X
    set MA := M.filter (fun m => IsPrimePow (qOf m) ∧ rOf m ≠ 0)
    set Q := (Finset.Icc 2 (X / n + 1)).filter IsPrimePow
    have hA : ∑ m ∈ MA, w n m ≤ 960 * (X : ℝ) * Δ / (n : ℝ) := by
      set box : Finset (ℕ × Bool × ℕ) := Q ×ˢ (Finset.univ ×ˢ Finset.Icc 1 X)
      set φ : ℕ → ℕ × Bool × ℕ := fun m => (qOf m, decide (0 < rOf m), (rOf m).natAbs)
      have hmaps : ∀ m ∈ MA, φ m ∈ box := fun m hm => by
        obtain ⟨hmM, hpp, hr0⟩ := Finset.mem_filter.mp hm
        have hnm : n < m := (Finset.mem_Icc.mp hmM).1
        have hmX : m ≤ X := (Finset.mem_Icc.mp hmM).2
        have hcases := distNearestPrimePow_rat_cases hn1 hnm
        have hq2 : 2 ≤ qOf m := hpp.two_le
        have hq_hi : qOf m ≤ X / n + 1 := by
          have : m + n / 2 ≤ X + n := by omega
          calc qOf m = (m + n / 2) / n := rfl
            _ ≤ (X + n) / n := Nat.div_le_div_right this
            _ = X / n + 1 := Nat.add_div_right X (by omega)
        have hd_pos : 1 ≤ (rOf m).natAbs := Int.natAbs_pos.mpr hr0
        have hd_le : (rOf m).natAbs ≤ X := by
          have h1 : ((rOf m).natAbs : ℝ) ≤ (n : ℝ) / 2 := by
            rw [natAbs_cast_real]; exact hcases.2.1
          have h2 : ((rOf m).natAbs : ℝ) ≤ (X : ℝ) := by linarith [show (n : ℝ) ≤ (X : ℝ) by exact_mod_cast hnX]
          exact_mod_cast h2
        simp only [box, φ, Q, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and]
        exact ⟨⟨⟨hq2, hq_hi⟩, hpp⟩, hd_pos, hd_le⟩
      have hinj : Set.InjOn φ (MA : Set ℕ) := fun m₁ _ m₂ _ heq => by
        simp only [φ, Prod.mk.injEq, decide_eq_decide] at heq
        obtain ⟨hq_eq, hsign, habs⟩ := heq
        have hr_eq : rOf m₁ = rOf m₂ := by
          rcases lt_or_ge 0 (rOf m₁) with h1 | h1
          · have h2 : 0 < rOf m₂ := hsign.mp h1
            have : ((rOf m₁).natAbs : ℤ) = ((rOf m₂).natAbs : ℤ) := by exact_mod_cast habs
            rw [Int.natAbs_of_nonneg h1.le, Int.natAbs_of_nonneg h2.le] at this; exact this
          · have h2 : rOf m₂ ≤ 0 := not_lt.mp (fun h => not_lt.mpr h1 (hsign.mpr h))
            have : ((rOf m₁).natAbs : ℤ) = ((rOf m₂).natAbs : ℤ) := by exact_mod_cast habs
            rw [Int.ofNat_natAbs_of_nonpos h1, Int.ofNat_natAbs_of_nonpos h2] at this; linarith
        have : (m₁ : ℤ) = (m₂ : ℤ) := by simp only [rOf] at hr_eq; rw [hq_eq] at hr_eq; linarith
        exact_mod_cast this
      have htermA : ∀ m ∈ MA, w n m ≤ 2 * Real.log (qOf m : ℝ) / ((rOf m).natAbs : ℝ) := fun m hm => by
        obtain ⟨hmM, hpp, hr0⟩ := Finset.mem_filter.mp hm
        have hnm : n < m := (Finset.mem_Icc.mp hmM).1
        have hcases := distNearestPrimePow_rat_cases hn1 hnm
        have hd_pos : (0 : ℝ) < ((rOf m).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hr0
        have hdist : |(rOf m : ℝ)| / (n : ℝ) ≤ distNearestPrimePow ((m : ℝ) / (n : ℝ)) := by
          rcases hcases.2.2 with ⟨_, _, hd⟩ | h12
          · exact hd
          · exact ((div_le_iff₀ hn_pos).mpr (by linarith [hcases.2.1])).trans h12
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hlog_q : Real.log ((m : ℝ) / (n : ℝ)) ≤ 2 * Real.log (qOf m : ℝ) := by
          have hq2 : (2 : ℝ) ≤ (qOf m : ℝ) := by exact_mod_cast hpp.two_le
          have hmn_le : (m : ℝ) / (n : ℝ) ≤ (qOf m : ℝ) ^ (2 : ℕ) := by
            have hr_r : (rOf m : ℝ) = (m : ℝ) - (qOf m : ℝ) * (n : ℝ) := by simp [rOf]
            have hr_le : (rOf m : ℝ) ≤ (n : ℝ) / 2 := (abs_le.mp hcases.2.1).2
            rw [div_le_iff₀ hn_pos]; nlinarith
          calc Real.log ((m : ℝ) / (n : ℝ)) ≤ Real.log ((qOf m : ℝ) ^ (2 : ℕ)) :=
                Real.log_le_log (div_pos hm_pos hn_pos) hmn_le
            _ = 2 * Real.log (qOf m : ℝ) := by rw [Real.log_pow]; push_cast; ring
        have hden : ((rOf m).natAbs : ℝ) ≤ (n : ℝ) * distNearestPrimePow ((m : ℝ) / (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hdist hn_pos.le
          rw [mul_div_cancel₀ _ hn_pos.ne', ← natAbs_cast_real] at h1
          exact h1
        exact div_le_div₀ (by positivity) hlog_q hd_pos hden
      have hbox_sum : ∑ t ∈ box, (2 * Real.log (t.1 : ℝ) / (t.2.2 : ℝ)) ≤ 960 * (X : ℝ) * Δ / (n : ℝ) := by
        simp only [box, Finset.sum_product]
        have hfactor : (∑ q ∈ Q, ∑ _b : Bool, ∑ d ∈ Finset.Icc 1 X, 2 * Real.log (q : ℝ) / (d : ℝ)) =
            4 * (∑ q ∈ Q, Real.log (q : ℝ)) * (∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ)) := by
          rw [Finset.mul_sum (a := 4), Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
            Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by push_cast; ring
        rw [hfactor]
        have hQ_le : ∑ q ∈ Q, Real.log (q : ℝ) ≤ 80 * ((X : ℝ) / (n : ℝ)) := by
          have h1 := sum_primePow_log_le (Y := X / n + 1) (Nat.le_add_left 1 (X / n))
          have hYn : ((X / n + 1 : ℕ) : ℝ) ≤ 2 * ((X : ℝ) / (n : ℝ)) := by
            have hdiv : ((X / n : ℕ) : ℝ) ≤ (X : ℝ) / (n : ℝ) := by
              rw [le_div_iff₀ hn_pos]; exact_mod_cast Nat.div_mul_le_self X n
            have h1le : (1 : ℝ) ≤ (X : ℝ) / (n : ℝ) := (one_le_div hn_pos).mpr (by exact_mod_cast hnX)
            push_cast; linarith
          linarith
        have hD_le := sum_inv_Icc_le_three_log hX
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hQ_le (by norm_num : (0 : ℝ) ≤ 4)) hD_le
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        have heq960 : 4 * (80 * ((X : ℝ) / (n : ℝ))) * (3 * Δ) = 960 * (X : ℝ) * Δ / (n : ℝ) := by ring
        linarith
      calc ∑ m ∈ MA, w n m
          ≤ ∑ m ∈ MA, 2 * Real.log ((φ m).1 : ℝ) / ((φ m).2.2 : ℝ) := Finset.sum_le_sum htermA
        _ = ∑ t ∈ MA.image φ, 2 * Real.log (t.1 : ℝ) / (t.2.2 : ℝ) :=
            (Finset.sum_image (f := fun t : ℕ × Bool × ℕ => 2 * Real.log (t.1 : ℝ) / (t.2.2 : ℝ)) hinj).symm
        _ ≤ ∑ t ∈ box, 2 * Real.log (t.1 : ℝ) / (t.2.2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun t ht _ => by
              have hq2 : 2 ≤ t.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp ht).1).1).1
              exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t.1))))
                (Nat.cast_nonneg _)
        _ ≤ 960 * (X : ℝ) * Δ / (n : ℝ) := hbox_sum
    have hcomb31 : 960 * (X : ℝ) * Δ / (n : ℝ) + 2 * (X : ℝ) * Δ / (n : ℝ) ≤ 1000 * (X : ℝ) * Δ / (n : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
    linarith
  -- Bound inner sum of Σ₃₂: for fixed m ∈ [1, X], ∑_{n=1}^{m-1} w n m ≤ 40 * Δ^3
  have hinner32 : ∀ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 (m - 1), w n m ≤ 40 * Δ ^ 3 := by
    intro m hm
    obtain ⟨hm1, hmX⟩ := Finset.mem_Icc.mp hm
    set qOf : ℕ → ℕ := fun n => (m + n / 2) / n
    set rOf : ℕ → ℤ := fun n => (m : ℤ) - (qOf n : ℤ) * (n : ℤ)
    set N := Finset.Icc 1 (m - 1)
    rw [← Finset.sum_filter_add_sum_filter_not N (fun n => IsPrimePow (qOf n) ∧ rOf n ≠ 0)]
    have hlog2 : (1 / 2 : ℝ) ≤ Δ :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
    -- Case B: dist ≥ 1/2, so w n m ≤ 2 * Δ / n, sum ≤ 6 * Δ^2 ≤ 12 * Δ^3
    have hB : ∑ n ∈ N.filter (fun n => ¬(IsPrimePow (qOf n) ∧ rOf n ≠ 0)), w n m ≤ 12 * Δ ^ 3 := by
      have h1 : ∑ n ∈ N.filter (fun n => ¬(IsPrimePow (qOf n) ∧ rOf n ≠ 0)), w n m ≤
          2 * Δ * ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun n hn => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc le_rfl (by omega)))
            fun _ _ _ => by positivity)
        obtain ⟨hnN, hnot⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnm1⟩ := Finset.mem_Icc.mp hnN
        have hnm : n < m := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hcases := distNearestPrimePow_rat_cases hn1 hnm
        have h12 : (1 / 2 : ℝ) ≤ distNearestPrimePow ((m : ℝ) / (n : ℝ)) := by
          rcases hcases.2.2 with ⟨hpp, hr0, _⟩ | h12
          · exact absurd ⟨hpp, hr0⟩ hnot
          · exact h12
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hlog : Real.log ((m : ℝ) / (n : ℝ)) ≤ Δ :=
          Real.log_le_log (div_pos hm_pos hn_pos) ((div_le_iff₀ hn_pos).mpr
            (by nlinarith [show (m : ℝ) ≤ (X : ℝ) by exact_mod_cast hmX, show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]))
        calc w n m ≤ Δ / ((n : ℝ) * (1 / 2 : ℝ)) :=
              div_le_div₀ hlogX_pos.le hlog (by positivity) (mul_le_mul_of_nonneg_left h12 hn_pos.le)
          _ = 2 * Δ * (1 / (n : ℝ)) := by ring
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (sum_inv_Icc_le_three_log hX) (by positivity))
      nlinarith [sq_nonneg Δ]
    -- Case A: group by (sign, d = |r|) ∈ Bool × Icc 1 X; each fiber has at most #{q ∣ (m - r) | IsPrimePow q} ≤ 4 * Δ elements!
    set NA := N.filter (fun n => IsPrimePow (qOf n) ∧ rOf n ≠ 0)
    have hA : ∑ n ∈ NA, w n m ≤ 24 * Δ ^ 3 := by
      set pairs : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.Icc 1 X
      set ψ : ℕ → Bool × ℕ := fun n => (decide (0 < rOf n), (rOf n).natAbs)
      have hmaps : ∀ n ∈ NA, ψ n ∈ pairs := fun n hn => by
        obtain ⟨hnN, _, hr0⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnm1⟩ := Finset.mem_Icc.mp hnN
        have hcases := distNearestPrimePow_rat_cases hn1 (by omega : n < m)
        have hd_le : (rOf n).natAbs ≤ X := by
          have h1 : ((rOf n).natAbs : ℝ) ≤ (n : ℝ) / 2 := by rw [natAbs_cast_real]; exact hcases.2.1
          have h2 : ((rOf n).natAbs : ℝ) ≤ (X : ℝ) := by linarith [show (n : ℝ) ≤ (X : ℝ) by exact_mod_cast (by omega : n ≤ X)]
          exact_mod_cast h2
        simp only [pairs, ψ, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
        exact ⟨Int.natAbs_pos.mpr hr0, hd_le⟩
      have hfiber_card : ∀ p ∈ pairs, ((NA.filter fun n => ψ n = p).card : ℝ) ≤ 4 * Δ := fun ⟨b, d⟩ hp => by
        set F := NA.filter fun n => ψ n = (b, d)
        by_cases hFne : F.Nonempty
        · obtain ⟨n₀, hn₀⟩ := hFne
          set r₀ : ℤ := rOf n₀
          set K : ℕ := ((m : ℤ) - r₀).toNat
          have hK_eq : ∀ n ∈ F, qOf n * n = K ∧ 1 ≤ K ∧ K ≤ 2 * X := fun n hn => by
            obtain ⟨hnNA, hψ⟩ := Finset.mem_filter.mp hn
            obtain ⟨hn₀NA, hψ₀⟩ := Finset.mem_filter.mp hn₀
            have hψ_eq : ψ n = ψ n₀ := hψ.trans hψ₀.symm
            simp only [ψ, Prod.mk.injEq, decide_eq_decide] at hψ_eq
            have hr_eq : rOf n = r₀ := by
              rcases lt_or_ge 0 (rOf n) with h1 | h1
              · have h2 : 0 < r₀ := hψ_eq.1.mp h1
                have : ((rOf n).natAbs : ℤ) = (r₀.natAbs : ℤ) := by exact_mod_cast hψ_eq.2
                rw [Int.natAbs_of_nonneg h1.le, Int.natAbs_of_nonneg h2.le] at this; exact this
              · have h2 : r₀ ≤ 0 := not_lt.mp (fun h => not_lt.mpr h1 (hψ_eq.1.mpr h))
                have : ((rOf n).natAbs : ℤ) = (r₀.natAbs : ℤ) := by exact_mod_cast hψ_eq.2
                rw [Int.ofNat_natAbs_of_nonpos h1, Int.ofNat_natAbs_of_nonpos h2] at this; linarith
            obtain ⟨hnN, _, _⟩ := Finset.mem_filter.mp hnNA
            obtain ⟨hn1, hnm1⟩ := Finset.mem_Icc.mp hnN
            have hcases := distNearestPrimePow_rat_cases hn1 (by omega : n < m)
            have hmr : (m : ℤ) - r₀ = (qOf n : ℤ) * (n : ℤ) := by simp only [← hr_eq, rOf]; ring
            have hK1 : 1 ≤ K := by
              have hqn : 1 ≤ qOf n * n := Nat.mul_pos hcases.1 (by omega)
              have : ((qOf n * n : ℕ) : ℤ) = (m : ℤ) - r₀ := by push_cast; linarith
              simp only [K, ← this, Int.toNat_natCast]; exact hqn
            have hqn_K : qOf n * n = K := by
              have : ((qOf n * n : ℕ) : ℤ) = (m : ℤ) - r₀ := by push_cast; linarith
              simp only [K, ← this, Int.toNat_natCast]
            have hK_hi : K ≤ 2 * X := by
              have hr_lo : -((m : ℝ) / 2) ≤ (rOf n : ℝ) := by
                have h1 := (abs_le.mp hcases.2.1).1
                have h2 : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : n ≤ m)
                linarith
              have hK_r : (K : ℝ) = (m : ℝ) - (rOf n : ℝ) := by
                have hcast : ((K : ℕ) : ℤ) = (m : ℤ) - rOf n := by rw [← hqn_K]; push_cast; linarith
                exact_mod_cast hcast
              have hle : (K : ℝ) ≤ 2 * (X : ℝ) := by linarith [show (m : ℝ) ≤ (X : ℝ) by exact_mod_cast hmX]
              exact_mod_cast hle
            exact ⟨hqn_K, hK1, hK_hi⟩
          have hK_pos : 1 ≤ K := (hK_eq n₀ hn₀).2.1
          have hK_hi : K ≤ 2 * X := (hK_eq n₀ hn₀).2.2
          have hcard : F.card ≤ (K.divisors.filter IsPrimePow).card := by
            refine Finset.card_le_card_of_injOn qOf ?_ ?_
            · intro n hn
              have hpp := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.1
              have hqn := (hK_eq n hn).1
              simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
              exact ⟨⟨⟨n, hqn.symm⟩, by omega⟩, hpp⟩
            · intro n₁ hn₁ n₂ hn₂ heq
              have h1 := (hK_eq n₁ hn₁).1
              have h2 := (hK_eq n₂ hn₂).1
              have hq1 : 1 ≤ qOf n₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1).2.1.one_lt.le
              rw [heq] at h1
              exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < qOf n₂) (h1.trans h2.symm)
          have hlog2X : Real.log (K : ℝ) ≤ 2 * Δ := by
            calc Real.log (K : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (by positivity) (by exact_mod_cast hK_hi)
              _ = Real.log 2 + Δ := Real.log_mul two_ne_zero hXpos.ne'
              _ ≤ 2 * Δ := by linarith [Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX)]
          have hdiv := card_primePow_divisors_le hK_pos
          calc (F.card : ℝ) ≤ ((K.divisors.filter IsPrimePow).card : ℝ) := by exact_mod_cast hcard
            _ ≤ 2 * Real.log (K : ℝ) := hdiv
            _ ≤ 4 * Δ := by linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]; simp; positivity
      have htermA : ∀ n ∈ NA, w n m ≤ Δ / ((ψ n).2 : ℝ) := fun n hn => by
        obtain ⟨hnN, _, hr0⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnm1⟩ := Finset.mem_Icc.mp hnN
        have hnm : n < m := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hcases := distNearestPrimePow_rat_cases hn1 hnm
        have hd_pos : (0 : ℝ) < ((rOf n).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hr0
        have hdist : |(rOf n : ℝ)| / (n : ℝ) ≤ distNearestPrimePow ((m : ℝ) / (n : ℝ)) := by
          rcases hcases.2.2 with ⟨_, _, hd⟩ | h12
          · exact hd
          · exact ((div_le_iff₀ hn_pos).mpr (by linarith [hcases.2.1])).trans h12
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hlog : Real.log ((m : ℝ) / (n : ℝ)) ≤ Δ :=
          Real.log_le_log (div_pos hm_pos hn_pos) ((div_le_iff₀ hn_pos).mpr
            (by nlinarith [show (m : ℝ) ≤ (X : ℝ) by exact_mod_cast hmX, show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]))
        have hden : ((rOf n).natAbs : ℝ) ≤ (n : ℝ) * distNearestPrimePow ((m : ℝ) / (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hdist hn_pos.le
          rw [mul_div_cancel₀ _ hn_pos.ne', ← natAbs_cast_real] at h1
          exact h1
        exact div_le_div₀ hlogX_pos.le hlog hd_pos hden
      calc ∑ n ∈ NA, w n m
          ≤ ∑ n ∈ NA, Δ / ((ψ n).2 : ℝ) := Finset.sum_le_sum htermA
        _ = ∑ p ∈ pairs, ∑ n ∈ NA.filter (fun n => ψ n = p), Δ / ((ψ n).2 : ℝ) :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ ≤ ∑ p ∈ pairs, (4 * Δ) * (Δ / (p.2 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hcongr : ∑ n ∈ NA.filter (fun n => ψ n = p), Δ / ((ψ n).2 : ℝ) =
                ((NA.filter (fun n => ψ n = p)).card : ℝ) * (Δ / (p.2 : ℝ)) := by
              rw [Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2],
                Finset.sum_const, nsmul_eq_mul]
            rw [hcongr]
            exact mul_le_mul_of_nonneg_right (hfiber_card p hp) (by positivity)
        _ = 8 * Δ ^ 2 * ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ) := by
            simp only [pairs, Finset.sum_product, Finset.sum_const, Finset.card_univ,
              Fintype.card_bool, nsmul_eq_mul, Finset.mul_sum]
            push_cast
            refine Finset.sum_congr rfl fun d _ => by ring
        _ ≤ 8 * Δ ^ 2 * (3 * Δ) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le_three_log hX) (by positivity)
        _ = 24 * Δ ^ 3 := by ring
    have hΔ3 : 0 ≤ Δ ^ 3 := by positivity
    linarith
  -- Assemble Σ₃₁ and Σ₃₂ with Δ = log X
  have hS31_le : S31 ≤ 1000 * (X : ℝ) * Δ * S := by
    calc S31 ≤ ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 * (1000 * (X : ℝ) * Δ / (n : ℝ)) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hinner31 n hn) (sq_nonneg _)
      _ = 1000 * (X : ℝ) * Δ * S := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
  have hS32_le : S32 ≤ 40 * (X : ℝ) * Δ ^ 3 * S := by
    calc S32 ≤ ∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2 * (40 * Δ ^ 3) :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hinner32 m hm) (sq_nonneg _)
      _ = (∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2) * (40 * Δ ^ 3) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((X : ℝ) * S) * (40 * Δ ^ 3) := mul_le_mul_of_nonneg_right (sum_norm_sq_le_X_mul_diag a) (by positivity)
      _ = 40 * (X : ℝ) * Δ ^ 3 * S := by ring
  have h1 : (Δ / 2) * S31 ≤ 500 * (X : ℝ) * Δ ^ 2 * S := by
    have := mul_le_mul_of_nonneg_left hS31_le (by positivity : (0 : ℝ) ≤ Δ / 2)
    linarith
  have h2 : (1 / (2 * Δ)) * S32 ≤ 20 * (X : ℝ) * Δ ^ 2 * S := by
    have hmul := mul_le_mul_of_nonneg_left hS32_le (by positivity : (0 : ℝ) ≤ 1 / (2 * Δ))
    have heq : (1 / (2 * Δ)) * (40 * (X : ℝ) * Δ ^ 3 * S) = 20 * (X : ℝ) * Δ ^ 2 * S := by
      field_simp; ring
    linarith
  have heq_goal : (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        ‖a m‖ * ‖a n‖ * Real.log ((m : ℝ) / (n : ℝ)) /
          ((n : ℝ) * distNearestPrimePow ((m : ℝ) / (n : ℝ)))) =
      ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ * ‖a n‖ * w n m :=
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by simp only [w]; ring
  rw [heq_goal]
  have hpos_rhs : 0 ≤ (X : ℝ) * Δ ^ 2 * S := by positivity
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfm_sigma3_bound` instantiated at `X = 2` and constant `a = 1`. -/
example :
    ∑ n ∈ Finset.Icc (1 : ℕ) 2, ∑ m ∈ Finset.Icc (n + 1) 2,
        ‖(1 : ℂ)‖ * ‖(1 : ℂ)‖ * Real.log ((m : ℝ) / (n : ℝ)) /
          ((n : ℝ) * distNearestPrimePow ((m : ℝ) / (n : ℝ))) ≤
      600 * (2 : ℝ) * (Real.log (2 : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc (1 : ℕ) 2, ‖(1 : ℂ)‖ ^ 2 / (n : ℝ) :=
  bfm_sigma3_bound (X := 2) (by norm_num) (fun _ => 1)

end HardGapBarrier1.LandauGonek
