/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Track 3C — Elementary Divisor-Square & Weighted Series Helpers (`T3C_RightStripAux`)

100% pure-Mathlib elementary combinatorial and L-series helpers for `T3C_RightStripMoment`:
1. `harmonic_le_one_add_log`: `∑_{k=1}^M 1 / k ≤ 1 + log M`.
2. `sum_divisors_card_sq_le`: `∑_{n=1}^M d(n)² ≤ M (1 + log M)³`.
3. `weighted_finset_sum_norm_sq_le`: `‖∑_{j < K} z_j‖² ≤ 2 ∑_{j < K} (j + 1)² ‖z_j‖²`.
4. `sum_pow_mul_geom_le`: `∑_{j < K} (j + 1)^d r^j ≤ 2^(d(d+1)/2) / (1 - r)^(d+1)` (`0 < r < 1`).
5. `inv_zeta_sq_eq_LSeries_moebius_sq`: `((ζ s)⁻¹)² = L(μ * μ, s)` for `1 < s.re` with
   `‖(μ * μ) n‖ ≤ d(n)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real ArithmeticFunction.Moebius LSeries.notation
open Complex Real Set

namespace HardGapBarrier1.SubharmonicDisk

noncomputable section

/-- Elementary harmonic-sum upper bound `∑_{k=1}^M 1 / k ≤ 1 + log M` for `M ≥ 1`. -/
lemma harmonic_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hstep : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
        have h1 : 1 + (-(1 / ((m : ℝ) + 1))) ≤ Real.exp (-(1 / ((m : ℝ) + 1))) := by
          linarith [Real.add_one_le_exp (-(1 / ((m : ℝ) + 1)))]
        have hrat : (m : ℝ) / ((m : ℝ) + 1) = 1 + (-(1 / ((m : ℝ) + 1))) := by
          field_simp [hm1_pos.ne']; ring
        rw [← hrat] at h1
        have hlog := Real.log_le_log (by positivity) h1
        rw [Real.log_exp, Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
        rw [Real.log_div hm1_pos.ne' hm_pos.ne']
        linarith
      rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hstep
      push_cast
      linarith

/-- Elementary bound on the number of multiples of `m ≥ 1` in `Finset.Icc 1 M`:
`((Finset.Icc 1 M).filter (fun n => m ∣ n)).card ≤ (M : ℝ) / (m : ℝ)`. -/
private lemma card_multiples_Icc_le (M : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (((Finset.Icc 1 M).filter (fun n => m ∣ n)).card : ℝ) ≤ (M : ℝ) / (m : ℝ) := by
  have hsub : (Finset.Icc 1 M).filter (fun n => m ∣ n) ⊆
      (Finset.Icc 1 (M / m)).image (fun q => m * q) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨q, rfl⟩⟩
    rw [Finset.mem_Icc] at hnI
    refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hq; have : q = 0 := by omega
      subst this; simp at hnI
    · exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rw [mul_comm]; exact hnI.2)
  have hcard : ((Finset.Icc 1 M).filter (fun n => m ∣ n)).card ≤ M / m := by
    calc ((Finset.Icc 1 M).filter (fun n => m ∣ n)).card
        ≤ ((Finset.Icc 1 (M / m)).image (fun q => m * q)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (M / m)).card := Finset.card_image_le
      _ = M / m := by simp
  have hreal : (((Finset.Icc 1 M).filter (fun n => m ∣ n)).card : ℝ) ≤ ((M / m : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hdiv : ((M / m : ℕ) : ℝ) ≤ (M : ℝ) / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast Nat.div_mul_le_self M m
  exact hreal.trans hdiv

/-- **Elementary Divisor-Square Sum Bound:**
`∑_{n=1}^M d(n)² ≤ M (1 + log M)³` for all `M ≥ 1`. -/
theorem sum_divisors_card_sq_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, ((Nat.divisors n).card : ℝ) ^ 2 ≤
      (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 3 := by
  set I : Finset ℕ := Finset.Icc 1 M
  set T : Finset (ℕ × ℕ × ℕ) := I ×ˢ (I ×ˢ I)
  have hpt : ∀ n ∈ I, ((Nat.divisors n).card : ℝ) ^ 2 ≤
      ((T.filter (fun t => t.1 * t.2.1 * t.2.2 ∣ n)).card : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    have hsq : ((Nat.divisors n).card : ℝ) ^ 2 = ((Nat.divisors n ×ˢ Nat.divisors n).card : ℝ) := by
      rw [Finset.card_product, Nat.cast_mul, sq]
    rw [hsq]
    norm_cast
    let φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hd1 : p.1 ∣ n := (Nat.mem_divisors.mp hp1).1
      have hd2 : p.2 ∣ n := (Nat.mem_divisors.mp hp2).1
      have hp1_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hd1 (by omega)
      have hp2_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hd2 (by omega)
      have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp1_pos
      have hg_le : Nat.gcd p.1 p.2 ≤ M :=
        le_trans (Nat.gcd_le_left p.2 hp1_pos) (le_trans (Nat.le_of_dvd (by omega) hd1) hnM)
      have ha_pos : 0 < p.1 / Nat.gcd p.1 p.2 := Nat.div_pos (Nat.gcd_le_left p.2 hp1_pos) hg_pos
      have hb_pos : 0 < p.2 / Nat.gcd p.1 p.2 := Nat.div_pos (Nat.gcd_le_right p.1 hp2_pos) hg_pos
      have ha_le : p.1 / Nat.gcd p.1 p.2 ≤ M :=
        le_trans (Nat.div_le_self _ _) (le_trans (Nat.le_of_dvd (by omega) hd1) hnM)
      have hb_le : p.2 / Nat.gcd p.1 p.2 ≤ M :=
        le_trans (Nat.div_le_self _ _) (le_trans (Nat.le_of_dvd (by omega) hd2) hnM)
      have hlcm : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) =
          Nat.lcm p.1 p.2 := by
        have h1 : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) = p.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
        have h2 : p.1 * (p.2 / Nat.gcd p.1 p.2) = (p.1 * p.2) / Nat.gcd p.1 p.2 :=
          (Nat.mul_div_assoc p.1 (Nat.gcd_dvd_right p.1 p.2)).symm
        rw [h1, h2, ← Nat.gcd_mul_lcm p.1 p.2, Nat.mul_div_cancel_left _ hg_pos]
      have hdvd : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) ∣ n := by
        rw [hlcm]; exact Nat.lcm_dvd hd1 hd2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩⟩, hdvd⟩
    · intro p _ q _ hpq
      have h1 : Nat.gcd p.1 p.2 = Nat.gcd q.1 q.2 := congrArg Prod.fst hpq
      have h2 : p.1 / Nat.gcd p.1 p.2 = q.1 / Nat.gcd q.1 q.2 := congrArg (fun x => x.2.1) hpq
      have h3 : p.2 / Nat.gcd p.1 p.2 = q.2 / Nat.gcd q.1 q.2 := congrArg (fun x => x.2.2) hpq
      apply Prod.ext
      · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2),
            ← Nat.mul_div_cancel' (Nat.gcd_dvd_left q.1 q.2), h2, h1]
      · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2),
            ← Nat.mul_div_cancel' (Nat.gcd_dvd_right q.1 q.2), h3, h1]
  have hswap : ∑ n ∈ I, ((T.filter (fun t => t.1 * t.2.1 * t.2.2 ∣ n)).card : ℝ) =
      ∑ t ∈ T, ((I.filter (fun n => t.1 * t.2.1 * t.2.2 ∣ n)).card : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  have hle_sum : ∑ t ∈ T, ((I.filter (fun n => t.1 * t.2.1 * t.2.2 ∣ n)).card : ℝ) ≤
      ∑ t ∈ T, (M : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := by
    refine Finset.sum_le_sum fun t ht => ?_
    rcases Finset.mem_product.mp ht with ⟨ht1, ht23⟩
    rcases Finset.mem_product.mp ht23 with ⟨ht2, ht3⟩
    have hm : 1 ≤ t.1 * t.2.1 * t.2.2 :=
      Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp ht1).1 (Finset.mem_Icc.mp ht2).1)
        (Finset.mem_Icc.mp ht3).1
    simpa [Nat.cast_mul] using card_multiples_Icc_le M hm
  have hfact : ∑ t ∈ T, (M : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) =
      (M : ℝ) * (∑ k ∈ I, (1 : ℝ) / (k : ℝ)) ^ 3 := by
    simp_rw [T, Finset.sum_product]
    have hrew : ∀ g a b : ℕ, (M : ℝ) / ((g : ℝ) * (a : ℝ) * (b : ℝ)) =
        (M : ℝ) * (((1 : ℝ) / g) * (((1 : ℝ) / a) * ((1 : ℝ) / b))) := fun g a b => by ring
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hharm := harmonic_le_one_add_log hM
  have hharm_nn : 0 ≤ ∑ k ∈ I, (1 : ℝ) / (k : ℝ) := Finset.sum_nonneg fun k _ => by positivity
  calc ∑ n ∈ I, ((Nat.divisors n).card : ℝ) ^ 2
      ≤ ∑ n ∈ I, ((T.filter (fun t => t.1 * t.2.1 * t.2.2 ∣ n)).card : ℝ) := Finset.sum_le_sum hpt
    _ = ∑ t ∈ T, ((I.filter (fun n => t.1 * t.2.1 * t.2.2 ∣ n)).card : ℝ) := hswap
    _ ≤ ∑ t ∈ T, (M : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := hle_sum
    _ = (M : ℝ) * (∑ k ∈ I, (1 : ℝ) / (k : ℝ)) ^ 3 := hfact
    _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hharm_nn hharm 3) (Nat.cast_nonneg M)

/-- Elementary telescoping bound `∑_{j=0}^{K-1} 1 / (j + 1)² ≤ 2`. -/
lemma sum_inv_sq_succ_le_two (K : ℕ) :
    ∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have hmain : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp; norm_num
      · have hm1 : 1 ≤ m := by omega
        have hih := ih hm1
        rw [Finset.sum_range_succ]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        have hstep : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne']
          have hnum : 1 * ((m : ℝ) + 1) - (m : ℝ) * 1 = 1 := by ring
          rw [hnum]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        push_cast
        linarith
  by_cases hK : K = 0
  · subst hK; simp
  · have := hmain K (by omega)
    have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith

/-- Weighted Cauchy–Schwarz for finite complex sums:
`‖∑_{j < K} z_j‖² ≤ 2 ∑_{j < K} (j + 1)² ‖z_j‖²`. -/
lemma weighted_finset_sum_norm_sq_le (K : ℕ) (z : ℕ → ℂ) :
    ‖∑ j ∈ Finset.range K, z j‖ ^ 2 ≤ 2 * ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ 2 * ‖z j‖ ^ 2 := by
  have htri : ‖∑ j ∈ Finset.range K, z j‖ ≤
      ∑ j ∈ Finset.range K, (1 / ((j : ℝ) + 1)) * (((j : ℝ) + 1) * ‖z j‖) := by
    calc ‖∑ j ∈ Finset.range K, z j‖
        ≤ ∑ j ∈ Finset.range K, ‖z j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range K, (1 / ((j : ℝ) + 1)) * (((j : ℝ) + 1) * ‖z j‖) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          field_simp [hj.ne']
  have hsq : ‖∑ j ∈ Finset.range K, z j‖ ^ 2 ≤
      (∑ j ∈ Finset.range K, (1 / ((j : ℝ) + 1)) * (((j : ℝ) + 1) * ‖z j‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
    (fun j => (1 : ℝ) / ((j : ℝ) + 1)) (fun j => ((j : ℝ) + 1) * ‖z j‖)
  have h1 : ∑ j ∈ Finset.range K, (1 / ((j : ℝ) + 1)) ^ 2 ≤ 2 := by
    simpa [one_div, inv_pow] using sum_inv_sq_succ_le_two K
  have h2 : ∑ j ∈ Finset.range K, (((j : ℝ) + 1) * ‖z j‖) ^ 2 =
      ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ 2 * ‖z j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => mul_pow _ _ 2
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ 2 * ‖z j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => by positivity
  rw [h2] at hcs
  exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right h1 hsum_nn))

/-- Elementary polynomial-geometric sum bound for all degrees `d : ℕ` and `0 < r < 1`:
`∑_{j < K} (j + 1)^d * r^j ≤ 2 ^ (d * (d + 1) / 2) / (1 - r) ^ (d + 1)`. -/
lemma sum_pow_mul_geom_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ (d K : ℕ), ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ d * r ^ j ≤
      ((2 : ℝ) ^ (d * (d + 1) / 2)) / (1 - r) ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro K
    simp only [pow_zero, one_mul, zero_mul, Nat.zero_div, zero_add, pow_one]
    rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le K]) (by linarith)
  | succ d ih =>
    intro K
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    set S : ℝ := ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ (d + 1) * r ^ j
    have htel : (1 - r) * S ≤ 1 + ((2 : ℝ) ^ (d + 1) - 1) *
        ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ d * r ^ j := by
      cases K with
      | zero => simp [S]
      | succ K' =>
        have hS1 : S = 1 + ∑ j ∈ Finset.range K', ((j : ℝ) + 2) ^ (d + 1) * r ^ (j + 1) := by
          dsimp only [S]
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one, add_comm]
          congr 1; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        have hrS : r * S = (∑ j ∈ Finset.range K', ((j : ℝ) + 1) ^ (d + 1) * r ^ (j + 1)) +
            ((K' : ℝ) + 1) ^ (d + 1) * r ^ (K' + 1) := by
          dsimp only [S]
          rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
          · rw [pow_succ]; ring
        have hdiff_le : ∀ j : ℕ, ((j : ℝ) + 2) ^ (d + 1) - ((j : ℝ) + 1) ^ (d + 1) ≤
            ((2 : ℝ) ^ (d + 1) - 1) * ((j : ℝ) + 1) ^ d := by
          intro j
          set x : ℝ := (j : ℝ) + 1
          have hx : 1 ≤ x := by dsimp only [x]; linarith
          have hbin : (x + 1) ^ (d + 1) = ∑ k ∈ Finset.range (d + 2),
              ((d + 1).choose k : ℝ) * x ^ k := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, mul_comm]
          rw [show (j : ℝ) + 2 = x + 1 by dsimp only [x]; ring, hbin, Finset.sum_range_succ]
          simp only [Nat.choose_self, Nat.cast_one, one_mul, add_sub_cancel_right]
          calc ∑ k ∈ Finset.range (d + 1), ((d + 1).choose k : ℝ) * x ^ k
              ≤ ∑ k ∈ Finset.range (d + 1), ((d + 1).choose k : ℝ) * x ^ d := by
                refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hx (by have := Finset.mem_range.mp hk; omega)) (Nat.cast_nonneg _)
            _ = (∑ k ∈ Finset.range (d + 1), ((d + 1).choose k : ℝ)) * x ^ d := (Finset.sum_mul _ _ _).symm
            _ = ((2 : ℝ) ^ (d + 1) - 1) * x ^ d := by
                have htot : ∑ k ∈ Finset.range (d + 2), ((d + 1).choose k : ℝ) = (2 : ℝ) ^ (d + 1) := by
                  exact_mod_cast Nat.sum_range_choose (d + 1)
                rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at htot
                have hsum_eq : ∑ k ∈ Finset.range (d + 1), ((d + 1).choose k : ℝ) =
                    (2 : ℝ) ^ (d + 1) - 1 := by linarith
                rw [hsum_eq]
        have hsub : (1 - r) * S ≤ 1 + ∑ j ∈ Finset.range K',
            (((j : ℝ) + 2) ^ (d + 1) - ((j : ℝ) + 1) ^ (d + 1)) * r ^ (j + 1) := by
          have hlast_nn : 0 ≤ ((K' : ℝ) + 1) ^ (d + 1) * r ^ (K' + 1) := by positivity
          have heq : (1 - r) * S = 1 +
              (∑ j ∈ Finset.range K', (((j : ℝ) + 2) ^ (d + 1) - ((j : ℝ) + 1) ^ (d + 1)) * r ^ (j + 1)) -
              ((K' : ℝ) + 1) ^ (d + 1) * r ^ (K' + 1) := by
            have h1 : (1 - r) * S = S - r * S := by ring
            rw [h1, hrS, hS1]
            have hcomb : (∑ j ∈ Finset.range K', ((j : ℝ) + 2) ^ (d + 1) * r ^ (j + 1)) -
                (∑ j ∈ Finset.range K', ((j : ℝ) + 1) ^ (d + 1) * r ^ (j + 1)) =
                ∑ j ∈ Finset.range K', (((j : ℝ) + 2) ^ (d + 1) - ((j : ℝ) + 1) ^ (d + 1)) * r ^ (j + 1) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            linarith
          linarith
        have hterm : ∑ j ∈ Finset.range K',
            (((j : ℝ) + 2) ^ (d + 1) - ((j : ℝ) + 1) ^ (d + 1)) * r ^ (j + 1) ≤
            ((2 : ℝ) ^ (d + 1) - 1) * ∑ j ∈ Finset.range (K' + 1), ((j : ℝ) + 1) ^ d * r ^ j := by
          calc ∑ j ∈ Finset.range K',
                (((j : ℝ) + 2) ^ (d + 1) - ((j : ℝ) + 1) ^ (d + 1)) * r ^ (j + 1)
              ≤ ∑ j ∈ Finset.range K', (((2 : ℝ) ^ (d + 1) - 1) * ((j : ℝ) + 1) ^ d) * r ^ j := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hrpow : r ^ (j + 1) ≤ r ^ j := by
                  rw [pow_succ]; nlinarith [pow_nonneg hr0.le j]
                have hdiff_nn : 0 ≤ ((j : ℝ) + 2) ^ (d + 1) - ((j : ℝ) + 1) ^ (d + 1) :=
                  sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) _)
                calc (((j : ℝ) + 2) ^ (d + 1) - ((j : ℝ) + 1) ^ (d + 1)) * r ^ (j + 1)
                    ≤ (((j : ℝ) + 2) ^ (d + 1) - ((j : ℝ) + 1) ^ (d + 1)) * r ^ j :=
                      mul_le_mul_of_nonneg_left hrpow hdiff_nn
                  _ ≤ (((2 : ℝ) ^ (d + 1) - 1) * ((j : ℝ) + 1) ^ d) * r ^ j :=
                      mul_le_mul_of_nonneg_right (hdiff_le j) (pow_nonneg hr0.le j)
            _ = ((2 : ℝ) ^ (d + 1) - 1) * ∑ j ∈ Finset.range K', ((j : ℝ) + 1) ^ d * r ^ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            _ ≤ ((2 : ℝ) ^ (d + 1) - 1) * ∑ j ∈ Finset.range (K' + 1), ((j : ℝ) + 1) ^ d * r ^ j := by
                have h2ge1 : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) - 1 := by
                  have : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
                  linarith
                refine mul_le_mul_of_nonneg_left ?_ h2ge1
                rw [Finset.sum_range_succ]
                linarith [show (0 : ℝ) ≤ ((K' : ℝ) + 1) ^ d * r ^ K' by positivity]
        linarith
    have hihK := ih K
    have h1le : (1 : ℝ) ≤ ((2 : ℝ) ^ (d * (d + 1) / 2)) / (1 - r) ^ (d + 1) := by
      rw [one_le_div (by positivity)]
      have h1 : (1 - r) ^ (d + 1) ≤ 1 := pow_le_one₀ h1mr.le (by linarith)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (d * (d + 1) / 2) := one_le_pow₀ (by norm_num)
      linarith
    have h2ge1 : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
      linarith
    have hcomb : (1 - r) * S ≤
        (2 : ℝ) ^ (d + 1) * (((2 : ℝ) ^ (d * (d + 1) / 2)) / (1 - r) ^ (d + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hihK h2ge1
      linarith
    have hexp : (d + 1) + d * (d + 1) / 2 = (d + 1) * (d + 2) / 2 := by
      have hdiv : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
      have hmul2 : (d + 1) * (d + 2) = 2 * (d + 1) + d * (d + 1) := by ring
      rw [hmul2, Nat.mul_add_div (by norm_num : 0 < 2)]
    have hrhs : (2 : ℝ) ^ (d + 1) * (((2 : ℝ) ^ (d * (d + 1) / 2)) / (1 - r) ^ (d + 1)) / (1 - r) =
        ((2 : ℝ) ^ ((d + 1) * (d + 2) / 2)) / (1 - r) ^ (d + 2) := by
      rw [mul_div_assoc', ← pow_add, hexp, div_div, ← pow_succ]
    have hstep : S ≤ (2 : ℝ) ^ (d + 1) * (((2 : ℝ) ^ (d * (d + 1) / 2)) / (1 - r) ^ (d + 1)) / (1 - r) :=
      (le_div_iff₀ h1mr).mpr (by linarith)
    rwa [hrhs] at hstep

/-- Complex-valued Möbius arithmetic function `μC(n) = (μ(n) : ℂ)`. -/
def moebiusC : ArithmeticFunction ℂ :=
  ⟨fun n => (ArithmeticFunction.moebius n : ℂ), by simp⟩

/-- For `1 < s.re`, `((riemannZeta s)⁻¹)²` equals the absolutely convergent L-series of `μ * μ`,
whose `n`-th coefficient has norm at most `d(n) = (Nat.divisors n).card`. -/
lemma inv_zeta_sq_eq_LSeries_moebius_sq {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(moebiusC * moebiusC) s ∧
    ((riemannZeta s)⁻¹) ^ 2 = LSeries ↗(moebiusC * moebiusC) s ∧
    ∀ n : ℕ, ‖(moebiusC * moebiusC) n‖ ≤ ((Nat.divisors n).card : ℝ) := by
  have hμ_coe : (↗moebiusC : ℕ → ℂ) = ↗(ArithmeticFunction.moebius : ArithmeticFunction ℤ) := by
    ext n; rfl
  have hsumm_μ : LSeriesSummable ↗moebiusC s := by
    rw [hμ_coe]
    exact ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hprod : riemannZeta s * LSeries ↗moebiusC s = 1 := by
    rw [hμ_coe, ← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have hinv : (riemannZeta s)⁻¹ = LSeries ↗moebiusC s :=
    inv_eq_of_mul_eq_one_right hprod
  refine ⟨ArithmeticFunction.LSeriesSummable_mul hsumm_μ hsumm_μ, ?_, ?_⟩
  · rw [hinv, sq, ArithmeticFunction.LSeries_mul' hsumm_μ hsumm_μ]
  · intro n
    rw [ArithmeticFunction.mul_apply]
    calc ‖∑ x ∈ Nat.divisorsAntidiagonal n, moebiusC x.1 * moebiusC x.2‖
        ≤ ∑ x ∈ Nat.divisorsAntidiagonal n, ‖moebiusC x.1 * moebiusC x.2‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ Nat.divisorsAntidiagonal n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul]
          have hle1 : ∀ k : ℕ, ‖moebiusC k‖ ≤ 1 := fun k => by
            change ‖(ArithmeticFunction.moebius k : ℂ)‖ ≤ 1
            by_cases hk : Squarefree k
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hk]; simp
            · simp [ArithmeticFunction.moebius, hk]
          nlinarith [hle1 x.1, hle1 x.2, norm_nonneg (moebiusC x.1), norm_nonneg (moebiusC x.2)]
      _ ≤ ((Nat.divisors n).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          norm_cast
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro x hx
            rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hmul, hn0⟩
            exact Nat.mem_divisors.mpr ⟨⟨x.2, hmul.symm⟩, hn0⟩
          · intro x hx y hy hfst
            rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hxmul, hn0⟩
            rcases Nat.mem_divisorsAntidiagonal.mp hy with ⟨hymul, _⟩
            have hx1 : x.1 ≠ 0 := fun h0 => hn0 (by rw [h0, zero_mul] at hxmul; exact hxmul.symm)
            apply Prod.ext hfst
            exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx1) (by rw [hxmul, hfst, hymul])

/-- Elementary exponential-dominates-polynomial bound: `x ^ 9 ≤ exp x` for `x ≥ 400`. -/
lemma pow_nine_le_exp_of_ge_400 {x : ℝ} (hx : 400 ≤ x) : x ^ 9 ≤ Real.exp x := by
  have h1 : x / 20 ≤ Real.exp (x / 20) := by linarith [Real.add_one_le_exp (x / 20)]
  have h20 := pow_le_pow_left₀ (by linarith) h1 20
  rw [← Real.exp_nat_mul] at h20
  have harg : (20 : ℕ) * (x / 20) = x := by push_cast; ring
  rw [harg, div_pow] at h20
  have hx11 : (20 : ℝ) ^ 20 ≤ x ^ 11 := by
    calc (20 : ℝ) ^ 20 ≤ (400 : ℝ) ^ 11 := by norm_num
      _ ≤ x ^ 11 := pow_le_pow_left₀ (by norm_num) hx 11
  have hfrac : x ^ 9 ≤ x ^ 20 / (20 : ℝ) ^ 20 := by
    rw [le_div_iff₀ (by positivity)]
    have h911 : x ^ 9 * x ^ 11 = x ^ 20 := by rw [← pow_add]
    have := mul_le_mul_of_nonneg_left hx11 (pow_nonneg (by linarith : (0 : ℝ) ≤ x) 9)
    linarith
  exact hfrac.trans h20

/-- Elementary inequality `x / 2 ≤ 1 - exp (-x)` for `0 ≤ x ≤ 1`. -/
lemma half_mul_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h2 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Coefficient sequence `a_η(n) = (μ * μ)(n) / n^{1 + η}` for `n ≥ 1`, `0` at `n = 0`. -/
def moebiusSqCoeff (η : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (moebiusC * moebiusC) n / ((n : ℝ) ^ (1 + η) : ℝ)

/-- Pointwise bound `‖a_η(n)‖ ≤ d(n) / n^{1 + η}` for `n ≥ 1` and `η > 0`. -/
lemma norm_moebiusSqCoeff_le {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) :
    ‖moebiusSqCoeff η n‖ ≤ ((Nat.divisors n).card : ℝ) / (n : ℝ) ^ (1 + η) := by
  have hn0 : n ≠ 0 := by omega
  simp only [moebiusSqCoeff, hn0, ite_false, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have hb := (inv_zeta_sq_eq_LSeries_moebius_sq (s := ((1 + η : ℝ) : ℂ)) (by simp; linarith)).2.2 n
  exact div_le_div_of_nonneg_right hb (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Exact identity between `LSeries.term (μ * μ) (1/2 + σ + i u) n` and `a_η(n) n^{-i u}`. -/
lemma LSeries_term_moebiusSq_eq {σ η u : ℝ} (hη_eq : η = σ - 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    LSeries.term ↗(moebiusC * moebiusC) (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) n =
      moebiusSqCoeff η n * (n : ℂ) ^ (-(Complex.I * (u : ℂ))) := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hre_eq : ((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I =
      ((1 + η : ℝ) : ℂ) + Complex.I * (u : ℂ) := by rw [hη_eq]; push_cast; ring
  have hcpow : ((n : ℂ) ^ (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹ =
      (((n : ℝ) ^ (1 + η) : ℝ) : ℂ)⁻¹ * (n : ℂ) ^ (-(Complex.I * (u : ℂ))) := by
    rw [hre_eq, Complex.cpow_add _ _ (by exact_mod_cast hn0), mul_inv,
        Complex.ofReal_cpow hn_pos.le]
    congr 1
    exact (Complex.cpow_neg _ _).symm
  rw [LSeries.term_of_ne_zero hn0]
  dsimp only [moebiusSqCoeff]
  simp only [hn0, ↓reduceIte]
  rw [div_eq_mul_inv ((moebiusC * moebiusC) n), hcpow, div_eq_mul_inv, mul_assoc]

/-- Initial-block `∑_{n=1}^{N₀} ‖a_η(n)‖² ≤ 2^14` for all `η > 0` and `N₀ : ℕ`. -/
lemma sum_init_moebiusSqCoeff_sq_le {η : ℝ} (hη : 0 < η) (N₀ : ℕ) :
    ∑ n ∈ Finset.Icc 1 N₀, ‖moebiusSqCoeff η n‖ ^ 2 ≤ (2 : ℝ) ^ 14 := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (N₀ + 1) : Set ℕ)
      (fun m => Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1)) := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n h1 h2
    rw [Finset.mem_Icc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt
      have : 1 ≤ 2 ^ (m₁ + 1) := Nat.one_le_two_pow
      omega
    · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hgt
      have : 1 ≤ 2 ^ (m₂ + 1) := Nat.one_le_two_pow
      omega
  have hsub : Finset.Icc 1 N₀ ⊆
      (Finset.range (N₀ + 1)).biUnion (fun m => Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1)) := by
    intro n hn; rw [Finset.mem_Icc] at hn
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 n, Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr ?_⟩
    · exact lt_of_le_of_lt (Nat.log_le_self 2 n) (by omega)
    · exact ⟨Nat.pow_log_le_self 2 (by omega),
        Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)⟩
  have hle1 : ∑ n ∈ Finset.Icc 1 N₀, ‖moebiusSqCoeff η n‖ ^ 2 ≤
      ∑ m ∈ Finset.range (N₀ + 1), ∑ n ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1),
        ((Nat.divisors n).card : ℝ) ^ 2 / ((2 ^ m : ℕ) : ℝ) ^ 2 := by
    calc ∑ n ∈ Finset.Icc 1 N₀, ‖moebiusSqCoeff η n‖ ^ 2
        ≤ ∑ n ∈ (Finset.range (N₀ + 1)).biUnion (fun m => Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1)),
            ‖moebiusSqCoeff η n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = ∑ m ∈ Finset.range (N₀ + 1), ∑ n ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1),
            ‖moebiusSqCoeff η n‖ ^ 2 := Finset.sum_biUnion hdisj
      _ ≤ ∑ m ∈ Finset.range (N₀ + 1), ∑ n ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1),
            ((Nat.divisors n).card : ℝ) ^ 2 / ((2 ^ m : ℕ) : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp hn).1
          have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hpow_ge : ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 + η) :=
            h2m_le.trans (by
              calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ (n : ℝ) ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith))
          have h2 : ((Nat.divisors n).card : ℝ) / (n : ℝ) ^ (1 + η) ≤
              ((Nat.divisors n).card : ℝ) / ((2 ^ m : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow_ge
          have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_moebiusSqCoeff_le hη hn1).trans h2) 2
          rwa [div_pow] at hsq
  have hshell : ∀ m : ℕ,
      ∑ n ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1),
        ((Nat.divisors n).card : ℝ) ^ 2 / ((2 ^ m : ℕ) : ℝ) ^ 2 ≤
      16 * ((m : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ m := by
    intro m
    rw [← Finset.sum_div]
    have hsub_m : Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1) ⊆ Finset.Icc 1 (2 ^ (m + 1)) := by
      intro n hn; rw [Finset.mem_Icc] at hn ⊢
      exact ⟨le_trans Nat.one_le_two_pow hn.1, le_trans hn.2 (Nat.sub_le _ 1)⟩
    have hsum_m := (Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun _ _ _ => sq_nonneg _).trans
      (sum_divisors_card_sq_le (M := 2 ^ (m + 1)) Nat.one_le_two_pow)
    have hlog_le : 1 + Real.log ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast; nlinarith
    have hnum_le : ((2 ^ (m + 1) : ℕ) : ℝ) * (1 + Real.log ((2 ^ (m + 1) : ℕ) : ℝ)) ^ 3 ≤
        ((2 ^ (m + 1) : ℕ) : ℝ) * (2 * ((m : ℝ) + 1)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) by exact_mod_cast Nat.one_le_two_pow)])
        hlog_le 3) (Nat.cast_nonneg _)
    have hdiv_le := div_le_div_of_nonneg_right (hsum_m.trans hnum_le)
      (by positivity : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ 2)
    have hsimp : ((2 ^ (m + 1) : ℕ) : ℝ) * (2 * ((m : ℝ) + 1)) ^ 3 / ((2 ^ m : ℕ) : ℝ) ^ 2 =
        16 * ((m : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ m := by
      push_cast; rw [pow_succ, one_div, inv_pow]; field_simp; ring
    rwa [hsimp] at hdiv_le
  have hgeom := sum_pow_mul_geom_le (r := 1 / 2) (by norm_num) (by norm_num) 3 (N₀ + 1)
  have hle2 : ∑ m ∈ Finset.range (N₀ + 1), 16 * ((m : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ m ≤ (2 : ℝ) ^ 14 := by
    have hpull : ∑ m ∈ Finset.range (N₀ + 1), 16 * ((m : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ m =
        16 * ∑ m ∈ Finset.range (N₀ + 1), ((m : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hpull]
    have hval : 16 * ((2 : ℝ) ^ (3 * (3 + 1) / 2) / (1 - (1 / 2 : ℝ)) ^ (3 + 1)) = (2 : ℝ) ^ 14 := by norm_num
    linarith
  exact hle1.trans ((Finset.sum_le_sum fun m _ => hshell m).trans hle2)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `∑_{n=1}^2 d(n)² = 5 ≤ 2 (1 + log 2)³` and `∑_{j < 3} 1/(j+1)² ≤ 2`. -/
example :
    ∑ n ∈ Finset.Icc 1 2, ((Nat.divisors n).card : ℝ) ^ 2 ≤
      (2 : ℝ) * (1 + Real.log (2 : ℝ)) ^ 3 ∧
    ∑ j ∈ Finset.range 3, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 :=
  ⟨sum_divisors_card_sq_le (by norm_num), sum_inv_sq_succ_le_two 3⟩

end HardGapBarrier1.SubharmonicDisk
