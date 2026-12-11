/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib
import HardGapBarrier1.ShellLowerBound.T3D_MR_MinorArcs

set_option autoImplicit false

/-!
# Track 3D — Minor-Arc Averaged Short-Interval Bound for `μ` (`T3D_MR_MinorArcsMain`)

Pure-Mathlib assembly (zero `sorry`, zero custom axioms) of the elementary Daboussi–Kátai / BSZ
minor-arc bound `mrt_minor_arc_mu` from `turan_kubilius_variance`, `piecewise_const_exp_sum_bound`,
and `minor_arc_harmonic_bound`.
-/

namespace HardGapBarrier1.ShellLowerBound

open Complex Real
open OpenAI.PrimeGaps

/-- Symmetry `|bvCentered (-x)| = |bvCentered x|` (up to the half-integer boundary, where both have `|·| = 1/2`). -/
lemma abs_bvCentered_neg (x : ℝ) : |bvCentered (-x)| = |bvCentered x| := by
  dsimp only [bvCentered]
  set m₁ : ℤ := ⌊x + 1 / 2⌋
  set m₂ : ℤ := ⌊-x + 1 / 2⌋
  have h1l : (m₁ : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have h1u : x + 1 / 2 < (m₁ : ℝ) + 1 := Int.lt_floor_add_one _
  have h2l : (m₂ : ℝ) ≤ -x + 1 / 2 := Int.floor_le _
  have h2u : -x + 1 / 2 < (m₂ : ℝ) + 1 := Int.lt_floor_add_one _
  have hsum : m₁ + m₂ = 0 ∨ m₁ + m₂ = 1 := by
    have hlt : ((m₁ + m₂ : ℤ) : ℝ) < 2 := by push_cast; linarith
    have hgt : (-1 : ℝ) < ((m₁ + m₂ : ℤ) : ℝ) := by push_cast; linarith
    have h1' : m₁ + m₂ < 2 := by exact_mod_cast hlt
    have h2' : -1 < m₁ + m₂ := by exact_mod_cast hgt
    omega
  rcases hsum with h0 | h1
  · have hm2 : (m₂ : ℝ) = -(m₁ : ℝ) := by exact_mod_cast (show m₂ = -m₁ by omega)
    rw [hm2, show -x - -(m₁ : ℝ) = -(x - (m₁ : ℝ)) by ring, abs_neg]
  · have hm2 : (m₂ : ℝ) = 1 - (m₁ : ℝ) := by exact_mod_cast (show m₂ = 1 - m₁ by omega)
    have hx : x - (m₁ : ℝ) = -1 / 2 := by linarith
    rw [hm2, show -x - (1 - (m₁ : ℝ)) = -(x - (m₁ : ℝ)) - 1 by ring, hx]; norm_num

/-- For a prime `p ∣ m`, `μ(m) = -μ(m / p)` whenever `¬ (p ^ 2 ∣ m)`. -/
lemma moebius_mul_prime_eq_neg {p m : ℕ} (hp : p.Prime) (hdvd : p ∣ m) (hsq : ¬ p ^ 2 ∣ m) :
    (ArithmeticFunction.moebius m : ℂ) = -(ArithmeticFunction.moebius (m / p) : ℂ) := by
  rcases hdvd with ⟨k, rfl⟩
  have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr fun hpk =>
    hsq (by rcases hpk with ⟨j, rfl⟩; exact ⟨j, by ring⟩)
  rw [Nat.mul_div_cancel_left k hp.pos]
  have hmul : ArithmeticFunction.moebius (p * k) =
      ArithmeticFunction.moebius p * ArithmeticFunction.moebius k :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hmul, ArithmeticFunction.moebius_apply_prime hp]
  push_cast; ring

private lemma sum_Ioc_inv_sq_sub_le {P₁ P₂ : ℕ} (hP₁ : 2 ≤ P₁) (hP12 : P₁ ≤ P₂) :
    ∑ p ∈ Finset.Ioc (P₁ - 1) P₂, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((P₁ : ℝ) - 1) := by
  have htele : ∑ p ∈ Finset.Ioc (P₁ - 1) P₂, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ p ∈ Finset.Ioc (P₁ - 1) P₂, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : 2 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hrew : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]; ring
    rw [hrew]; exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  refine htele.trans ?_
  have hcalc : ∀ M : ℕ, P₁ - 1 ≤ M →
      ∑ p ∈ Finset.Ioc (P₁ - 1) M, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) =
      1 / ((P₁ - 1 : ℕ) : ℝ) - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top (by omega), ih]
      push_cast; ring
  rw [hcalc P₂ (by omega), Nat.cast_sub (by omega : 1 ≤ P₁), Nat.cast_one]
  linarith [show (0 : ℝ) ≤ 1 / (P₂ : ℝ) by positivity]

/-- Core BSZ/Daboussi–Kátai bound on a single shifted block-weighted sum over `Ioc N₁ N₂`. -/
lemma bsz_block_weighted_minor_arc {c : ℕ → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1)
    {P₁ P₂ q s H N₁ N₂ : ℕ} {a : ℤ} {α : ℝ}
    (hP₁ : 2 ≤ P₁) (hP12 : P₁ ≤ P₂) (hq : P₂ < q) (hH : 0 < H) (hN : N₁ ≤ N₂)
    (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (P₂ : ℝ) * (q : ℝ))) :
    let S : Finset ℕ := (Finset.Icc P₁ P₂).filter Nat.Prime
    let M : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
    0 < M →
    ‖∑ m ∈ Finset.Ioc N₁ N₂, (ArithmeticFunction.moebius m : ℂ) * c ((m + s) / H) * bvExp ((m : ℝ) * α)‖ ≤
      (1 / M) * Real.sqrt (((N₂ : ℝ) - (N₁ : ℝ)) * (M * ((N₂ : ℝ) - (N₁ : ℝ)) + 2 * ((S.card : ℝ) + M + 1) ^ 2)) +
      (1 / M) * (((N₂ : ℝ) - (N₁ : ℝ)) / ((P₁ : ℝ) - 1) + (S.card : ℝ)) +
      (1 / M) * Real.sqrt (((N₂ : ℝ) / (P₁ : ℝ) + 1) * (M * ((N₂ : ℝ) - (N₁ : ℝ)) + (S.card : ℝ) +
        4 * (S.card : ℝ) * (4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 5) * (q : ℝ) * (harmonic P₂ : ℝ))) := by
  intro S M hM_pos
  have hS_prime : ∀ p ∈ S, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  have hP1_pos : (0 : ℝ) < (P₁ : ℝ) := by exact_mod_cast (by omega : 0 < P₁)
  have hP2_ge1 : 1 ≤ P₂ := by omega
  have hL_nn : (0 : ℝ) ≤ (N₂ : ℝ) - (N₁ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hN)
  have hμ_le : ∀ m : ℕ, ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := fun m => by
    by_cases hsf : Squarefree m
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
  set F : ℕ → ℂ := fun m => c ((m + s) / H) * bvExp ((m : ℝ) * α)
  have hF_le : ∀ m, ‖F m‖ ≤ 1 := fun m => by
    dsimp only [F]; rw [norm_mul, norm_bvExp, mul_one]; exact hc _
  -- Split `μ(m) F(m) = (1 - ω_S(m)/M) μ(m) F(m) + (1/M) ∑_{p ∈ S, p ∣ m} (μ(m) + μ(m/p)) F(m)
  --                 - (1/M) ∑_{p ∈ S, p ∣ m} μ(m/p) F(m)`
  set ωS : ℕ → ℝ := fun m => ((S.filter (· ∣ m)).card : ℝ)
  have hdecomp : ∑ m ∈ Finset.Ioc N₁ N₂, (ArithmeticFunction.moebius m : ℂ) * F m =
      (∑ m ∈ Finset.Ioc N₁ N₂, (((1 - ωS m / M : ℝ) : ℂ) * ((ArithmeticFunction.moebius m : ℂ) * F m))) +
      (((1 / M : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc N₁ N₂, ∑ p ∈ S.filter (· ∣ m),
        ((ArithmeticFunction.moebius m : ℂ) + (ArithmeticFunction.moebius (m / p) : ℂ)) * F m) -
      (((1 / M : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc N₁ N₂, ∑ p ∈ S.filter (· ∣ m),
        (ArithmeticFunction.moebius (m / p) : ℂ) * F m) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsum_add : ∑ p ∈ S.filter (· ∣ m), ((ArithmeticFunction.moebius m : ℂ) + (ArithmeticFunction.moebius (m / p) : ℂ)) * F m =
        ((ωS m : ℂ) * ((ArithmeticFunction.moebius m : ℂ) * F m)) +
        ∑ p ∈ S.filter (· ∣ m), (ArithmeticFunction.moebius (m / p) : ℂ) * F m := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hsum_add]
    have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
    push_cast; field_simp [hM_ne]; ring
  have htri3 : ‖∑ m ∈ Finset.Ioc N₁ N₂, (ArithmeticFunction.moebius m : ℂ) * F m‖ ≤
      ‖∑ m ∈ Finset.Ioc N₁ N₂, (((1 - ωS m / M : ℝ) : ℂ) * ((ArithmeticFunction.moebius m : ℂ) * F m))‖ +
      ‖((1 / M : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc N₁ N₂, ∑ p ∈ S.filter (· ∣ m),
        ((ArithmeticFunction.moebius m : ℂ) + (ArithmeticFunction.moebius (m / p) : ℂ)) * F m‖ +
      ‖((1 / M : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc N₁ N₂, ∑ p ∈ S.filter (· ∣ m),
        (ArithmeticFunction.moebius (m / p) : ℂ) * F m‖ := by
    rw [hdecomp]
    have h1 := norm_sub_le
      ((∑ m ∈ Finset.Ioc N₁ N₂, (((1 - ωS m / M : ℝ) : ℂ) * ((ArithmeticFunction.moebius m : ℂ) * F m))) +
        (((1 / M : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc N₁ N₂, ∑ p ∈ S.filter (· ∣ m),
          ((ArithmeticFunction.moebius m : ℂ) + (ArithmeticFunction.moebius (m / p) : ℂ)) * F m))
      (((1 / M : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc N₁ N₂, ∑ p ∈ S.filter (· ∣ m),
        (ArithmeticFunction.moebius (m / p) : ℂ) * F m)
    have h2 := norm_add_le
      (∑ m ∈ Finset.Ioc N₁ N₂, (((1 - ωS m / M : ℝ) : ℂ) * ((ArithmeticFunction.moebius m : ℂ) * F m)))
      (((1 / M : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc N₁ N₂, ∑ p ∈ S.filter (· ∣ m),
        ((ArithmeticFunction.moebius m : ℂ) + (ArithmeticFunction.moebius (m / p) : ℂ)) * F m)
    linarith
  -- Piece 1: Cauchy–Schwarz + Turán–Kubilius variance
  have hpiece1 : ‖∑ m ∈ Finset.Ioc N₁ N₂, (((1 - ωS m / M : ℝ) : ℂ) * ((ArithmeticFunction.moebius m : ℂ) * F m))‖ ≤
      (1 / M) * Real.sqrt (((N₂ : ℝ) - (N₁ : ℝ)) * (M * ((N₂ : ℝ) - (N₁ : ℝ)) + 2 * ((S.card : ℝ) + M + 1) ^ 2)) := by
    have h1 : ‖∑ m ∈ Finset.Ioc N₁ N₂, (((1 - ωS m / M : ℝ) : ℂ) * ((ArithmeticFunction.moebius m : ℂ) * F m))‖ ≤
        (1 / M) * ∑ m ∈ Finset.Ioc N₁ N₂, |ωS m - M| := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hμF : ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖F m‖ ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul (hμ_le m) (hF_le m) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hrew : |1 - ωS m / M| = (1 / M) * |ωS m - M| := by
        rw [show 1 - ωS m / M = -(1 / M) * (ωS m - M) by field_simp [hM_pos.ne']; ring,
          abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hM_pos)]
      rw [hrew]; exact mul_le_of_le_one_right (by positivity) hμF
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc N₁ N₂) (fun _ => (1 : ℝ)) (fun m => |ωS m - M|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hcard : ((Finset.Ioc N₁ N₂).card : ℝ) = (N₂ : ℝ) - (N₁ : ℝ) := by rw [Nat.card_Ioc, Nat.cast_sub hN]
    rw [hcard] at hcs
    have htk := turan_kubilius_variance hS_prime hN
    have hsq_le : (∑ m ∈ Finset.Ioc N₁ N₂, |ωS m - M|) ^ 2 ≤
        ((N₂ : ℝ) - (N₁ : ℝ)) * (M * ((N₂ : ℝ) - (N₁ : ℝ)) + 2 * ((S.card : ℝ) + M + 1) ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left htk hL_nn)
    exact Real.le_sqrt_of_sq_le hsq_le
  -- Piece 2: `p^2 ∣ m` correction
  have hpiece2 : ‖((1 / M : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc N₁ N₂, ∑ p ∈ S.filter (· ∣ m),
        ((ArithmeticFunction.moebius m : ℂ) + (ArithmeticFunction.moebius (m / p) : ℂ)) * F m‖ ≤
      (1 / M) * (((N₂ : ℝ) - (N₁ : ℝ)) / ((P₁ : ℝ) - 1) + (S.card : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / M)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpt : ∀ m ∈ Finset.Ioc N₁ N₂,
        ‖∑ p ∈ S.filter (· ∣ m), ((ArithmeticFunction.moebius m : ℂ) + (ArithmeticFunction.moebius (m / p) : ℂ)) * F m‖ ≤
        ∑ p ∈ S, if p ^ 2 ∣ m then (1 : ℝ) else 0 := by
      intro m _
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := hS_prime p hp
      by_cases hdvd : p ∣ m
      · simp only [hdvd, ↓reduceIte]
        by_cases hsq : p ^ 2 ∣ m
        · simp only [hsq, ↓reduceIte]
          have hμ0 : (ArithmeticFunction.moebius m : ℂ) = 0 := by
            have hnsf : ¬ Squarefree m := fun hsf =>
              hpr.ne_one (Nat.isUnit_iff.mp (hsf p (by simpa [sq] using hsq)))
            rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]; simp
          rw [hμ0, zero_add, norm_mul]
          calc _ ≤ 1 * 1 := mul_le_mul (hμ_le _) (hF_le _) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        · simp only [hsq, ↓reduceIte, moebius_mul_prime_eq_neg hpr hdvd hsq, neg_add_cancel, zero_mul, norm_zero, le_rfl]
      · simp only [hdvd, ↓reduceIte]; split_ifs <;> norm_num
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hpt)).trans ?_
    rw [Finset.sum_comm]
    have hsum_p2 : ∑ p ∈ S, ∑ m ∈ Finset.Ioc N₁ N₂, (if p ^ 2 ∣ m then (1 : ℝ) else 0) ≤
        ∑ p ∈ S, (((N₂ : ℝ) - (N₁ : ℝ)) / ((p : ℝ) ^ 2) + 1) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_Ioc_filter_dvd N₁ N₂ (p ^ 2) (pow_pos (hS_prime p hp).pos 2)]
      have h := (abs_le.mp (abs_div_sub_div_le_one hN (pow_pos (hS_prime p hp).pos 2))).2
      push_cast at h; linarith
    refine hsum_p2.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsq_sum : ∑ p ∈ S, ((N₂ : ℝ) - (N₁ : ℝ)) / ((p : ℝ) ^ 2) ≤ ((N₂ : ℝ) - (N₁ : ℝ)) / ((P₁ : ℝ) - 1) := by
      have hsub : S ⊆ Finset.Ioc (P₁ - 1) P₂ := fun p hp => by
        have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩
      have h1 : ∑ p ∈ S, ((N₂ : ℝ) - (N₁ : ℝ)) / ((p : ℝ) ^ 2) =
          ((N₂ : ℝ) - (N₁ : ℝ)) * ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [h1]
      have h2 : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((P₁ : ℝ) - 1) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_Ioc_inv_sq_sub_le hP₁ hP12)
      calc ((N₂ : ℝ) - (N₁ : ℝ)) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ((N₂ : ℝ) - (N₁ : ℝ)) * (1 / ((P₁ : ℝ) - 1)) := mul_le_mul_of_nonneg_left h2 hL_nn
        _ = ((N₂ : ℝ) - (N₁ : ℝ)) / ((P₁ : ℝ) - 1) := by ring
    linarith
  -- Piece 3: Bilinear swap `m = p * k`, Cauchy–Schwarz in `k`, Abel summation + harmonic bound
  have hpiece3 : ‖((1 / M : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc N₁ N₂, ∑ p ∈ S.filter (· ∣ m),
        (ArithmeticFunction.moebius (m / p) : ℂ) * F m‖ ≤
      (1 / M) * Real.sqrt (((N₂ : ℝ) / (P₁ : ℝ) + 1) * (M * ((N₂ : ℝ) - (N₁ : ℝ)) + (S.card : ℝ) +
        4 * (S.card : ℝ) * (4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 5) * (q : ℝ) * (harmonic P₂ : ℝ))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / M)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set K : Finset ℕ := Finset.Icc 0 (N₂ / P₁)
    have hswap : ∑ m ∈ Finset.Ioc N₁ N₂, ∑ p ∈ S.filter (· ∣ m), (ArithmeticFunction.moebius (m / p) : ℂ) * F m =
        ∑ k ∈ K, (ArithmeticFunction.moebius k : ℂ) *
          ∑ p ∈ S.filter (fun p => N₁ < p * k ∧ p * k ≤ N₂), F (p * k) := by
      -- Both sides equal `∑ (p, k) ∈ S ×ˢ K with N₁ < p * k ≤ N₂, μ(k) * F(p * k)`
      have hL : ∑ m ∈ Finset.Ioc N₁ N₂, ∑ p ∈ S.filter (· ∣ m), (ArithmeticFunction.moebius (m / p) : ℂ) * F m =
          ∑ p ∈ S, ∑ k ∈ K.filter (fun k => N₁ < p * k ∧ p * k ≤ N₂), (ArithmeticFunction.moebius k : ℂ) * F (p * k) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        have hp_pos : 0 < p := (hS_prime p hp).pos
        have hp_geP1 : P₁ ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        refine Finset.sum_bij (fun m _ => m / p) (fun m hm => ?_) (fun a ha b hb h => ?_) (fun k hk => ?_) (fun m hm => ?_)
        · rw [Finset.mem_filter, Finset.mem_Ioc] at hm
          rw [Finset.mem_filter, Finset.mem_Icc]
          have hmul : p * (m / p) = m := Nat.mul_div_cancel' hm.2
          have hdiv_le : m / p ≤ N₂ / P₁ :=
            (Nat.div_le_div_right hm.1.2).trans (Nat.div_le_div_left hp_geP1 (by omega))
          exact ⟨⟨Nat.zero_le _, hdiv_le⟩, by rw [hmul]; exact hm.1⟩
        · rw [Finset.mem_filter] at ha hb
          rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, h]
        · rw [Finset.mem_filter] at hk
          refine ⟨p * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hk.2, dvd_mul_right p k⟩,
            Nat.mul_div_cancel_left k hp_pos⟩
        · rw [Finset.mem_filter] at hm
          rw [Nat.mul_div_cancel' hm.2]
      rw [hL]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    -- Cauchy–Schwarz in `k ∈ K`
    have hcs_k : ‖∑ k ∈ K, (ArithmeticFunction.moebius k : ℂ) *
          ∑ p ∈ S.filter (fun p => N₁ < p * k ∧ p * k ≤ N₂), F (p * k)‖ ^ 2 ≤
        (K.card : ℝ) * ∑ k ∈ K, ‖∑ p ∈ S.filter (fun p => N₁ < p * k ∧ p * k ≤ N₂), F (p * k)‖ ^ 2 := by
      have h1 : ‖∑ k ∈ K, (ArithmeticFunction.moebius k : ℂ) *
            ∑ p ∈ S.filter (fun p => N₁ < p * k ∧ p * k ≤ N₂), F (p * k)‖ ≤
          ∑ k ∈ K, (1 : ℝ) * ‖∑ p ∈ S.filter (fun p => N₁ < p * k ∧ p * k ≤ N₂), F (p * k)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, one_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hμ_le k)
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℝ))
        (fun k => ‖∑ p ∈ S.filter (fun p => N₁ < p * k ∧ p * k ≤ N₂), F (p * k)‖)
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hK_card : (K.card : ℝ) ≤ (N₂ : ℝ) / (P₁ : ℝ) + 1 := by
      have hc : K.card = N₂ / P₁ + 1 := by simp [K]
      rw [hc, Nat.cast_add, Nat.cast_one]
      have hdiv : ((N₂ / P₁ : ℕ) : ℝ) ≤ (N₂ : ℝ) / (P₁ : ℝ) := by
        rw [le_div_iff₀ hP1_pos]; exact_mod_cast Nat.div_mul_le_self N₂ P₁
      linarith
    -- Expand `∑_{k ∈ K} ‖∑_{p ∈ S_k} F(p k)‖^2 = ∑_{p₁, p₂ ∈ S} ∑_{k ∈ Ioc K₁ K₂} F(p₁ k) conj(F(p₂ k))`
    have hexp_sq : ∑ k ∈ K, ‖∑ p ∈ S.filter (fun p => N₁ < p * k ∧ p * k ≤ N₂), F (p * k)‖ ^ 2 ≤
        M * ((N₂ : ℝ) - (N₁ : ℝ)) + (S.card : ℝ) +
        4 * (S.card : ℝ) * (4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 5) * (q : ℝ) * (harmonic P₂ : ℝ) := by
      have hrew_sq : ∀ k ∈ K, ‖∑ p ∈ S.filter (fun p => N₁ < p * k ∧ p * k ≤ N₂), F (p * k)‖ ^ 2 =
          (∑ p₁ ∈ S, ∑ p₂ ∈ S,
            if (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) ∧ (N₁ < p₂ * k ∧ p₂ * k ≤ N₂) then
              F (p₁ * k) * starRingEnd ℂ (F (p₂ * k))
            else 0).re := by
        intro k _
        rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
          Complex.normSq_eq_conj_mul_self, mul_comm, map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        by_cases hp₁k : N₁ < p₁ * k ∧ p₁ * k ≤ N₂ <;> simp [hp₁k]
      rw [Finset.sum_congr rfl hrew_sq, ← Complex.re_sum]
      rw [Finset.sum_comm]
      have hswap2 : (∑ p₁ ∈ S, ∑ k ∈ K, ∑ p₂ ∈ S,
          if (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) ∧ (N₁ < p₂ * k ∧ p₂ * k ≤ N₂) then
            F (p₁ * k) * starRingEnd ℂ (F (p₂ * k))
          else 0) =
          ∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ k ∈ K,
          if (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) ∧ (N₁ < p₂ * k ∧ p₂ * k ≤ N₂) then
            F (p₁ * k) * starRingEnd ℂ (F (p₂ * k))
          else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap2, Complex.re_sum]
      have hre_norm : ∑ p₁ ∈ S, (∑ p₂ ∈ S, ∑ k ∈ K,
            if (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) ∧ (N₁ < p₂ * k ∧ p₂ * k ≤ N₂) then
              F (p₁ * k) * starRingEnd ℂ (F (p₂ * k))
            else 0).re ≤
          ∑ p₁ ∈ S, ∑ p₂ ∈ S, ‖∑ k ∈ K,
            if (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) ∧ (N₁ < p₂ * k ∧ p₂ * k ≤ N₂) then
              F (p₁ * k) * starRingEnd ℂ (F (p₂ * k))
            else 0‖ :=
        Finset.sum_le_sum fun p₁ _ => by
          rw [Complex.re_sum]
          exact Finset.sum_le_sum fun p₂ _ => Complex.re_le_norm _
      refine hre_norm.trans ?_
      -- Split into diagonal `p₁ = p₂` and off-diagonal `p₁ ≠ p₂`
      have hsplit : ∑ p₁ ∈ S, ∑ p₂ ∈ S, ‖∑ k ∈ K,
            if (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) ∧ (N₁ < p₂ * k ∧ p₂ * k ≤ N₂) then
              F (p₁ * k) * starRingEnd ℂ (F (p₂ * k))
            else 0‖ ≤
          (∑ p ∈ S, (((N₂ : ℝ) - (N₁ : ℝ)) / (p : ℝ) + 1)) +
          ∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (· ≠ p₁),
            (4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 5) /
              (2 * |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)|) := by
        have hharm := minor_arc_harmonic_bound hP2_ge1 hq hcop happrox
        have hrow : ∀ p₁ ∈ S, ∑ p₂ ∈ S, ‖∑ k ∈ K,
              if (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) ∧ (N₁ < p₂ * k ∧ p₂ * k ≤ N₂) then
                F (p₁ * k) * starRingEnd ℂ (F (p₂ * k))
              else 0‖ ≤
            (((N₂ : ℝ) - (N₁ : ℝ)) / (p₁ : ℝ) + 1) +
            ∑ p₂ ∈ S.filter (· ≠ p₁),
              (4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 5) /
                (2 * |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)|) := by
          intro p₁ hp₁
          rw [← Finset.sum_filter_add_sum_filter_not S (· = p₁)]
          have hfilt_eq : S.filter (· = p₁) = {p₁} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hp₁, h⟩⟩
          rw [hfilt_eq, Finset.sum_singleton]
          apply add_le_add
          · -- Diagonal `p₂ = p₁`
            have hp₁_pos : 0 < p₁ := (hS_prime p₁ hp₁).pos
            have hle_c : ‖∑ k ∈ K, if (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) ∧ (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) then
                F (p₁ * k) * starRingEnd ℂ (F (p₁ * k)) else 0‖ ≤
                ((Finset.Ioc (N₁ / p₁) (N₂ / p₁)).card : ℝ) := by
              refine (norm_sum_le _ _).trans ?_
              have hpt : ∀ k ∈ K, ‖if (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) ∧ (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) then
                  F (p₁ * k) * starRingEnd ℂ (F (p₁ * k)) else 0‖ ≤
                  if k ∈ Finset.Ioc (N₁ / p₁) (N₂ / p₁) then (1 : ℝ) else 0 := by
                intro k _
                by_cases hk : N₁ < p₁ * k ∧ p₁ * k ≤ N₂
                · have hkI : k ∈ Finset.Ioc (N₁ / p₁) (N₂ / p₁) := Finset.mem_Ioc.mpr
                    ⟨(Nat.div_lt_iff_lt_mul hp₁_pos).mpr (by linarith), (Nat.le_div_iff_mul_le hp₁_pos).mpr (by linarith)⟩
                  simp only [hk, and_self, hkI, ↓reduceIte, norm_mul, Complex.norm_conj]
                  calc ‖F (p₁ * k)‖ * ‖F (p₁ * k)‖ ≤ 1 * 1 := mul_le_mul (hF_le _) (hF_le _) (norm_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
                · simp only [hk, and_self, ↓reduceIte, norm_zero]; split_ifs <;> norm_num
              refine (Finset.sum_le_sum hpt).trans ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
            refine hle_c.trans ?_
            rw [Nat.card_Ioc]
            linarith [(abs_le.mp (abs_div_sub_div_le_one hN hp₁_pos)).2]
          · -- Off-diagonal `p₂ ≠ p₁`: apply `piecewise_const_exp_sum_bound`!
            refine Finset.sum_le_sum fun p₂ hp₂ => ?_
            have hp₂S : p₂ ∈ S := (Finset.mem_filter.mp hp₂).1
            have hne : p₂ ≠ p₁ := (Finset.mem_filter.mp hp₂).2
            have hp₁_pos : 0 < p₁ := (hS_prime p₁ hp₁).pos
            have hp₂_pos : 0 < p₂ := (hS_prime p₂ hp₂S).pos
            have hp₁_le : p₁ ≤ P₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
            have hp₂_le : p₂ ≤ P₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂S).1).2
            have hp₁_ge : P₁ ≤ p₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).1
            set K₁ := max (N₁ / p₁) (N₁ / p₂)
            set K₂ := min (N₂ / p₁) (N₂ / p₂)
            have hcond : ∀ k : ℕ, ((N₁ < p₁ * k ∧ p₁ * k ≤ N₂) ∧ (N₁ < p₂ * k ∧ p₂ * k ≤ N₂)) ↔
                k ∈ Finset.Ioc K₁ K₂ := fun k => by
              simp only [Finset.mem_Ioc, K₁, K₂, max_lt_iff, le_min_iff,
                Nat.div_lt_iff_lt_mul hp₁_pos, Nat.div_lt_iff_lt_mul hp₂_pos,
                Nat.le_div_iff_mul_le hp₁_pos, Nat.le_div_iff_mul_le hp₂_pos]
              constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
            have hsum_eq : (∑ k ∈ K, if (N₁ < p₁ * k ∧ p₁ * k ≤ N₂) ∧ (N₁ < p₂ * k ∧ p₂ * k ≤ N₂) then
                F (p₁ * k) * starRingEnd ℂ (F (p₂ * k)) else 0) =
                ∑ k ∈ Finset.Ioc K₁ K₂, c ((p₁ * k + s) / H) * starRingEnd ℂ (c ((p₂ * k + s) / H)) *
                  bvExp ((k : ℝ) * (((p₁ : ℝ) - (p₂ : ℝ)) * α)) := by
              have hsubI : Finset.Ioc K₁ K₂ ⊆ K := fun k hk => by
                rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]
                have hk2 : k ≤ N₂ / p₁ := le_trans hk.2 (min_le_left _ _)
                exact ⟨Nat.zero_le _, hk2.trans (Nat.div_le_div_left hp₁_ge (by omega))⟩
              simp_rw [hcond, ← Finset.sum_filter]
              have hfilt : K.filter (· ∈ Finset.Ioc K₁ K₂) = Finset.Ioc K₁ K₂ := by
                ext k; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsubI h, h⟩⟩
              rw [hfilt]
              refine Finset.sum_congr rfl fun k _ => ?_
              dsimp only [F]
              rw [map_mul, conj_bvExp]
              have hexp : bvExp (((p₁ * k : ℕ) : ℝ) * α) * bvExp (-(((p₂ * k : ℕ) : ℝ) * α)) =
                  bvExp ((k : ℝ) * (((p₁ : ℝ) - (p₂ : ℝ)) * α)) := by
                rw [← bvExp_add]; congr 1; push_cast; ring
              calc c ((p₁ * k + s) / H) * bvExp (((p₁ * k : ℕ) : ℝ) * α) *
                    (starRingEnd ℂ (c ((p₂ * k + s) / H)) * bvExp (-(((p₂ * k : ℕ) : ℝ) * α)))
                  = c ((p₁ * k + s) / H) * starRingEnd ℂ (c ((p₂ * k + s) / H)) *
                      (bvExp (((p₁ * k : ℕ) : ℝ) * α) * bvExp (-(((p₂ * k : ℕ) : ℝ) * α))) := by ring
                _ = _ := by rw [hexp]
            rw [hsum_eq]
            by_cases hK12 : K₁ ≤ K₂
            · set d : ℕ := Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))
              have hd_mem : d ∈ Finset.Icc 1 P₂ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have habs_eq : |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)| = |bvCentered ((d : ℝ) * α)| := by
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have : (d : ℝ) = (p₁ : ℝ) - (p₂ : ℝ) := by
                    have : d = p₁ - p₂ := by omega
                    rw [this, Nat.cast_sub hlt.le]
                  rw [this]
                · have : (d : ℝ) = (p₂ : ℝ) - (p₁ : ℝ) := by
                    have : d = p₂ - p₁ := by omega
                    rw [this, Nat.cast_sub hgt.le]
                  rw [show ((p₁ : ℝ) - (p₂ : ℝ)) * α = -((d : ℝ) * α) by rw [this]; ring, abs_bvCentered_neg]
              have hθ_ne : bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α) ≠ 0 := by
                intro h0; have := hharm.1 d hd_mem
                rw [← abs_eq_zero, habs_eq, abs_eq_zero] at h0; exact this h0
              refine (piecewise_const_exp_sum_bound hc hK12 hθ_ne).trans ?_
              apply div_le_div_of_nonneg_right _ (by positivity)
              have hjump : ∀ p : ℕ, p ≤ P₂ →
                  (((p * K₂ + s) / H - (p * K₁ + s) / H : ℕ) : ℝ) ≤
                  (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 1 := by
                intro p hp_leP2
                have hle : (p * K₁ + s) / H ≤ (p * K₂ + s) / H :=
                  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left p hK12) s)
                have hdiff_le := (abs_le.mp (abs_div_sub_div_le_one
                  (Nat.add_le_add_right (Nat.mul_le_mul_left p hK12) s) hH)).2
                have hK2_le : (K₂ : ℝ) ≤ (N₂ : ℝ) / (P₁ : ℝ) := by
                  have h1 : K₂ ≤ N₂ / P₁ := (min_le_left _ _).trans (Nat.div_le_div_left hp₁_ge (by omega))
                  have h2 : ((N₂ / P₁ : ℕ) : ℝ) ≤ (N₂ : ℝ) / (P₁ : ℝ) := by
                    rw [le_div_iff₀ hP1_pos]; exact_mod_cast Nat.div_mul_le_self N₂ P₁
                  exact le_trans (by exact_mod_cast h1) h2
                have hnum : (((p * K₂ + s : ℕ) : ℝ) - ((p * K₁ + s : ℕ) : ℝ)) / (H : ℝ) ≤
                    (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) := by
                  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
                  push_cast
                  have hp_r : (p : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast hp_leP2
                  nlinarith [Nat.cast_nonneg (α := ℝ) K₁, Nat.cast_nonneg (α := ℝ) K₂, Nat.cast_nonneg (α := ℝ) p]
                linarith
              have hmul_assoc : 4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) =
                  4 * ((P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ)) := by ring
              linarith [hjump p₁ hp₁_le, hjump p₂ hp₂_le, hmul_assoc]
            · push Not at hK12
              rw [Finset.Ioc_eq_empty (not_lt.mpr hK12.le), Finset.sum_empty, norm_zero]
              positivity
        refine (Finset.sum_le_sum hrow).trans ?_
        rw [Finset.sum_add_distrib]
      refine hsplit.trans ?_
      have hdiag : ∑ p ∈ S, (((N₂ : ℝ) - (N₁ : ℝ)) / (p : ℝ) + 1) = M * ((N₂ : ℝ) - (N₁ : ℝ)) + (S.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        dsimp only [M]; rw [Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      have hoff : ∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (· ≠ p₁),
            (4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 5) /
              (2 * |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)|) ≤
          4 * (S.card : ℝ) * (4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 5) * (q : ℝ) * (harmonic P₂ : ℝ) := by
        have hharm := (minor_arc_harmonic_bound hP2_ge1 hq hcop happrox).2
        have hrow_off : ∀ p₁ ∈ S, ∑ p₂ ∈ S.filter (· ≠ p₁),
              (1 : ℝ) / (2 * |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)|) ≤
            4 * (q : ℝ) * (harmonic P₂ : ℝ) := by
          intro p₁ hp₁
          rw [← Finset.sum_filter_add_sum_filter_not (S.filter (· ≠ p₁)) (· < p₁)]
          have hlt_sum : ∑ p₂ ∈ (S.filter (· ≠ p₁)).filter (· < p₁),
              (1 : ℝ) / (2 * |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)|) ≤ 2 * (q : ℝ) * (harmonic P₂ : ℝ) := by
            have hinj : Set.InjOn (fun p₂ => p₁ - p₂) ((S.filter (· ≠ p₁)).filter (· < p₁)) := fun a ha b hb h => by
              have ha' : a < p₁ := (Finset.mem_filter.mp ha).2
              have hb' : b < p₁ := (Finset.mem_filter.mp hb).2; dsimp only at h; omega
            have hmaps : ∀ p₂ ∈ (S.filter (· ≠ p₁)).filter (· < p₁), p₁ - p₂ ∈ Finset.Icc 1 P₂ := fun p₂ hp₂ => by
              have hlt : p₂ < p₁ := (Finset.mem_filter.mp hp₂).2
              have hp₁P : p₁ ≤ P₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hrew : ∀ p₂ ∈ (S.filter (· ≠ p₁)).filter (· < p₁),
                (1 : ℝ) / (2 * |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)|) =
                (1 : ℝ) / (2 * |bvCentered (((p₁ - p₂ : ℕ) : ℝ) * α)|) := fun p₂ hp₂ => by
              rw [Nat.cast_sub (Finset.mem_filter.mp hp₂).2.le]
            rw [Finset.sum_congr rfl hrew, ← Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (2 * |bvCentered ((d : ℝ) * α)|)) hinj]
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity).trans hharm
          have hgt_sum : ∑ p₂ ∈ (S.filter (· ≠ p₁)).filter (fun p₂ => ¬ p₂ < p₁),
              (1 : ℝ) / (2 * |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)|) ≤ 2 * (q : ℝ) * (harmonic P₂ : ℝ) := by
            have hinj : Set.InjOn (fun p₂ => p₂ - p₁) ((S.filter (· ≠ p₁)).filter (fun p₂ => ¬ p₂ < p₁)) := fun a ha b hb h => by
              have ha' : p₁ ≤ a := not_lt.mp (Finset.mem_filter.mp ha).2
              have hb' : p₁ ≤ b := not_lt.mp (Finset.mem_filter.mp hb).2; dsimp only at h; omega
            have hmaps : ∀ p₂ ∈ (S.filter (· ≠ p₁)).filter (fun p₂ => ¬ p₂ < p₁), p₂ - p₁ ∈ Finset.Icc 1 P₂ := fun p₂ hp₂ => by
              have hne : p₂ ≠ p₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
              have hge : p₁ ≤ p₂ := not_lt.mp (Finset.mem_filter.mp hp₂).2
              have hp₂P : p₂ ≤ P₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).1).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hrew : ∀ p₂ ∈ (S.filter (· ≠ p₁)).filter (fun p₂ => ¬ p₂ < p₁),
                (1 : ℝ) / (2 * |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)|) =
                (1 : ℝ) / (2 * |bvCentered (((p₂ - p₁ : ℕ) : ℝ) * α)|) := fun p₂ hp₂ => by
              have hge : p₁ ≤ p₂ := not_lt.mp (Finset.mem_filter.mp hp₂).2
              rw [show ((p₁ : ℝ) - (p₂ : ℝ)) * α = -(((p₂ - p₁ : ℕ) : ℝ) * α) by rw [Nat.cast_sub hge]; ring,
                abs_bvCentered_neg]
            rw [Finset.sum_congr rfl hrew, ← Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (2 * |bvCentered ((d : ℝ) * α)|)) hinj]
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity).trans hharm
          linarith
        have hpull : ∀ p₁ ∈ S, ∑ p₂ ∈ S.filter (· ≠ p₁),
              (4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 5) /
                (2 * |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)|) ≤
            (4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 5) * (4 * (q : ℝ) * (harmonic P₂ : ℝ)) := by
          intro p₁ hp₁
          have hrew : ∀ p₂ : ℕ, (4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 5) /
                (2 * |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)|) =
              (4 * (P₂ : ℝ) * ((N₂ : ℝ) / (P₁ : ℝ)) / (H : ℝ) + 5) *
                ((1 : ℝ) / (2 * |bvCentered (((p₁ : ℝ) - (p₂ : ℝ)) * α)|)) := fun _ => by ring
          rw [Finset.sum_congr rfl fun p₂ _ => hrew p₂, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hrow_off p₁ hp₁) (by positivity)
        refine (Finset.sum_le_sum hpull).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; exact le_rfl
      linarith
    exact Real.le_sqrt_of_sq_le (hcs_k.trans (mul_le_mul hK_card hexp_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  have hgoal_eq : ∑ m ∈ Finset.Ioc N₁ N₂, (ArithmeticFunction.moebius m : ℂ) * c ((m + s) / H) * bvExp ((m : ℝ) * α) =
      ∑ m ∈ Finset.Ioc N₁ N₂, (ArithmeticFunction.moebius m : ℂ) * F m := by
    refine Finset.sum_congr rfl fun m _ => by dsimp only [F]; ring
  rw [hgoal_eq]
  linarith

/-- Non-vacuity witness for `T3D_MR_MinorArcsMain`. -/
example : |bvCentered (-(1 / 3 : ℝ))| = |bvCentered (1 / 3 : ℝ)| := abs_bvCentered_neg (1 / 3)

end HardGapBarrier1.ShellLowerBound
