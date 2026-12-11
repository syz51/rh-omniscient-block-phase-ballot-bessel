/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import MicroWindow.SeamC.F141CoreDefs
import FormalMath.Zeta23.ChebyshevPart2
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Mertens Shell Variance & Prime-Reciprocal Bounds

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. `shell_inv_prime_sum_approx`: for `k ≥ 4`,
   `|(∑ p ∈ primeIoc (exp (exp k)) (exp (exp (k + 1))), 1 / p) - 1| ≤ 100 * exp (-k)`.
2. `sum_inv_prime_le_log_log_add`: for `exp 4 ≤ y`,
   `∑ p ∈ primeSet y, 1 / p ≤ log (log y) + 24`.
3. `sum_inv_sq_Ioc_le`: for `1 ≤ M`, `∑ n ∈ Finset.Ioc M N, 1 / n² ≤ 1 / M`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical Topology
open Real Finset
open MicroWindow.SeamC (primeSet primeIoc)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Telescoping & Proper-Prime-Power Tail Helpers -/

private lemma sum_Ico_sub_tel (f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ m ∈ Finset.Ico A B, (f (m + 1) - f m) = f B - f A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ j hj ih => rw [Finset.sum_Ico_succ_top hj, ih]; ring

/-- Elementary reciprocal-square tail bound: for `1 ≤ M`, `∑_{M < n ≤ N} 1 / n² ≤ 1 / M`. -/
theorem sum_inv_sq_Ioc_le {M N : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Ioc M N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  by_cases hMN : N ≤ M
  · have hemp : Finset.Ioc M N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · push Not at hMN
    have hterm : ∀ n ∈ Finset.Ioc M N,
        (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := fun n hn => by
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
      have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      rw [hnm1, show 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) by
        field_simp [hnp.ne', hnm1_pos.ne']; ring]
      exact one_div_le_one_div_of_le (mul_pos hnm1_pos hnp) (by nlinarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    have htel : ∀ K : ℕ, M ≤ K →
        ∑ n ∈ Finset.Ioc M K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 / (M : ℝ) - 1 / (K : ℝ) := by
      intro K hMK
      induction K, hMK using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hpart : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hpart, Finset.sum_insert (by simp), ih, show k + 1 - 1 = k by omega]; ring
    rw [htel N hMN.le]
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

private lemma sum_proper_primePow_Ioc_le {Y Z : ℝ} (hY : 4 ≤ Y) :
    ∑ n ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n),
      Λ n / ((n : ℝ) * Real.log (n : ℝ)) ≤ 6 / Real.sqrt Y := by
  set S := (Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n)
  have hY_pos : 0 < Y := by linarith
  have hrtY_ge2 : 2 ≤ Real.sqrt Y := by
    rw [Real.le_sqrt (by norm_num) hY_pos.le]; norm_num; linarith
  have hle_inv : ∑ n ∈ S, Λ n / ((n : ℝ) * Real.log (n : ℝ)) ≤ ∑ n ∈ S, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum fun n hn => by
      have hn_gt : 4 ≤ ⌊Y⌋₊ := Nat.le_floor hY
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
      have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) hlp) (Nat.cast_pos.mpr (by omega))]
      nlinarith [ArithmeticFunction.vonMangoldt_le_log (n := n),
        show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)]
  set R : ℕ := ⌊Real.sqrt Y⌋₊
  have hR_ge2 : 2 ≤ R := Nat.le_floor hrtY_ge2
  have hR_le : (R : ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg Y)
  have hrtY_le_2R : Real.sqrt Y ≤ 2 * (R : ℝ) := by
    have h1 : Real.sqrt Y < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
    linarith
  set M : ℕ := ⌊Z⌋₊ + 2
  let P_hi : Finset ℕ := (Finset.Ioc R M).filter Nat.Prime
  let P_lo : Finset ℕ := (Finset.Icc 2 R).filter Nat.Prime
  let B_hi : Finset (ℕ × ℕ) := P_hi ×ˢ Finset.Icc 2 M
  let B_lo : Finset (ℕ × ℕ) := (P_lo ×ˢ Finset.Icc 2 M).filter (fun pk => ⌊Y⌋₊ < pk.1 ^ pk.2)
  have hsub : S ⊆ (B_hi ∪ B_lo).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hIoc, hpp, hnp⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, k, hp, hk0, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by omega
      subst hk1; exact hnp (by simpa using hp)
    have hgt : ⌊Y⌋₊ < p ^ k := (Finset.mem_Ioc.mp hIoc).1
    have hle : p ^ k ≤ ⌊Z⌋₊ := (Finset.mem_Ioc.mp hIoc).2
    have hpk_M : p ^ k ≤ M := le_trans hle (Nat.le_add_right _ 2)
    have hp_le : p ≤ M := (Nat.le_self_pow (by omega) p).trans hpk_M
    have hk_le : k ≤ M :=
      ((Nat.le_of_lt (Nat.lt_two_pow_self (n := k))).trans (Nat.pow_le_pow_left hp.two_le k)).trans hpk_M
    refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_union.mpr ?_, rfl⟩
    by_cases hpR : R < p
    · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpR, hp_le⟩, hp⟩,
        Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩, hp⟩,
         Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, hgt⟩)
  have hsum_split : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤
      (∑ pk ∈ B_hi, (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2)) + ∑ pk ∈ B_lo, (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) := by
    have hstep1 : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤
        ∑ pk ∈ B_hi ∪ B_lo, (1 : ℝ) / (((pk.1 ^ pk.2 : ℕ) : ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (Finset.sum_image_le_of_nonneg (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (g := fun pk : ℕ × ℕ => pk.1 ^ pk.2)
          fun _ _ => by positivity)
    have hcast : ∀ s : Finset (ℕ × ℕ),
        ∑ pk ∈ s, (1 : ℝ) / (((pk.1 ^ pk.2 : ℕ) : ℝ)) = ∑ pk ∈ s, (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) :=
      fun s => Finset.sum_congr rfl fun _ _ => by push_cast; rfl
    rw [hcast] at hstep1
    have hu := Finset.sum_union_inter (s₁ := B_hi) (s₂ := B_lo) (f := fun pk : ℕ × ℕ => (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2))
    have hnn : 0 ≤ ∑ pk ∈ B_hi ∩ B_lo, (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hgeom_gen : ∀ {p k0 N : ℕ}, 2 ≤ p →
      ∑ k ∈ (Finset.Icc 2 N).filter (fun k => k0 ≤ k), (1 : ℝ) / ((p : ℝ) ^ k) ≤ 2 / ((p : ℝ) ^ k0) := by
    intro p k0 N hp2
    have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hsub_k : (Finset.Icc 2 N).filter (fun k => k0 ≤ k) ⊆ Finset.Icc k0 (max k0 N) := fun k hk => by
      have h1 := Finset.mem_filter.mp hk
      exact Finset.mem_Icc.mpr ⟨h1.2, (Finset.mem_Icc.mp h1.1).2.trans (le_max_right _ _)⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun _ _ _ => by positivity).trans ?_
    have hshift : ∑ k ∈ Finset.Icc k0 (max k0 N), (1 : ℝ) / ((p : ℝ) ^ k) =
        (1 / ((p : ℝ) ^ k0)) * ∑ j ∈ Finset.range (max k0 N - k0 + 1), ((p : ℝ)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - k0)
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ heq => by have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun j hj => ⟨k0 + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun k hk => by
          have := Finset.mem_Icc.mp hk
          rw [inv_pow, one_div, one_div, ← mul_inv, ← pow_add, show k0 + (k - k0) = k by omega])
    rw [hshift]
    have hgp : ∑ j ∈ Finset.range (max k0 N - k0 + 1), ((p : ℝ)⁻¹) ^ j ≤ 2 := by
      calc ∑ j ∈ Finset.range (max k0 N - k0 + 1), ((p : ℝ)⁻¹) ^ j
          ≤ ∑ j ∈ Finset.range (max k0 N - k0 + 1), ((1 / 2 : ℝ)) ^ j :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) hinv_le j
        _ = 2 - 2 * ((1 / 2 : ℝ)) ^ (max k0 N - k0 + 1) := by rw [geom_sum_eq (by norm_num)]; ring
        _ ≤ 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (max k0 N - k0 + 1)]
    calc (1 / ((p : ℝ) ^ k0)) * ∑ j ∈ Finset.range (max k0 N - k0 + 1), ((p : ℝ)⁻¹) ^ j
        ≤ (1 / ((p : ℝ) ^ k0)) * 2 := mul_le_mul_of_nonneg_left hgp (by positivity)
      _ = 2 / ((p : ℝ) ^ k0) := by ring
  have hBhi_le : ∑ pk ∈ B_hi, (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) ≤ 4 / Real.sqrt Y := by
    dsimp only [B_hi]; rw [Finset.sum_product]
    have hinner : ∀ p ∈ P_hi, ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((p : ℝ) ^ k) ≤ 2 * (1 / ((p : ℝ) ^ 2)) := fun p hp => by
      have hpr := (Finset.mem_filter.mp hp).2
      have h1 := hgeom_gen (k0 := 2) (N := M) hpr.two_le
      have hf : (Finset.Icc 2 M).filter (fun k => 2 ≤ k) = Finset.Icc 2 M := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hf, show 2 / ((p : ℝ) ^ 2) = 2 * (1 / ((p : ℝ) ^ 2)) by ring] at h1; exact h1
    calc ∑ p ∈ P_hi, ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((p : ℝ) ^ k)
        ≤ ∑ p ∈ P_hi, 2 * (1 / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hinner
      _ = 2 * ∑ p ∈ P_hi, (1 : ℝ) / ((p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ p ∈ Finset.Ioc R M, (1 : ℝ) / ((p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 2 * (1 / (R : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le (by omega)) (by norm_num)
      _ ≤ 4 / Real.sqrt Y := by
          rw [show 2 * (1 / (R : ℝ)) = 2 / (R : ℝ) by ring, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
          linarith
  have hBlo_le : ∑ pk ∈ B_lo, (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) ≤ 2 / Real.sqrt Y := by
    have hsplit_lo : ∑ pk ∈ B_lo, (1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) =
        ∑ p ∈ P_lo, ∑ k ∈ (Finset.Icc 2 M).filter (fun k => ⌊Y⌋₊ < p ^ k), (1 : ℝ) / ((p : ℝ) ^ k) := by
      dsimp only [B_lo]; rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_filter]
    rw [hsplit_lo]
    have hinner : ∀ p ∈ P_lo,
        ∑ k ∈ (Finset.Icc 2 M).filter (fun k => ⌊Y⌋₊ < p ^ k), (1 : ℝ) / ((p : ℝ) ^ k) ≤ 2 / Y := fun p hp => by
      have hpr := (Finset.mem_filter.mp hp).2
      by_cases hne : ((Finset.Icc 2 M).filter (fun k => ⌊Y⌋₊ < p ^ k)).Nonempty
      · set k0 : ℕ := ((Finset.Icc 2 M).filter (fun k => ⌊Y⌋₊ < p ^ k)).min' hne
        have hk0_mem := Finset.min'_mem _ hne
        have hk0_gt : Y < ((p : ℝ) ^ k0) := by
          have h1 : ⌊Y⌋₊ < p ^ k0 := (Finset.mem_filter.mp hk0_mem).2
          have h2 : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ ((p ^ k0 : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at h2; linarith [Nat.lt_floor_add_one Y]
        have hsub_k : (Finset.Icc 2 M).filter (fun k => ⌊Y⌋₊ < p ^ k) ⊆
            (Finset.Icc 2 M).filter (fun k => k0 ≤ k) := fun k hk =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, Finset.min'_le _ k hk⟩
        calc ∑ k ∈ (Finset.Icc 2 M).filter (fun k => ⌊Y⌋₊ < p ^ k), (1 : ℝ) / ((p : ℝ) ^ k)
            ≤ ∑ k ∈ (Finset.Icc 2 M).filter (fun k => k0 ≤ k), (1 : ℝ) / ((p : ℝ) ^ k) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun _ _ _ => by positivity
          _ ≤ 2 / ((p : ℝ) ^ k0) := hgeom_gen hpr.two_le
          _ ≤ 2 / Y := div_le_div_of_nonneg_left (by norm_num) hY_pos hk0_gt.le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    have hcard : (P_lo.card : ℝ) ≤ Real.sqrt Y := by
      have hc : P_lo.card ≤ R := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact (Nat.cast_le.mpr hc).trans hR_le
    calc ∑ p ∈ P_lo, ∑ k ∈ (Finset.Icc 2 M).filter (fun k => ⌊Y⌋₊ < p ^ k), (1 : ℝ) / ((p : ℝ) ^ k)
        ≤ ∑ _p ∈ P_lo, (2 / Y) := Finset.sum_le_sum hinner
      _ = (P_lo.card : ℝ) * (2 / Y) := by simp
      _ ≤ Real.sqrt Y * (2 / Y) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 / Real.sqrt Y := by
          have hsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY_pos.le
          field_simp [hY_pos.ne', (Real.sqrt_pos.mpr hY_pos).ne']; nlinarith only [hsq]
  have h6 : 4 / Real.sqrt Y + 2 / Real.sqrt Y = 6 / Real.sqrt Y := by ring
  linarith

private def mertensM (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊Real.exp (m : ℝ)⌋₊, Λ n / (n : ℝ)

private lemma mertensM_err (m : ℕ) : |mertensM m - (m : ℝ)| ≤ 6 := by
  unfold mertensM
  have h1 := Zeta23.Cheb.mertensFirst (x := Real.exp (m : ℝ)) (Real.one_le_exp (Nat.cast_nonneg m))
  rw [Real.log_exp] at h1
  have hlog4 : Real.log 4 + 4 ≤ 6 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_lt_d9]
  exact h1.trans hlog4

private lemma mertensM_diff_eq (m : ℕ) :
    mertensM (m + 1) - mertensM m =
      ∑ n ∈ Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊, Λ n / (n : ℝ) := by
  unfold mertensM
  have hfl : ⌊Real.exp (m : ℝ)⌋₊ ≤ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr (by push_cast; linarith))
  have hpart : Finset.Ioc 0 ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊ =
      Finset.Ioc 0 ⌊Real.exp (m : ℝ)⌋₊ ∪ Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊ := by
    ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ioc 0 ⌊Real.exp (m : ℝ)⌋₊)
      (Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊) :=
    Finset.disjoint_left.mpr fun n h1 h2 => by simp only [Finset.mem_Ioc] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]; ring

private lemma abel_sum_Ico_lower {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log ((B : ℝ) / (A : ℝ)) - 14 / (A : ℝ) ≤
      ∑ m ∈ Finset.Ico A B, (mertensM (m + 1) - mertensM m) / ((m : ℝ) + 1) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have habel : ∑ m ∈ Finset.Ico A B, (mertensM (m + 1) - mertensM m) / ((m : ℝ) + 1) =
      (mertensM B / (B : ℝ) - mertensM A / (A : ℝ)) +
      ∑ m ∈ Finset.Ico A B, mertensM m * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
    have htel := sum_Ico_sub_tel (fun m : ℕ => mertensM m / (m : ℝ)) hAB
    rw [← htel, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by push_cast; ring
  rw [habel]
  have h1 : ∀ m ∈ Finset.Ico A B,
      1 / ((m : ℝ) + 1) - 6 * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) ≤
        mertensM m * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := fun m hm => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hm).1; omega)
    have hdiff_nn : 0 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
      linarith [one_div_le_one_div_of_le hm_pos (show (m : ℝ) ≤ (m : ℝ) + 1 by linarith)]
    have hmul := mul_le_mul_of_nonneg_right (show (m : ℝ) - 6 ≤ mertensM m by linarith [(abs_le.mp (mertensM_err m)).1]) hdiff_nn
    have hsimp : (m : ℝ) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
      field_simp [hm_pos.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]; ring
    linarith
  have htel_inv : ∑ m ∈ Finset.Ico A B, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) = 1 / (A : ℝ) - 1 / (B : ℝ) := by
    have h := sum_Ico_sub_tel (fun m : ℕ => -(1 / (m : ℝ))) hAB
    convert h using 1
    · refine Finset.sum_congr rfl fun m _ => by push_cast; ring
    · ring
  have hlog_sum : Real.log ((B : ℝ) / (A : ℝ)) ≤ ∑ m ∈ Finset.Ico A B, (1 : ℝ) / (m : ℝ) := by
    rw [Real.log_div hB_pos.ne' hA_pos.ne', ← sum_Ico_sub_tel (fun m : ℕ => Real.log (m : ℝ)) hAB]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hm).1; omega)
    push_cast; rw [← Real.log_div (by positivity) hm_pos.ne']
    calc Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ ((m : ℝ) + 1) / (m : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
  have hsum_lo : ∑ m ∈ Finset.Ico A B, (1 : ℝ) / ((m : ℝ) + 1) =
      (∑ m ∈ Finset.Ico A B, (1 : ℝ) / (m : ℝ)) - (1 / (A : ℝ) - 1 / (B : ℝ)) := by
    rw [← htel_inv, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
  have hB_lo : 1 - 6 * (1 / (B : ℝ)) ≤ mertensM B / (B : ℝ) := by
    have := (abs_le.mp (mertensM_err B)).1
    rw [show 1 - 6 * (1 / (B : ℝ)) = ((B : ℝ) - 6) / (B : ℝ) by field_simp [hB_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hB_pos.le
  have hA_hi : mertensM A / (A : ℝ) ≤ 1 + 6 * (1 / (A : ℝ)) := by
    have := (abs_le.mp (mertensM_err A)).2
    rw [show 1 + 6 * (1 / (A : ℝ)) = ((A : ℝ) + 6) / (A : ℝ) by field_simp [hA_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hA_pos.le
  have hsum_ge := Finset.sum_le_sum h1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htel_inv, hsum_lo] at hsum_ge
  have hBA : 1 / (B : ℝ) ≤ 1 / (A : ℝ) := one_div_le_one_div_of_le hA_pos (Nat.cast_le.mpr hAB)
  have hB_inv_nn : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
  rw [show 14 / (A : ℝ) = 14 * (1 / (A : ℝ)) by ring]
  linarith

private lemma abel_sum_Ico_upper {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ m ∈ Finset.Ico A B, (mertensM (m + 1) - mertensM m) / (m : ℝ) ≤
      Real.log ((B : ℝ) / (A : ℝ)) + 15 / (A : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have habel : ∑ m ∈ Finset.Ico A B, (mertensM (m + 1) - mertensM m) / (m : ℝ) =
      (mertensM B / (B : ℝ) - mertensM A / (A : ℝ)) +
      ∑ m ∈ Finset.Ico A B, mertensM (m + 1) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
    have htel := sum_Ico_sub_tel (fun m : ℕ => mertensM m / (m : ℝ)) hAB
    rw [← htel, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by push_cast; ring
  rw [habel]
  have h1 : ∀ m ∈ Finset.Ico A B,
      mertensM (m + 1) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) ≤
        1 / (m : ℝ) + 6 * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := fun m hm => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hm).1; omega)
    have hdiff_nn : 0 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
      linarith [one_div_le_one_div_of_le hm_pos (show (m : ℝ) ≤ (m : ℝ) + 1 by linarith)]
    have hm_hi : mertensM (m + 1) ≤ ((m : ℝ) + 1) + 6 := by
      have := (abs_le.mp (mertensM_err (m + 1))).2; push_cast at this; linarith
    have hmul := mul_le_mul_of_nonneg_right hm_hi hdiff_nn
    have hsimp : ((m : ℝ) + 1) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) = 1 / (m : ℝ) := by
      field_simp [hm_pos.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]; ring
    linarith
  have htel_inv : ∑ m ∈ Finset.Ico A B, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) = 1 / (A : ℝ) - 1 / (B : ℝ) := by
    have h := sum_Ico_sub_tel (fun m : ℕ => -(1 / (m : ℝ))) hAB
    convert h using 1
    · refine Finset.sum_congr rfl fun m _ => by push_cast; ring
    · ring
  have hlog_sum : ∑ m ∈ Finset.Ico A B, (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log ((B : ℝ) / (A : ℝ)) := by
    rw [Real.log_div hB_pos.ne' hA_pos.ne', ← sum_Ico_sub_tel (fun m : ℕ => Real.log (m : ℝ)) hAB]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hm).1; omega)
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1) by positivity)
    rw [Real.log_div hm_pos.ne' (by positivity)] at h1
    have h2 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]; ring
    push_cast; linarith
  have hsum_hi : ∑ m ∈ Finset.Ico A B, (1 : ℝ) / (m : ℝ) =
      (∑ m ∈ Finset.Ico A B, (1 : ℝ) / ((m : ℝ) + 1)) + (1 / (A : ℝ) - 1 / (B : ℝ)) := by
    rw [← htel_inv, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
  have hB_hi : mertensM B / (B : ℝ) ≤ 1 + 6 * (1 / (B : ℝ)) := by
    have := (abs_le.mp (mertensM_err B)).2
    rw [show 1 + 6 * (1 / (B : ℝ)) = ((B : ℝ) + 6) / (B : ℝ) by field_simp [hB_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hB_pos.le
  have hA_lo : 1 - 6 * (1 / (A : ℝ)) ≤ mertensM A / (A : ℝ) := by
    have := (abs_le.mp (mertensM_err A)).1
    rw [show 1 - 6 * (1 / (A : ℝ)) = ((A : ℝ) - 6) / (A : ℝ) by field_simp [hA_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hA_pos.le
  have hsum_le := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel_inv, hsum_hi] at hsum_le
  have hBA : 1 / (B : ℝ) ≤ 1 / (A : ℝ) := one_div_le_one_div_of_le hA_pos (Nat.cast_le.mpr hAB)
  have hB_inv_nn : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
  rw [show 15 / (A : ℝ) = 15 * (1 / (A : ℝ)) by ring]
  linarith

private lemma sum_lam_div_log_Ioc_bounds {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ m ∈ Finset.Ico A B, (mertensM (m + 1) - mertensM m) / ((m : ℝ) + 1) ≤
      ∑ n ∈ Finset.Ioc ⌊Real.exp (A : ℝ)⌋₊ ⌊Real.exp (B : ℝ)⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ)) ∧
    ∑ n ∈ Finset.Ioc ⌊Real.exp (A : ℝ)⌋₊ ⌊Real.exp (B : ℝ)⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ)) ≤
      ∑ m ∈ Finset.Ico A B, (mertensM (m + 1) - mertensM m) / (m : ℝ) := by
  have hpart : Finset.Ioc ⌊Real.exp (A : ℝ)⌋₊ ⌊Real.exp (B : ℝ)⌋₊ =
      (Finset.Ico A B).biUnion (fun m => Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊) := by
    induction B, hAB using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hfl : ⌊Real.exp (A : ℝ)⌋₊ ≤ ⌊Real.exp (j : ℝ)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (Nat.cast_le.mpr hj))
      have hfl2 : ⌊Real.exp (j : ℝ)⌋₊ ≤ ⌊Real.exp ((j + 1 : ℕ) : ℝ)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by push_cast; linarith))
      have hIoc_u : Finset.Ioc ⌊Real.exp (A : ℝ)⌋₊ ⌊Real.exp ((j + 1 : ℕ) : ℝ)⌋₊ =
          Finset.Ioc ⌊Real.exp (A : ℝ)⌋₊ ⌊Real.exp (j : ℝ)⌋₊ ∪
            Finset.Ioc ⌊Real.exp (j : ℝ)⌋₊ ⌊Real.exp ((j + 1 : ℕ) : ℝ)⌋₊ := by
        ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      rw [hIoc_u, ih, show Finset.Ico A (j + 1) = insert j (Finset.Ico A j) by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.biUnion_insert, Finset.union_comm]
  have hdisj : Set.PairwiseDisjoint (Finset.Ico A B : Set ℕ)
      (fun m => Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊) := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfl : ⌊Real.exp ((m₁ + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊Real.exp (m₂ : ℝ)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hlt))
      omega
    · have hfl : ⌊Real.exp ((m₂ + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊Real.exp (m₁ : ℝ)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hgt))
      omega
  rw [hpart, Finset.sum_biUnion hdisj]
  constructor <;> refine Finset.sum_le_sum fun m hm => ?_
  · rw [mertensM_diff_eq m, Finset.sum_div]
    refine Finset.sum_le_sum fun n hn => ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
    have hfl2 : 2 ≤ ⌊Real.exp (m : ℝ)⌋₊ := Nat.le_floor ((by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by exact_mod_cast hm1)))
    have hn_gt := (Finset.mem_Ioc.mp hn).1
    have hn_le := (Finset.mem_Ioc.mp hn).2
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_le : Real.log (n : ℝ) ≤ (m : ℝ) + 1 := by
      have h1 : (n : ℝ) ≤ Real.exp ((m + 1 : ℕ) : ℝ) := (Nat.cast_le.mpr hn_le).trans (Nat.floor_le (Real.exp_pos _).le)
      have h2 := Real.log_le_log hnp h1; rw [Real.log_exp] at h2; push_cast at h2; exact h2
    rw [div_div]
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (mul_pos hnp hlp)
      (mul_le_mul_of_nonneg_left hlog_le hnp.le)
  · rw [mertensM_diff_eq m, Finset.sum_div]
    refine Finset.sum_le_sum fun n hn => ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
    have hfl2 : 2 ≤ ⌊Real.exp (m : ℝ)⌋₊ := Nat.le_floor ((by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by exact_mod_cast hm1)))
    have hn_gt := (Finset.mem_Ioc.mp hn).1
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge : (m : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp (m : ℝ) < (n : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Real.exp (m : ℝ))
        have hle : ((⌊Real.exp (m : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt
        push_cast at hle; linarith
      have h2 := Real.log_le_log (Real.exp_pos _) h1.le; rwa [Real.log_exp] at h2
    rw [div_div]
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (mul_pos hnp hm_pos)
      (mul_le_mul_of_nonneg_left hlog_ge hnp.le)

/-! ## 3. Headline Mertens Shell Variance & Prime-Reciprocal Upper Bound -/

/-- **Mertens Shell Variance (`shell_inv_prime_sum_approx`):**
For every `k ≥ 4`, the doubly-exponential prime shell `primeIoc (exp (exp k)) (exp (exp (k + 1)))`
satisfies `|(∑ p ∈ shell, 1 / p) - 1| ≤ 100 * exp (-k)`. -/
theorem shell_inv_prime_sum_approx {k : ℕ} (hk : 4 ≤ k) :
    |(∑ p ∈ primeIoc (Real.exp (Real.exp (k : ℝ))) (Real.exp (Real.exp ((k + 1 : ℕ) : ℝ))),
        (1 : ℝ) / (p : ℝ)) - 1| ≤ 100 * Real.exp (-(k : ℝ)) := by
  have hek_ge50 : 50 ≤ Real.exp (k : ℝ) := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (50 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hk)
  set A : ℕ := ⌊Real.exp (k : ℝ)⌋₊
  set B : ℕ := ⌊Real.exp ((k + 1 : ℕ) : ℝ)⌋₊
  have hA_ge50 : 50 ≤ A := Nat.le_floor hek_ge50
  have hA_le : (A : ℝ) ≤ Real.exp (k : ℝ) := Nat.floor_le (Real.exp_pos _).le
  have hek_lt : Real.exp (k : ℝ) < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  have hB_le : (B : ℝ) ≤ Real.exp ((k + 1 : ℕ) : ℝ) := Nat.floor_le (Real.exp_pos _).le
  have hek1_lt : Real.exp ((k + 1 : ℕ) : ℝ) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hAB : A + 1 ≤ B := by
    have h1 : Real.exp (k : ℝ) + 2 ≤ Real.exp ((k + 1 : ℕ) : ℝ) := by
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    have hlt : A < B := by exact_mod_cast (by linarith : (A : ℝ) < (B : ℝ))
    omega
  set Y : ℝ := Real.exp (Real.exp (k : ℝ))
  set Z : ℝ := Real.exp (Real.exp ((k + 1 : ℕ) : ℝ))
  have hY_ge4 : 4 ≤ Y := (by linarith [Real.add_one_le_exp (50 : ℝ)] : (4 : ℝ) ≤ Real.exp 50).trans
    (Real.exp_le_exp.mpr hek_ge50)
  have hprim_vs_lam :
      (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ))) - 6 / Real.sqrt Y ≤
        ∑ p ∈ primeIoc Y Z, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ primeIoc Y Z, (1 : ℝ) / (p : ℝ) ≤
        ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ)) := by
    set S := Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊
    have hsplit : ∑ n ∈ S, Λ n / ((n : ℝ) * Real.log (n : ℝ)) =
        (∑ p ∈ primeIoc Y Z, (1 : ℝ) / (p : ℝ)) +
        ∑ n ∈ S.filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n), Λ n / ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S Nat.Prime]
      congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]; field_simp [hlp]
      · rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun n => ¬Nat.Prime n)) IsPrimePow]
        have h0 : ∑ n ∈ (S.filter (fun n => ¬Nat.Prime n)).filter (fun n => ¬IsPrimePow n),
            Λ n / ((n : ℝ) * Real.log (n : ℝ)) = 0 :=
          Finset.sum_eq_zero fun n hn => by
            simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2]
        rw [h0, add_zero]
        refine Finset.sum_congr (by ext n; simp only [Finset.mem_filter]; tauto) fun _ _ => rfl
    have hpp_nn : 0 ≤ ∑ n ∈ S.filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n), Λ n / ((n : ℝ) * Real.log (n : ℝ)) :=
      Finset.sum_nonneg fun n hn => by
        have hn2 : 2 ≤ n := (Finset.mem_filter.mp hn).2.1.two_le
        have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (Nat.cast_nonneg _) hlp.le)
    have hpp_le := sum_proper_primePow_Ioc_le (Z := Z) hY_ge4
    constructor <;> linarith
  have hsub_lo : Finset.Ioc ⌊Real.exp ((A + 1 : ℕ) : ℝ)⌋₊ ⌊Real.exp (B : ℝ)⌋₊ ⊆ Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊ :=
    Finset.Ioc_subset_Ioc (Nat.floor_mono (Real.exp_le_exp.mpr (by push_cast; linarith)))
      (Nat.floor_mono (Real.exp_le_exp.mpr hB_le))
  have hsub_hi : Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊ ⊆ Finset.Ioc ⌊Real.exp (A : ℝ)⌋₊ ⌊Real.exp ((B + 1 : ℕ) : ℝ)⌋₊ :=
    Finset.Ioc_subset_Ioc (Nat.floor_mono (Real.exp_le_exp.mpr hA_le))
      (Nat.floor_mono (Real.exp_le_exp.mpr (by push_cast at hek1_lt ⊢; linarith)))
  have hterm_nn : ∀ n ∈ Finset.Ioc ⌊Real.exp (A : ℝ)⌋₊ ⌊Real.exp ((B + 1 : ℕ) : ℝ)⌋₊,
      0 ≤ Λ n / ((n : ℝ) * Real.log (n : ℝ)) := fun n hn => by
    have hfl2 : 2 ≤ ⌊Real.exp (A : ℝ)⌋₊ := Nat.le_floor ((by linarith [Real.add_one_le_exp (50 : ℝ)] : (2 : ℝ) ≤ Real.exp 50).trans
      (Real.exp_le_exp.mpr (by exact_mod_cast hA_ge50)))
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
  have hlo1 := (sum_lam_div_log_Ioc_bounds (A := A + 1) (B := B) (by omega) hAB).1
  have hlo2 := abel_sum_Ico_lower (A := A + 1) (B := B) (by omega) hAB
  have hhi1 := (sum_lam_div_log_Ioc_bounds (A := A) (B := B + 1) (by omega) (by omega)).2
  have hhi2 := abel_sum_Ico_upper (A := A) (B := B + 1) (by omega) (by omega)
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_div_A : 1 / (A : ℝ) ≤ 2 * Real.exp (-(k : ℝ)) := by
    rw [Real.exp_neg, show 2 * (Real.exp (k : ℝ))⁻¹ = 2 / Real.exp (k : ℝ) by ring,
      div_le_div_iff₀ hA_pos (Real.exp_pos _)]
    linarith
  have hrtY_inv : 6 / Real.sqrt Y ≤ 6 / (A : ℝ) := by
    refine div_le_div_of_nonneg_left (by norm_num) hA_pos ?_
    have h1 : (A : ℝ) ^ 2 ≤ Y := by
      have h3 : (Real.exp (k : ℝ)) ^ 2 ≤ Real.exp (Real.exp (k : ℝ)) := by
        have hx : 2 * (k : ℝ) ≤ Real.exp (k : ℝ) := by
          have := Real.add_one_le_exp ((k : ℝ) / 2)
          have hsq : Real.exp (k : ℝ) = (Real.exp ((k : ℝ) / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
          have hge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith [Real.exp_pos ((k : ℝ) / 2)]
        calc (Real.exp (k : ℝ)) ^ 2 = Real.exp (2 * (k : ℝ)) := by rw [← Real.exp_nat_mul]; simp
          _ ≤ Real.exp (Real.exp (k : ℝ)) := Real.exp_le_exp.mpr hx
      nlinarith
    exact (Real.le_sqrt hA_pos.le (by linarith)).mpr h1
  have hlog_lo : 1 - 3 / (A : ℝ) ≤ Real.log ((B : ℝ) / (((A + 1 : ℕ) : ℝ))) := by
    have hrat : Real.exp 1 * (1 - 2 / (A : ℝ)) ≤ (B : ℝ) / (((A + 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hek1 : Real.exp ((k + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (k : ℝ) := by
        rw [show ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) by push_cast; ring, Real.exp_add]
      have h1 : Real.exp 1 * (1 - 2 / (A : ℝ)) * (((A + 1 : ℕ) : ℝ)) =
          Real.exp 1 * ((A : ℝ) - 1 - 2 / (A : ℝ)) := by
        push_cast; field_simp [hA_pos.ne']; ring
      rw [h1]
      have h2 : (A : ℝ) - 1 - 2 / (A : ℝ) ≤ Real.exp (k : ℝ) - 1 := by
        have : (0 : ℝ) < 2 / (A : ℝ) := by positivity
        linarith
      nlinarith [Real.exp_one_gt_d9]
    have hpos_f : 0 < 1 - 2 / (A : ℝ) := by
      have hA50 : (50 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge50
      have : 2 / (A : ℝ) ≤ 2 / 50 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA50
      linarith
    have hlog1 := Real.log_le_log (mul_pos (Real.exp_pos 1) hpos_f) hrat
    rw [Real.log_mul (Real.exp_pos 1).ne' hpos_f.ne', Real.log_exp] at hlog1
    have hlog_inv : -(3 / (A : ℝ)) ≤ Real.log (1 - 2 / (A : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos_f)
      rw [Real.log_inv] at h1
      have h2 : (1 - 2 / (A : ℝ))⁻¹ - 1 ≤ 3 / (A : ℝ) := by
        have hA50 : (50 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge50
        have hmul_ge : 1 ≤ (1 - 2 / (A : ℝ)) * (1 + 3 / (A : ℝ)) := by
          have hprod : (1 - 2 / (A : ℝ)) * (1 + 3 / (A : ℝ)) = 1 + (A : ℝ)⁻¹ - 6 * (A : ℝ)⁻¹ ^ 2 := by ring
          rw [hprod]
          have hinv_le : (A : ℝ)⁻¹ ≤ 1 / 50 := by rw [inv_le_comm₀ hA_pos (by norm_num)]; linarith
          nlinarith [inv_pos.mpr hA_pos]
        have h4 : (1 - 2 / (A : ℝ))⁻¹ ≤ 1 + 3 / (A : ℝ) := (inv_le_iff_one_le_mul₀ hpos_f).mpr (hmul_ge.trans_eq (mul_comm _ _))
        linarith
      linarith
    linarith
  have hlog_hi : Real.log ((((B + 1 : ℕ) : ℝ)) / (A : ℝ)) ≤ 1 + 3 / (A : ℝ) := by
    have hrat : (((B + 1 : ℕ) : ℝ)) / (A : ℝ) ≤ Real.exp 1 * (1 + 3 / (A : ℝ)) := by
      rw [div_le_iff₀ hA_pos]
      have hek1 : Real.exp ((k + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (k : ℝ) := by
        rw [show ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) by push_cast; ring, Real.exp_add]
      have h1 : Real.exp 1 * (1 + 3 / (A : ℝ)) * (A : ℝ) = Real.exp 1 * ((A : ℝ) + 3) := by
        field_simp [hA_pos.ne']
      rw [h1]; push_cast
      nlinarith [Real.exp_one_gt_d9]
    have hlog1 := Real.log_le_log (by positivity) hrat
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at hlog1
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 3 / (A : ℝ) by positivity)]
  have hlo_all : 1 - 25 / (A : ℝ) ≤ ∑ p ∈ primeIoc Y Z, (1 : ℝ) / (p : ℝ) := by
    have hsum_mono : ∑ n ∈ Finset.Ioc ⌊Real.exp ((A + 1 : ℕ) : ℝ)⌋₊ ⌊Real.exp (B : ℝ)⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ)) ≤
        ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_lo fun n hn _ => hterm_nn n (hsub_hi hn)
    have hA1 : 14 / (((A + 1 : ℕ) : ℝ)) ≤ 14 / (A : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hA_pos (by push_cast; linarith)
    have hadd25 : 3 / (A : ℝ) + 14 / (A : ℝ) + 6 / (A : ℝ) ≤ 25 / (A : ℝ) := by
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hA_pos.le
    linarith [hprim_vs_lam.1, hsum_mono, hlo1, hlo2, hlog_lo, hrtY_inv, hA1, hadd25]
  have hhi_all : ∑ p ∈ primeIoc Y Z, (1 : ℝ) / (p : ℝ) ≤ 1 + 25 / (A : ℝ) := by
    have hsum_mono : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ)) ≤
        ∑ n ∈ Finset.Ioc ⌊Real.exp (A : ℝ)⌋₊ ⌊Real.exp ((B + 1 : ℕ) : ℝ)⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun n hn _ => hterm_nn n hn
    have hadd25 : 3 / (A : ℝ) + 15 / (A : ℝ) ≤ 25 / (A : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hA_pos.le
    linarith [hprim_vs_lam.2, hsum_mono, hhi1, hhi2, hlog_hi, hadd25]
  rw [abs_le]
  have h50 : 25 / (A : ℝ) ≤ 100 * Real.exp (-(k : ℝ)) := by
    calc 25 / (A : ℝ) = 25 * (1 / (A : ℝ)) := by ring
      _ ≤ 25 * (2 * Real.exp (-(k : ℝ))) := mul_le_mul_of_nonneg_left h1_div_A (by norm_num)
      _ ≤ 100 * Real.exp (-(k : ℝ)) := by linarith [Real.exp_pos (-(k : ℝ))]
  constructor <;> linarith

/-- **Mertens Prime-Reciprocal Upper Bound (`sum_inv_prime_le_log_log_add`):**
For every `y ≥ exp 4`, `∑ p ∈ primeSet y, 1 / p ≤ log (log y) + 24`. -/
theorem sum_inv_prime_le_log_log_add {y : ℝ} (hy : Real.exp 4 ≤ y) :
    ∑ p ∈ primeSet y, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log y) + 24 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) hy
  have hly_ge4 : 4 ≤ Real.log y := by rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hy
  set B : ℕ := ⌊Real.log y⌋₊ + 1
  have hB_ge4 : 4 ≤ B := by have : 4 ≤ ⌊Real.log y⌋₊ := Nat.le_floor (by norm_cast); omega
  have hly_ltB : Real.log y < (B : ℝ) := by push_cast [B]; exact Nat.lt_floor_add_one _
  have hB_le : (B : ℝ) ≤ 2 * Real.log y := by
    have h1 : (⌊Real.log y⌋₊ : ℝ) ≤ Real.log y := Nat.floor_le (by linarith)
    push_cast [B]; linarith
  have hy_le : y ≤ Real.exp (B : ℝ) := by
    rw [← Real.exp_log hy_pos]; exact Real.exp_le_exp.mpr hly_ltB.le
  set S1 : Finset ℕ := primeSet (Real.exp 1)
  set S2 : Finset ℕ := (Finset.Ioc ⌊Real.exp (1 : ℝ)⌋₊ ⌊Real.exp (B : ℝ)⌋₊).filter Nat.Prime
  have hsplit : primeSet y ⊆ S1 ∪ S2 := by
    intro p hp
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
    have hp_le : p ≤ ⌊Real.exp (B : ℝ)⌋₊ := (Finset.mem_Icc.mp hIcc).2.trans (Nat.floor_mono hy_le)
    by_cases h1 : p ≤ ⌊Real.exp 1⌋₊
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, h1⟩, hpr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hp_le⟩, hpr⟩)
  have hsmall : ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ≤ 1 := by
    have hfl : ⌊Real.exp 1⌋₊ = 2 := (Nat.floor_eq_iff (Real.exp_pos 1).le).mpr
      ⟨by push_cast; linarith [Real.exp_one_gt_d9], by push_cast; linarith [Real.exp_one_lt_d9]⟩
    have heq : S1 = {2} := by
      dsimp only [S1]; unfold primeSet; rw [hfl]; ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => by omega, fun h => by subst h; exact ⟨⟨le_rfl, le_rfl⟩, Nat.prime_two⟩⟩
    rw [heq]; norm_num
  have htail : ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ≤ Real.log (B : ℝ) + 15 := by
    have hlam : ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ≤
        ∑ n ∈ Finset.Ioc ⌊Real.exp ((1 : ℕ) : ℝ)⌋₊ ⌊Real.exp (B : ℝ)⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ)) := by
      have heq : ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) =
          ∑ p ∈ (Finset.Ioc ⌊Real.exp ((1 : ℕ) : ℝ)⌋₊ ⌊Real.exp (B : ℝ)⌋₊).filter Nat.Prime,
            Λ p / ((p : ℝ) * Real.log (p : ℝ)) := by
        refine Finset.sum_congr (by dsimp only [S2]; simp) fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]; field_simp [hlp]
      rw [heq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_
      have hfl2 : 2 ≤ ⌊Real.exp ((1 : ℕ) : ℝ)⌋₊ := Nat.le_floor (by push_cast; linarith [Real.exp_one_gt_d9])
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
    have h1 := (sum_lam_div_log_Ioc_bounds (A := 1) (B := B) le_rfl (by omega)).2
    have h2 := abel_sum_Ico_upper (A := 1) (B := B) le_rfl (by omega)
    simp only [Nat.cast_one, div_one] at h2
    linarith
  have hlogB : Real.log (B : ℝ) ≤ Real.log (Real.log y) + 1 := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hB_le
    rw [Real.log_mul two_ne_zero (by linarith)] at h1
    linarith [Real.log_two_lt_d9]
  have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
  have hnn : 0 ≤ ∑ p ∈ S1 ∩ S2, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ p ∈ primeSet y, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ S1 ∪ S2, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => by positivity
    _ ≤ (∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) := by linarith
    _ ≤ Real.log (Real.log y) + 24 := by linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `MertensShellBounds`: exercises `shell_inv_prime_sum_approx`
at `k = 4`, `sum_inv_prime_le_log_log_add` at `y = exp 4`, and `sum_inv_sq_Ioc_le` at `M = 2, N = 5`. -/
example :
    |(∑ p ∈ primeIoc (Real.exp (Real.exp (4 : ℝ))) (Real.exp (Real.exp ((5 : ℕ) : ℝ))),
        (1 : ℝ) / (p : ℝ)) - 1| ≤ 100 * Real.exp (-(4 : ℝ)) ∧
    ∑ p ∈ primeSet (Real.exp 4), (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (Real.exp 4)) + 24 ∧
    ∑ n ∈ Finset.Ioc (2 : ℕ) 5, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (2 : ℝ) :=
  ⟨shell_inv_prime_sum_approx (k := 4) le_rfl,
   sum_inv_prime_le_log_log_add le_rfl,
   sum_inv_sq_Ioc_le (M := 2) (N := 5) (by omega)⟩

end BallotBessel.OmniSqrt2
