/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.VMVTDefs
import BallotBessel.NonPretentious.KaratsubaVMVT
import BallotBessel.NonPretentious.ExpSumHelpers
import BallotBessel.NonPretentious.BilinearWeyl

set_option autoImplicit false

/-!
# Korobov–Vinogradov Shifted Exponential-Sum Bound (`KorobovExpSum`)

Pure-Mathlib proof of the Korobov–Vinogradov exponential-sum bound from Karatsuba's VMVT
(`KaratsubaVMVT.vmvt_karatsuba_8k`) and bilinear Weyl shifting (`BilinearWeyl.bilinear_weyl_bound_from_vmvt`):
for all `1 ≤ M`, `1 ≤ N ≤ M`, `|t| ≥ 4`, `0 ≤ θ < 1`, and `(M : ℝ) ≤ 4 * |t|`:
`‖∑ n ∈ Ioc M (M + N), ((n + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤`
`Real.exp 80 * (M : ℝ) * Real.exp (-(1 / 10 ^ 8 : ℝ) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2)`.
-/

namespace BallotBessel.NonPretentious

open Complex Real Finset

/-- Polynomial bilinear bound from `bilinear_weyl_bound_from_vmvt` + `vmvt_karatsuba_8k` +
`good_index_geom_factor_le`. -/
private lemma korobov_poly_bilinear_le {M X k : ℕ} {t n_θ α : ℝ}
    (hM : 1 ≤ M) (hlogM : 2000 ≤ Real.log (M : ℝ)) (hα_def : α = Real.log |t| / Real.log (M : ℝ))
    (hα_ge : 1 / 2 ≤ α) (ht_pos : 0 < |t|)
    (hn_lo : (M : ℝ) ≤ n_θ) (hn_hi : n_θ ≤ 4 * (M : ℝ))
    (hX1 : 1 ≤ X) (hX_lo : (1 / 8 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) ≤ (X : ℝ))
    (hX_hi : (X : ℝ) ≤ (1 / 4 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ))
    (hk2 : 2 ≤ k) (hk_gt : 6 * α + 3 < (k : ℝ)) (hk_le : (k : ℝ) ≤ 14 * α) :
    let α_vec : Fin k → ℝ := fun j =>
      (-1 : ℝ) ^ (j : ℕ) * (-(t / (2 * Real.pi * ((j : ℕ) + 1 : ℝ) * n_θ ^ ((j : ℕ) + 1))))
    ‖∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X,
        eReal (∑ j : Fin k, α_vec j * ((x * y : ℕ) : ℝ) ^ ((j : ℕ) + 1))‖ ≤
      999 * (X : ℝ) ^ 2 * (M : ℝ) ^ (-(1 / ((10 : ℝ) ^ 8 * α ^ 2))) := by
  intro α_vec
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hα_pos : 0 < α := by linarith only [hα_ge]
  set s : ℕ := 9 * k ^ 2
  have hs1 : 1 ≤ s := by dsimp only [s]; nlinarith only [hk2]
  set B_poly : ℂ := ∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X,
    eReal (∑ j : Fin k, α_vec j * ((x * y : ℕ) : ℝ) ^ ((j : ℕ) + 1))
  set E_kv : ℝ := (M : ℝ) ^ (-(1 / ((10 : ℝ) ^ 8 * α ^ 2)))
  have hweyl := bilinear_weyl_bound_from_vmvt (s := s) (k := k) (X := X) hs1 hX1 α_vec
  have hJ2 : (vmvtCount s k X : ℝ) ^ 2 ≤
      ((2 * (k : ℝ)) ^ (360 * k ^ 3)) ^ 2 *
        (X : ℝ) ^ ((36 * (k : ℝ) ^ 2) - ((k * (k + 1) : ℕ) : ℝ) + (k : ℝ) ^ 2 / 1024) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (vmvt_karatsuba_8k hk2 hX1) 2
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le] at hsq
    have hexp : (18 * (k : ℝ) ^ 2 - ((k * (k + 1) : ℕ) : ℝ) / 2 + (k : ℝ) ^ 2 / 2048) * (2 : ℕ) =
        36 * (k : ℝ) ^ 2 - ((k * (k + 1) : ℕ) : ℝ) + (k : ℝ) ^ 2 / 1024 := by push_cast; ring
    simpa only [hexp] using hsq
  let G : Finset (Fin k) := Finset.univ.filter fun j =>
    Nat.ceil ((3 / 2 : ℝ) * α) ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ Nat.floor ((7 / 2 : ℝ) * α)
  have hG_card : α ≤ (G.card : ℝ) := by
    have hhi_le_k : Nat.floor ((7 / 2 : ℝ) * α) ≤ k := by
      have h1 : (Nat.floor ((7 / 2 : ℝ) * α) : ℝ) ≤ (7 / 2 : ℝ) * α := Nat.floor_le (by positivity)
      exact_mod_cast (by linarith only [h1, hk_gt, hα_pos] : (Nat.floor ((7 / 2 : ℝ) * α) : ℝ) ≤ (k : ℝ))
    have hlo_pos : 1 ≤ Nat.ceil ((3 / 2 : ℝ) * α) :=
      Nat.one_le_iff_ne_zero.mpr (fun h0 => by
        have h := Nat.le_ceil ((3 / 2 : ℝ) * α); rw [h0] at h; simp at h; linarith only [h, hα_pos])
    have hcard_eq : G.card = (Finset.Icc (Nat.ceil ((3 / 2 : ℝ) * α)) (Nat.floor ((7 / 2 : ℝ) * α))).card := by
      refine Finset.card_bij (fun j _ => (j : ℕ) + 1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
      · intro a _ b _ h; exact Fin.ext (by omega)
      · intro r hr
        have hI := Finset.mem_Icc.mp hr
        have hr1 : 1 ≤ r := hlo_pos.trans hI.1
        have hrk : r ≤ k := hI.2.trans hhi_le_k
        exact ⟨⟨r - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
    rw [hcard_eq, Nat.card_Icc]
    by_cases hα1 : 1 ≤ α
    · have hceil : (Nat.ceil ((3 / 2 : ℝ) * α) : ℝ) < (3 / 2 : ℝ) * α + 1 := Nat.ceil_lt_add_one (by positivity)
      have hfl : (7 / 2 : ℝ) * α - 1 < (Nat.floor ((7 / 2 : ℝ) * α) : ℝ) := by
        linarith only [Nat.lt_floor_add_one ((7 / 2 : ℝ) * α)]
      have hle : Nat.ceil ((3 / 2 : ℝ) * α) ≤ Nat.floor ((7 / 2 : ℝ) * α) + 1 := by
        have h : (Nat.ceil ((3 / 2 : ℝ) * α) : ℝ) < (Nat.floor ((7 / 2 : ℝ) * α) : ℝ) + 1 := by
          linarith only [hceil, hfl, hα1]
        have hN : Nat.ceil ((3 / 2 : ℝ) * α) < Nat.floor ((7 / 2 : ℝ) * α) + 1 := by exact_mod_cast h
        omega
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]; linarith only [hceil, hfl, hα1]
    · have hne : Nat.ceil ((3 / 2 : ℝ) * α) ≤ Nat.floor ((7 / 2 : ℝ) * α) := by
        by_cases h23 : α ≤ 2 / 3
        · have h1 : Nat.ceil ((3 / 2 : ℝ) * α) ≤ 1 := Nat.ceil_le.mpr (by linarith only [h23])
          have h2 : 1 ≤ Nat.floor ((7 / 2 : ℝ) * α) := Nat.le_floor (by linarith only [hα_ge])
          omega
        · have h1 : Nat.ceil ((3 / 2 : ℝ) * α) ≤ 2 := Nat.ceil_le.mpr (by linarith only [hα1])
          have h2 : 2 ≤ Nat.floor ((7 / 2 : ℝ) * α) := Nat.le_floor (by linarith only [h23])
          omega
      have h1 : (1 : ℝ) ≤ ((Nat.floor ((7 / 2 : ℝ) * α) + 1 - Nat.ceil ((3 / 2 : ℝ) * α) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Nat.floor ((7 / 2 : ℝ) * α) + 1 - Nat.ceil ((3 / 2 : ℝ) * α))
      linarith only [h1, hα1]
  have hprod_le : ∏ j : Fin k, ∑ m ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
        geomBound (s * X ^ ((j : ℕ) + 1)) (α_vec j * (m : ℝ)) ≤
      (9 * (s : ℝ) ^ 2) ^ k * (M : ℝ) ^ (-(α ^ 2 / 4)) * (X : ℝ) ^ (k * (k + 1)) := by
    have hpt : ∀ j : Fin k,
        ∑ m ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
          geomBound (s * X ^ ((j : ℕ) + 1)) (α_vec j * (m : ℝ)) ≤
        (if j ∈ G then (M : ℝ) ^ (-α / 4) else 9 * (s : ℝ) ^ 2) * (X : ℝ) ^ (2 * ((j : ℕ) + 1)) := by
      intro j
      split_ifs with hjG
      · have hmem := (Finset.mem_filter.mp hjG).2
        have hr_lo : (3 / 2 : ℝ) * α ≤ (((j : ℕ) + 1 : ℕ) : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hmem.1)
        have hr_hi : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (7 / 2 : ℝ) * α :=
          (by exact_mod_cast hmem.2 : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (Nat.floor ((7 / 2 : ℝ) * α) : ℝ)).trans
            (Nat.floor_le (by positivity))
        have hgood := good_index_geom_factor_le hM hlogM hα_def hα_ge ht_pos hn_lo hn_hi
          hX_lo hX1 hk_le rfl hr_lo hr_hi (Nat.succ_pos _) j.isLt
        simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, α_vec] using hgood
      · set U : ℕ := s * X ^ ((j : ℕ) + 1)
        have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Nat.mul_pos hs1 (pow_pos (by omega) _))
        calc ∑ m ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), geomBound U (α_vec j * (m : ℝ))
            ≤ ∑ _m ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), (2 * (U : ℝ) + 1) :=
              Finset.sum_le_sum fun _ _ => geomBound_le_triv U _
          _ = ((Finset.Icc (-(U : ℤ)) (U : ℤ)).card : ℝ) * (2 * (U : ℝ) + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (2 * (U : ℝ) + 1) ^ 2 := by
              have hc : (Finset.Icc (-(U : ℤ)) (U : ℤ)).card = 2 * U + 1 := by rw [Int.card_Icc]; omega
              rw [hc]; push_cast; ring
          _ ≤ (3 * (U : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hU1]) 2
          _ = 9 * (s : ℝ) ^ 2 * (X : ℝ) ^ (2 * ((j : ℕ) + 1)) := by
              dsimp only [U]; push_cast
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm ((j : ℕ) + 1) 2]; ring
    have hsum_j : ∑ j : Fin k, 2 * ((j : ℕ) + 1) = k * (k + 1) := by
      have hgen : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 * (j + 1) = m * (m + 1) := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [Fin.sum_univ_eq_sum_range (fun j => 2 * (j + 1)), hgen]
    calc ∏ j : Fin k, _
        ≤ ∏ j : Fin k, ((if j ∈ G then (M : ℝ) ^ (-α / 4) else 9 * (s : ℝ) ^ 2) *
            (X : ℝ) ^ (2 * ((j : ℕ) + 1))) :=
          finset_prod_le_prod_nonneg _ _ _ (fun _ _ => Finset.sum_nonneg fun _ _ => geomBound_nonneg _ _) (fun j _ => hpt j)
      _ = (∏ j : Fin k, if j ∈ G then (M : ℝ) ^ (-α / 4) else 9 * (s : ℝ) ^ 2) *
            (X : ℝ) ^ (k * (k + 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_j]
      _ ≤ ((9 * (s : ℝ) ^ 2) ^ k * (M : ℝ) ^ (-(α ^ 2 / 4))) * (X : ℝ) ^ (k * (k + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Finset.prod_ite]
          have hGeq : Finset.univ.filter (fun j : Fin k => j ∈ G) = G := by ext j; simp
          rw [hGeq, Finset.prod_const, Finset.prod_const]
          have hnotG : (Finset.univ.filter (fun j : Fin k => j ∉ G)).card ≤ k :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
          have h9s1 : (1 : ℝ) ≤ 9 * (s : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
            nlinarith only [this]
          have hfac1 : ((M : ℝ) ^ (-α / 4)) ^ G.card ≤ (M : ℝ) ^ (-(α ^ 2 / 4)) := by
            rw [← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le]
            exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by nlinarith only [hG_card, hα_pos])
          have hfac2 : (9 * (s : ℝ) ^ 2) ^ (Finset.univ.filter (fun j : Fin k => j ∉ G)).card ≤
              (9 * (s : ℝ) ^ 2) ^ k := pow_le_pow_right₀ h9s1 hnotG
          rw [mul_comm]; exact mul_le_mul hfac2 hfac1 (by positivity) (by positivity)
  have hX_err : (X : ℝ) ^ ((k : ℝ) ^ 2 / 1024) ≤ (M : ℝ) ^ ((k : ℝ) ^ 2 / 2560) := by
    have h1 : (X : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := hX_hi.trans (by linarith [show (0 : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) by positivity])
    calc (X : ℝ) ^ ((k : ℝ) ^ 2 / 1024)
        ≤ ((M : ℝ) ^ (2 / 5 : ℝ)) ^ ((k : ℝ) ^ 2 / 1024) := Real.rpow_le_rpow hX_pos.le h1 (by positivity)
      _ = (M : ℝ) ^ ((k : ℝ) ^ 2 / 2560) := by rw [← Real.rpow_mul hM_pos.le]; congr 1; ring
  have hX_comb : (X : ℝ) ^ (8 * s ^ 2 - 4 * s) *
        (X : ℝ) ^ ((36 * (k : ℝ) ^ 2) - ((k * (k + 1) : ℕ) : ℝ) + (k : ℝ) ^ 2 / 1024) *
        (X : ℝ) ^ (k * (k + 1)) =
      ((X : ℝ) ^ 2) ^ (4 * s ^ 2) * (X : ℝ) ^ ((k : ℝ) ^ 2 / 1024) := by
    rw [← Real.rpow_natCast (X : ℝ) (8 * s ^ 2 - 4 * s), ← Real.rpow_natCast (X : ℝ) (k * (k + 1)),
      ← pow_mul, ← Real.rpow_natCast (X : ℝ) (2 * (4 * s ^ 2)),
      ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    congr 1
    have h4s_le : 4 * s ≤ 8 * s ^ 2 := by nlinarith only [hs1]
    rw [Nat.cast_sub h4s_le]; dsimp only [s]; push_cast; ring
  have h4s2_bound : ‖B_poly‖ ^ (4 * s ^ 2) ≤
      (((2 * (k : ℝ)) ^ (360 * k ^ 3)) ^ 2 * (9 * (s : ℝ) ^ 2) ^ k) *
        ((X : ℝ) ^ 2) ^ (4 * s ^ 2) * (M : ℝ) ^ (-(α ^ 2 / 6)) := by
    have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hnet : (k : ℝ) ^ 2 / 2560 + -(α ^ 2 / 4) ≤ -(α ^ 2 / 6) := by nlinarith only [hk_le, hk_nn]
    calc ‖B_poly‖ ^ (4 * s ^ 2)
        ≤ (X : ℝ) ^ (8 * s ^ 2 - 4 * s) *
            (((2 * (k : ℝ)) ^ (360 * k ^ 3)) ^ 2 *
              (X : ℝ) ^ ((36 * (k : ℝ) ^ 2) - ((k * (k + 1) : ℕ) : ℝ) + (k : ℝ) ^ 2 / 1024)) *
            ((9 * (s : ℝ) ^ 2) ^ k * (M : ℝ) ^ (-(α ^ 2 / 4)) * (X : ℝ) ^ (k * (k + 1))) :=
          hweyl.trans (mul_le_mul (mul_le_mul_of_nonneg_left hJ2 (by positivity)) hprod_le
            (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => geomBound_nonneg _ _) (by positivity))
      _ = (((2 * (k : ℝ)) ^ (360 * k ^ 3)) ^ 2 * (9 * (s : ℝ) ^ 2) ^ k) *
            ((X : ℝ) ^ (8 * s ^ 2 - 4 * s) *
              (X : ℝ) ^ ((36 * (k : ℝ) ^ 2) - ((k * (k + 1) : ℕ) : ℝ) + (k : ℝ) ^ 2 / 1024) *
              (X : ℝ) ^ (k * (k + 1))) * (M : ℝ) ^ (-(α ^ 2 / 4)) := by ring
      _ = (((2 * (k : ℝ)) ^ (360 * k ^ 3)) ^ 2 * (9 * (s : ℝ) ^ 2) ^ k) *
            ((X : ℝ) ^ 2) ^ (4 * s ^ 2) *
            ((X : ℝ) ^ ((k : ℝ) ^ 2 / 1024) * (M : ℝ) ^ (-(α ^ 2 / 4))) := by rw [hX_comb]; ring
      _ ≤ (((2 * (k : ℝ)) ^ (360 * k ^ 3)) ^ 2 * (9 * (s : ℝ) ^ 2) ^ k) *
            ((X : ℝ) ^ 2) ^ (4 * s ^ 2) *
            ((M : ℝ) ^ ((k : ℝ) ^ 2 / 2560) * (M : ℝ) ^ (-(α ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX_err (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [← Real.rpow_add hM_pos]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM_ge1 hnet) (by positivity)
  set exp_inv : ℝ := 1 / ((4 * s ^ 2 : ℕ) : ℝ)
  have hexp_pos : 0 < exp_inv := by dsimp only [exp_inv]; positivity
  have hroot1 : (((2 * (k : ℝ)) ^ (360 * k ^ 3)) ^ 2) ^ exp_inv ≤ (2 : ℝ) ^ 8 := by
    have hrew : (((2 * (k : ℝ)) ^ (360 * k ^ 3)) ^ 2) ^ exp_inv =
        ((2 * (k : ℝ)) ^ (360 * k ^ 3)) ^ (1 / (2 * (9 * (k : ℝ) ^ 2) ^ 2)) := by
      rw [← Real.rpow_natCast ((2 * (k : ℝ)) ^ (360 * k ^ 3)) 2, ← Real.rpow_mul (by positivity)]
      congr 1; dsimp only [exp_inv, s]; push_cast; field_simp; ring
    rw [hrew]; exact karatsuba_const_root_le hk2
  have hroot2 : ((9 * (s : ℝ) ^ 2) ^ k) ^ exp_inv ≤ 3 := by
    have h9s_pos : 0 < 9 * (s : ℝ) ^ 2 := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul h9s_pos.le, Real.rpow_def_of_pos h9s_pos]
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hlog2 : Real.log (9 * (s : ℝ) ^ 2) ≤ 20 * (k : ℝ) := by
      have hk4 : (k : ℝ) ^ 4 ≤ Real.exp (4 * (k : ℝ)) := by
        have h := pow_le_pow_left₀ (by linarith only [hkR])
          (by linarith only [Real.add_one_le_exp (k : ℝ)] : (k : ℝ) ≤ Real.exp (k : ℝ)) 4
        rwa [← Real.exp_nat_mul] at h
      have h9s : 9 * (s : ℝ) ^ 2 = 729 * (k : ℝ) ^ 4 := by dsimp only [s]; push_cast; ring
      have h1 : 9 * (s : ℝ) ^ 2 ≤ Real.exp (20 * (k : ℝ)) := by
        rw [h9s]
        calc 729 * (k : ℝ) ^ 4 ≤ Real.exp 8 * Real.exp (4 * (k : ℝ)) :=
              mul_le_mul (by linarith only [exp_eight_ge]) hk4 (by positivity) (by positivity)
          _ = Real.exp (8 + 4 * (k : ℝ)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (20 * (k : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hkR])
      simpa [Real.log_exp] using Real.log_le_log h9s_pos h1
    have hexp_le1 : Real.log (9 * (s : ℝ) ^ 2) * ((k : ℝ) * exp_inv) ≤ 1 := by
      have h1k2 : 1 ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
      have hk24 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
        have : (k : ℝ) ^ 4 = (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
        nlinarith only [h1k2, this]
      have h4s2_ge : 20 * (k : ℝ) ^ 2 ≤ ((4 * s ^ 2 : ℕ) : ℝ) := by
        have hval : ((4 * s ^ 2 : ℕ) : ℝ) = 324 * (k : ℝ) ^ 4 := by dsimp only [s]; push_cast; ring
        linarith only [hval, hk24, h1k2]
      have h1 := mul_le_mul_of_nonneg_right hlog2 (by positivity : 0 ≤ (k : ℝ) * exp_inv)
      have h2 : (20 * (k : ℝ)) * ((k : ℝ) * exp_inv) = 20 * (k : ℝ) ^ 2 / ((4 * s ^ 2 : ℕ) : ℝ) := by
        dsimp only [exp_inv]; ring
      have h3 : 20 * (k : ℝ) ^ 2 / ((4 * s ^ 2 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr h4s2_ge
      linarith only [h1, h2, h3]
    exact (Real.exp_le_exp.mpr hexp_le1).trans (by linarith only [Real.exp_one_lt_d9])
  have hrootM : ((M : ℝ) ^ (-(α ^ 2 / 6))) ^ exp_inv ≤ E_kv := by
    rw [← Real.rpow_mul hM_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hM_ge1 ?_
    have h4s2_le : ((4 * s ^ 2 : ℕ) : ℝ) ≤ (10 : ℝ) ^ 8 / 6 * α ^ 4 := by
      have hk4 : (k : ℝ) ^ 4 ≤ (14 * α) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 4
      have hval : ((4 * s ^ 2 : ℕ) : ℝ) = 324 * (k : ℝ) ^ 4 := by dsimp only [s]; push_cast; ring
      have h14 : 324 * (14 * α) ^ 4 = 12446784 * α ^ 4 := by ring
      nlinarith only [hk4, hval, h14, pow_nonneg hα_pos.le 4]
    dsimp only [exp_inv]
    rw [neg_mul, neg_le_neg_iff, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hrew : (10 : ℝ) ^ 8 * α ^ 2 * α ^ 2 = (10 : ℝ) ^ 8 * α ^ 4 := by ring
    nlinarith only [h4s2_le, hrew, pow_nonneg hα_pos.le 4]
  have htake := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) h4s2_bound hexp_pos.le
  rw [← Real.rpow_natCast ‖B_poly‖, ← Real.rpow_mul (norm_nonneg _),
    mul_one_div_cancel (by positivity : ((4 * s ^ 2 : ℕ) : ℝ) ≠ 0), Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast ((X : ℝ) ^ 2), ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (by positivity : ((4 * s ^ 2 : ℕ) : ℝ) ≠ 0), Real.rpow_one] at htake
  calc ‖B_poly‖
      ≤ ((2 : ℝ) ^ 8 * 3) * (X : ℝ) ^ 2 * E_kv :=
        htake.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hroot1 hroot2 (by positivity) (by positivity))
          (by positivity)) hrootM (by positivity) (by positivity))
    _ ≤ 999 * (X : ℝ) ^ 2 * E_kv := by nlinarith [show (0 : ℝ) ≤ (X : ℝ) ^ 2 * E_kv by positivity]

/-- Taylor approximation of the bilinear shifted zeta sum by a degree-`k` exponential sum. -/
private lemma korobov_taylor_approx_le {M X k n : ℕ} {t θ α : ℝ}
    (hM : 1 ≤ M) (hlogM : 0 < Real.log (M : ℝ)) (hα_def : α = Real.log |t| / Real.log (M : ℝ))
    (_hα_ge : 1 / 2 ≤ α) (ht_pos : 0 < |t|) (hθ0 : 0 ≤ θ) (hnM : M < n)
    (hX_pos : (0 : ℝ) < (X : ℝ)) (hX_hi : (X : ℝ) ≤ (1 / 4 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ))
    (hk_gt : 6 * α + 3 < (k : ℝ)) :
    let f : ℕ → ℂ := fun m => if m = 0 then 0 else (((m : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)
    let n_θ : ℝ := (n : ℝ) + θ
    let α_vec : Fin k → ℝ := fun j =>
      (-1 : ℝ) ^ (j : ℕ) * (-(t / (2 * Real.pi * ((j : ℕ) + 1 : ℝ) * n_θ ^ ((j : ℕ) + 1))))
    ‖(∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y)) -
      f n * ∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X,
        eReal (∑ j : Fin k, α_vec j * ((x * y : ℕ) : ℝ) ^ ((j : ℕ) + 1))‖ ≤
      (X : ℝ) ^ 2 * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro f n_θ α_vec
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hn_lo : (M : ℝ) ≤ n_θ := by
    have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM.le
    dsimp only [n_θ]; linarith only [this, hθ0]
  have hn_pos : 0 < n_θ := by linarith only [hM_pos, hn_lo]
  have hf_norm : ‖f n‖ ≤ 1 := by
    have hn0 : n ≠ 0 := by omega
    simp only [f, ite_eq_right (fun h => absurd h hn0)]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
      ← Complex.ofReal_log hn_pos.le,
      show ((Real.log ((n : ℝ) + θ) : ℂ) * (-(t : ℂ) * I)) =
        (((-(Real.log ((n : ℝ) + θ) * t) : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ x ∈ Finset.Icc 1 X,
      ‖(∑ y ∈ Finset.Icc 1 X, f (n + x * y)) -
        ∑ y ∈ Finset.Icc 1 X, f n * eReal (∑ j : Fin k, α_vec j * ((x * y : ℕ) : ℝ) ^ ((j : ℕ) + 1))‖ ≤
      (X : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ y ∈ Finset.Icc 1 X,
        ‖f (n + x * y) - f n * eReal (∑ j : Fin k, α_vec j * ((x * y : ℕ) : ℝ) ^ ((j : ℕ) + 1))‖ ≤
          (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro y hy
      set u : ℝ := ((x * y : ℕ) : ℝ) / n_θ
      have hu0 : 0 ≤ u := by positivity
      have hu_le : u ≤ (1 / 16 : ℝ) * (M : ℝ) ^ (-(1 / 5 : ℝ)) := by
        have hxy : ((x * y : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * (M : ℝ) ^ (4 / 5 : ℝ) := by
          have hxyN : x * y ≤ X * X := Nat.mul_le_mul (Finset.mem_Icc.mp hx).2 (Finset.mem_Icc.mp hy).2
          have h1 : ((x * y : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
            have : ((x * y : ℕ) : ℝ) ≤ ((X * X : ℕ) : ℝ) := by exact_mod_cast hxyN
            simpa [sq] using this
          have h2 : (X : ℝ) ^ 2 ≤ ((1 / 4 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ)) ^ 2 := pow_le_pow_left₀ hX_pos.le hX_hi 2
          have h3 : ((1 / 4 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ)) ^ 2 = (1 / 16 : ℝ) * (M : ℝ) ^ (4 / 5 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le]; norm_num
          linarith only [h1, h2, h3]
        calc ((x * y : ℕ) : ℝ) / n_θ ≤ ((1 / 16 : ℝ) * (M : ℝ) ^ (4 / 5 : ℝ)) / (M : ℝ) :=
              div_le_div₀ (by positivity) hxy hM_pos hn_lo
          _ = (1 / 16 : ℝ) * ((M : ℝ) ^ (4 / 5 : ℝ) / (M : ℝ) ^ (1 : ℝ)) := by rw [mul_div_assoc, Real.rpow_one]
          _ = (1 / 16 : ℝ) * (M : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [← Real.rpow_sub hM_pos]; norm_num
      have hu_half : u ≤ 1 / 2 := hu_le.trans (by
        have : (M : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM_ge1 (by norm_num)
        linarith only [this])
      have hfn_eq : f (n + x * y) = f n * eReal (-(t / (2 * Real.pi)) * Real.log (1 + u)) := by
        have hn0 : n ≠ 0 := by omega
        have hny0 : n + x * y ≠ 0 := by omega
        have hpos1 : (0 : ℝ) < ((n + x * y : ℕ) : ℝ) + θ := by positivity
        have harg : ((n + x * y : ℕ) : ℝ) + θ = n_θ * (1 + u) := by
          dsimp only [n_θ, u]; push_cast; field_simp [hn_pos.ne']; ring
        simp only [f, ite_eq_right (fun h => absurd h hny0), ite_eq_right (fun h => absurd h hn0)]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos1.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.ofReal_log hpos1.le, ← Complex.ofReal_log hn_pos.le,
          harg, Real.log_mul hn_pos.ne' (by positivity)]
        unfold eReal; rw [← Complex.exp_add]; congr 1; push_cast; field_simp [Real.pi_pos.ne']; ring
      rw [hfn_eq, ← mul_sub, norm_mul]
      have hdiff := norm_eReal_sub_le (-(t / (2 * Real.pi)) * Real.log (1 + u))
        (∑ j : Fin k, α_vec j * ((x * y : ℕ) : ℝ) ^ ((j : ℕ) + 1))
      have hsum_eq : ∑ j : Fin k, α_vec j * ((x * y : ℕ) : ℝ) ^ ((j : ℕ) + 1) =
          -(t / (2 * Real.pi)) * ∑ j : Fin k, ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ)) * u ^ ((j : ℕ) + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [α_vec, u]; rw [div_pow]; field_simp [Real.pi_pos.ne', hn_pos.ne']
      rw [hsum_eq, ← mul_sub, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdiff
      have htay := log_one_add_taylor_bound hu0 hu_half k
      have h2pi : 2 * Real.pi * (|t| / (2 * Real.pi) * (u ^ (k + 1) / ((k : ℝ) + 1))) ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [show 2 * Real.pi * (|t| / (2 * Real.pi) * (u ^ (k + 1) / ((k : ℝ) + 1))) =
            |t| * (u ^ (k + 1) / ((k : ℝ) + 1)) by field_simp [Real.pi_pos.ne']]
        have hu_pow : u ^ (k + 1) ≤ (M : ℝ) ^ (-((k : ℝ) + 1) / 5) := by
          have h1 : u ≤ (M : ℝ) ^ (-(1 / 5 : ℝ)) :=
            hu_le.trans (by linarith [show (0 : ℝ) ≤ (M : ℝ) ^ (-(1 / 5 : ℝ)) by positivity])
          calc u ^ (k + 1) ≤ ((M : ℝ) ^ (-(1 / 5 : ℝ))) ^ (k + 1) := pow_le_pow_left₀ hu0 h1 (k + 1)
            _ = (M : ℝ) ^ (-((k : ℝ) + 1) / 5) := by
                rw [← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le]; congr 1; push_cast; ring
        have ht_eq : |t| = (M : ℝ) ^ α := by
          rw [Real.rpow_def_of_pos hM_pos, hα_def, mul_div_cancel₀ _ hlogM.ne', Real.exp_log ht_pos]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
        calc |t| * (u ^ (k + 1) / ((k : ℝ) + 1))
            ≤ (M : ℝ) ^ α * (M : ℝ) ^ (-((k : ℝ) + 1) / 5) := by
              rw [ht_eq]
              exact mul_le_mul_of_nonneg_left ((div_le_self (by positivity) hk1).trans hu_pow) (by positivity)
          _ = (M : ℝ) ^ (α + -((k : ℝ) + 1) / 5) := (Real.rpow_add hM_pos _ _).symm
          _ ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hk_gt, _hα_ge])
      rw [hsum_eq]
      calc ‖f n‖ * ‖eReal (-(t / (2 * Real.pi)) * Real.log (1 + u)) -
              eReal (-(t / (2 * Real.pi)) * ∑ j : Fin k, ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ)) * u ^ ((j : ℕ) + 1))‖
          ≤ 1 * (2 * Real.pi * (|t| / (2 * Real.pi) *
              |Real.log (1 + u) - ∑ j : Fin k, ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ)) * u ^ ((j : ℕ) + 1)|)) :=
            mul_le_mul hf_norm hdiff (norm_nonneg _) zero_le_one
        _ ≤ 2 * Real.pi * (|t| / (2 * Real.pi) * (u ^ (k + 1) / ((k : ℝ) + 1))) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htay (by positivity)) (by positivity)
        _ ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) := h2pi
    calc ∑ y ∈ Finset.Icc 1 X, _ ≤ ∑ _y ∈ Finset.Icc 1 X, (M : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum hpt
      _ = (X : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by simp [Nat.card_Icc]
  calc ∑ x ∈ Finset.Icc 1 X, _ ≤ ∑ _x ∈ Finset.Icc 1 X, ((X : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ))) := Finset.sum_le_sum hterm
    _ = (X : ℝ) ^ 2 * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by simp [Nat.card_Icc]; ring

/-- **Korobov–Vinogradov Shifted Exponential-Sum Bound (`korobov_vinogradov_shifted_exp_sum`):**
For all `1 ≤ M`, `1 ≤ N ≤ M`, `|t| ≥ 4`, `0 ≤ θ < 1`, and `(M : ℝ) ≤ 4 * |t|`:
`‖∑ n ∈ Finset.Ioc M (M + N), ((n + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤`
`Real.exp 80 * (M : ℝ) * Real.exp (-(1 / 10 ^ 8 : ℝ) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2)`. -/
theorem korobov_vinogradov_shifted_exp_sum {M N : ℕ} (hM : 1 ≤ M) (hN1 : 1 ≤ N) (hNM : N ≤ M)
    {t θ : ℝ} (ht : 4 ≤ |t|) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hMt : (M : ℝ) ≤ 4 * |t|) :
    ‖∑ n ∈ Finset.Ioc M (M + N), (((n : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤
      Real.exp 80 * (M : ℝ) *
        Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have ht_pos : 0 < |t| := by linarith only [ht]
  have hlogt_ge1 : 1 ≤ Real.log |t| := by
    have he4 : Real.exp 1 ≤ |t| := by linarith only [ht, Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he4
  -- Case 1: Small `M` (`Real.log M < 2000`) — closed by the trivial bound `≤ N ≤ M`!
  by_cases hsmall : Real.log (M : ℝ) < 2000
  · have htriv : ‖∑ n ∈ Finset.Ioc M (M + N), (((n : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤ (M : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Ioc M (M + N), ‖(((n : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)‖ := norm_sum_le _ _
        _ = ((Finset.Ioc M (M + N)).card : ℝ) := by
            have h1 : ∀ n ∈ Finset.Ioc M (M + N), ‖(((n : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
              intro n hn
              have hn_pos : (0 : ℝ) < (n : ℝ) + θ := by
                have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Ioc.mp hn).1; omega)
                linarith only [this, hθ0]
              rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
                ← Complex.ofReal_log hn_pos.le,
                show ((Real.log ((n : ℝ) + θ) : ℂ) * (-(t : ℂ) * I)) =
                  (((-(Real.log ((n : ℝ) + θ) * t) : ℝ) : ℂ) * I) by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            rw [Finset.sum_congr rfl h1]; simp
        _ = (N : ℝ) := by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
        _ ≤ (M : ℝ) := by exact_mod_cast hNM
    have hexp_ge1 : 1 ≤ Real.exp 80 * Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM_ge1
      have hcub : (Real.log (M : ℝ)) ^ 3 ≤ 2000 ^ 3 := pow_le_pow_left₀ hlogM_nn hsmall.le 3
      have hdiv : (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2 ≤ 2000 ^ 3 := by
        calc (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2
            ≤ (Real.log (M : ℝ)) ^ 3 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one (by nlinarith only [hlogt_ge1])
          _ ≤ 2000 ^ 3 := by linarith only [hcub]
      have hrew : -(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2 =
          -(1 / (10 : ℝ) ^ 8) * ((Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2) := by ring
      linarith only [hdiv, hrew]
    calc _ ≤ (M : ℝ) := htriv
      _ = 1 * (M : ℝ) := (one_mul _).symm
      _ ≤ (Real.exp 80 * Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_ge1 hM_pos.le
      _ = _ := by ring
  -- Case 2: Large `M` (`2000 ≤ Real.log M`).
  push Not at hsmall
  set α : ℝ := Real.log |t| / Real.log (M : ℝ)
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hsmall]
  have hα_ge : 1 / 2 ≤ α := by
    have hlog4 : Real.log 4 ≤ 2 := by
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) (by linarith only [exp_two_ge] : (4 : ℝ) ≤ Real.exp 2)
    have h1 : Real.log (M : ℝ) ≤ Real.log 4 + Real.log |t| := by
      have h := Real.log_le_log hM_pos hMt
      rwa [Real.log_mul (by norm_num) ht_pos.ne'] at h
    exact (le_div_iff₀ hlogM_pos).mpr (by linarith only [h1, hlog4, hsmall])
  have hα_pos : 0 < α := by linarith only [hα_ge]
  set k : ℕ := Nat.floor (6 * α) + 4
  set X : ℕ := Nat.floor ((1 / 4 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ))
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hk_gt : 6 * α + 3 < (k : ℝ) := by
    dsimp only [k]; push_cast; linarith only [Nat.lt_floor_add_one (6 * α)]
  have hk_le : (k : ℝ) ≤ 14 * α := by
    have hfl : (Nat.floor (6 * α) : ℝ) ≤ 6 * α := Nat.floor_le (by positivity)
    dsimp only [k]; push_cast; linarith only [hfl, hα_ge]
  have hM25_ge : (8 : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by
    rw [Real.rpow_def_of_pos hM_pos]
    exact (by linarith only [exp_three_ge] : (8 : ℝ) ≤ Real.exp 3).trans
      (Real.exp_le_exp.mpr (by linarith only [hsmall]))
  have hX1 : 1 ≤ X := Nat.le_floor (by linarith only [hM25_ge])
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_hi : (X : ℝ) ≤ (1 / 4 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hX_lo : (1 / 8 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) ≤ (X : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((1 / 4 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ)), hM25_ge]
  set f : ℕ → ℂ := fun n => if n = 0 then 0 else (((n : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I)
  have hf_eq : ∀ n ∈ Finset.Ioc M (M + N), (((n : ℝ) + θ : ℝ) : ℂ) ^ (-(t : ℂ) * I) = f n := fun n hn => by
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    simp [f, hn0]
  have hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 1 := fun n => by
    dsimp only [f]; split_ifs with h0
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) + θ := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)
        linarith only [this, hθ0]
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le,
        show ((Real.log ((n : ℝ) + θ) : ℂ) * (-(t : ℂ) * I)) =
          (((-(Real.log ((n : ℝ) + θ) * t) : ℝ) : ℂ) * I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  rw [Finset.sum_congr rfl hf_eq]
  have havg := bilinear_shift_avg_le hf_norm M N hX1
  set E_kv : ℝ := Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2)
  have hEkv_eq : E_kv = (M : ℝ) ^ (-(1 / ((10 : ℝ) ^ 8 * α ^ 2))) := by
    dsimp only [E_kv, α]
    rw [Real.rpow_def_of_pos hM_pos]
    congr 1; field_simp [hlogM_pos.ne', (by linarith only [hlogt_ge1] : Real.log |t| ≠ 0)]
  have hinner_le : ∀ n ∈ Finset.Ioc M (M + N),
      ‖∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y)‖ ≤ 1000 * (X : ℝ) ^ 2 * E_kv := by
    intro n hn
    have hI := Finset.mem_Ioc.mp hn
    set n_θ : ℝ := (n : ℝ) + θ
    have hn_lo : (M : ℝ) ≤ n_θ := by
      have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hI.1.le
      dsimp only [n_θ]; linarith only [this, hθ0]
    have hn_hi : n_θ ≤ 4 * (M : ℝ) := by
      have : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (show n ≤ 2 * M by omega)
      dsimp only [n_θ]; linarith only [this, hθ1, hM_ge1]
    let α_vec : Fin k → ℝ := fun j =>
      (-1 : ℝ) ^ (j : ℕ) * (-(t / (2 * Real.pi * ((j : ℕ) + 1 : ℝ) * n_θ ^ ((j : ℕ) + 1))))
    set B_poly : ℂ := ∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X,
      eReal (∑ j : Fin k, α_vec j * ((x * y : ℕ) : ℝ) ^ ((j : ℕ) + 1))
    have hB_approx : ‖(∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y)) - f n * B_poly‖ ≤
        (X : ℝ) ^ 2 * (M : ℝ) ^ (-(1 / 2 : ℝ)) :=
      korobov_taylor_approx_le hM hlogM_pos rfl hα_ge ht_pos hθ0 hI.1 hX_pos hX_hi hk_gt
    have hB_poly_le : ‖B_poly‖ ≤ 999 * (X : ℝ) ^ 2 * E_kv := by
      rw [hEkv_eq]
      exact korobov_poly_bilinear_le hM hsmall rfl hα_ge ht_pos hn_lo hn_hi hX1 hX_lo hX_hi hk2 hk_gt hk_le
    have hMhalf_le : (M : ℝ) ^ (-(1 / 2 : ℝ)) ≤ E_kv := by
      rw [hEkv_eq]; refine Real.rpow_le_rpow_of_exponent_le hM_ge1 ?_
      have hα2 : (1 / 4 : ℝ) ≤ α ^ 2 := by nlinarith only [hα_ge]
      have : 1 / ((10 : ℝ) ^ 8 * α ^ 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hα2]
      linarith only [this]
    have htri : ‖∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y)‖ ≤
        ‖f n‖ * ‖B_poly‖ + (X : ℝ) ^ 2 * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h1 := norm_add_le ((∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y)) - f n * B_poly) (f n * B_poly)
      rw [sub_add_cancel, norm_mul] at h1; linarith only [h1, hB_approx]
    calc ‖∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y)‖
        ≤ 1 * (999 * (X : ℝ) ^ 2 * E_kv) + (X : ℝ) ^ 2 * E_kv :=
          htri.trans (add_le_add (mul_le_mul (hf_norm n) hB_poly_le (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hMhalf_le (by positivity)))
      _ = 1000 * (X : ℝ) ^ 2 * E_kv := by ring
  have h2X2_le : 2 * (X : ℝ) ^ 2 ≤ (M : ℝ) * E_kv := by
    have h1 : 2 * (X : ℝ) ^ 2 ≤ (M : ℝ) * (M : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have hsq : (X : ℝ) ^ 2 ≤ ((1 / 4 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ)) ^ 2 := pow_le_pow_left₀ hX_pos.le hX_hi 2
      have h45 : ((1 / 4 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ)) ^ 2 = (1 / 16 : ℝ) * (M : ℝ) ^ (4 / 5 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le]; norm_num
      have hprod : (M : ℝ) * (M : ℝ) ^ (-(1 / 5 : ℝ)) = (M : ℝ) ^ (4 / 5 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_add hM_pos]; norm_num
      linarith [show (0 : ℝ) ≤ (M : ℝ) ^ (4 / 5 : ℝ) by positivity]
    have h2 : (M : ℝ) ^ (-(1 / 5 : ℝ)) ≤ E_kv := by
      rw [hEkv_eq]; refine Real.rpow_le_rpow_of_exponent_le hM_ge1 ?_
      have hα2 : (1 / 4 : ℝ) ≤ α ^ 2 := by nlinarith only [hα_ge]
      have : 1 / ((10 : ℝ) ^ 8 * α ^ 2) ≤ 1 / 5 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hα2]
      linarith only [this]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM_pos.le)
  have hsum_inner : (1 / (X : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N),
      ‖∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y)‖ ≤ 1000 * (M : ℝ) * E_kv := by
    calc _ ≤ (1 / (X : ℝ) ^ 2) * ∑ _n ∈ Finset.Ioc M (M + N), (1000 * (X : ℝ) ^ 2 * E_kv) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_le) (by positivity)
      _ = 1000 * (N : ℝ) * E_kv := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
          field_simp [hX_pos.ne']
      _ ≤ 1000 * (M : ℝ) * E_kv := by
          have hNM_R : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
          have hE_nn : 0 ≤ E_kv := by positivity
          nlinarith only [hNM_R, hE_nn]
  have he80 : (1001 : ℝ) ≤ Real.exp 80 :=
    (by linarith only [exp_eight_ge] : (1001 : ℝ) ≤ Real.exp 8).trans (Real.exp_le_exp.mpr (by norm_num))
  calc _ ≤ 1000 * (M : ℝ) * E_kv + (M : ℝ) * E_kv := havg.trans (add_le_add hsum_inner h2X2_le)
    _ = 1001 * ((M : ℝ) * E_kv) := by ring
    _ ≤ Real.exp 80 * ((M : ℝ) * E_kv) := mul_le_mul_of_nonneg_right he80 (by positivity)
    _ = Real.exp 80 * (M : ℝ) * E_kv := by ring

/-- Non-vacuity witness for `KorobovExpSum`. -/
example :
    ‖∑ n ∈ Finset.Ioc (1 : ℕ) 2, (((n : ℝ) + 0 : ℝ) : ℂ) ^ (-(4 : ℂ) * I)‖ ≤
      Real.exp 80 * (1 : ℝ) *
        Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (1 : ℝ)) ^ 3 / (Real.log |(4 : ℝ)|) ^ 2) :=
  korobov_vinogradov_shifted_exp_sum (M := 1) (N := 1) le_rfl le_rfl le_rfl
    (by norm_num) le_rfl (by norm_num) (by norm_num)

end BallotBessel.NonPretentious
