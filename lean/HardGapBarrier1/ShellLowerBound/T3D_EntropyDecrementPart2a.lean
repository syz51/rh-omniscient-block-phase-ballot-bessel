/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_EntropyDecrementPart1
import FormalMath.Zeta23.FromPNTPlus.Mertens
import Mathlib.NumberTheory.Primorial

set_option autoImplicit false

/-!
# Track 3D — Entropy Decrement Part 2a: Dyadic Prime Buckets (`T3D_EntropyDecrementPart2a`)

Provides:
1. `primeDyadic δ H` (`[⌈δ H⌉₊, ⌊2 δ H⌋₊] ∩ Prime`) and `primeProd δ H := ∏_{p ∈ primeDyadic δ H} p`.
2. `log_primeProd_le`: `log (primeProd δ H) ≤ 4 * δ * H` via Mathlib's `primorial_le_four_pow`.
3. `primeDyadic_sum_inv_le`: `∑_{p ∈ primeDyadic δ H} 1 / p ≤ 28 / log H`.
4. `exists_dyadic_prime_sum_ge`: 40-way dyadic pigeonhole from `Mertens.sum_mangoldt_div_eq_log`
   and an elementary `Real.sqrt`-telescoping proper-prime-power bound (`≤ 8`) giving
   `∃ m < 40, 1 / (5 * log H) ≤ ∑_{p ∈ primeDyadic (2^m δ₀) H} 1 / p`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real ArithmeticFunction

/-- Dyadic prime set `P_H(δ) = {p prime : ⌈δ H⌉₊ ≤ p ≤ ⌊2 δ H⌋₊}`. -/
noncomputable def primeDyadic (δ : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.Icc ⌈δ * (H : ℝ)⌉₊ ⌊2 * δ * (H : ℝ)⌋₊).filter Nat.Prime

/-- Product `∏_{p ∈ primeDyadic δ H} p`. -/
noncomputable def primeProd (δ : ℝ) (H : ℕ) : ℕ :=
  ∏ p ∈ primeDyadic δ H, p

lemma primeProd_pos (δ : ℝ) (H : ℕ) : 0 < primeProd δ H :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

/-- Primorial bound `log (primeProd δ H) ≤ 4 * δ * H` via `primorial_le_four_pow`. -/
lemma log_primeProd_le {δ : ℝ} {H : ℕ} (hδ : 0 < δ) :
    Real.log (primeProd δ H : ℝ) ≤ 4 * δ * (H : ℝ) := by
  set M : ℕ := ⌊2 * δ * (H : ℝ)⌋₊
  have hsub : primeDyadic δ H ⊆ (Finset.range (M + 1)).filter Nat.Prime := fun p hp => by
    have h1 := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp h1.1).2), h1.2⟩
  have hle_prim : primeProd δ H ≤ primorial M := by
    unfold primeProd primorial
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => (Finset.mem_filter.mp hp).2.pos
  have hle_pow : (primeProd δ H : ℝ) ≤ (4 : ℝ) ^ M := by
    exact_mod_cast hle_prim.trans (primorial_le_four_pow M)
  have hpos : (0 : ℝ) < (primeProd δ H : ℝ) := Nat.cast_pos.mpr (primeProd_pos δ H)
  have hlog := Real.log_le_log hpos hle_pow
  rw [Real.log_pow] at hlog
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_lt_d9]
  have hM_le : (M : ℝ) ≤ 2 * δ * (H : ℝ) := Nat.floor_le (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) M, Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]

/-- Upper bound `∑_{p ∈ primeDyadic δ H} 1 / p ≤ 28 / log H` from `Mertens.sum_mangoldt_div_eq_log`. -/
lemma primeDyadic_sum_inv_le {δ : ℝ} {H : ℕ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    (hδH : 64 ≤ δ * (H : ℝ)) (hH_sq : 1 ≤ δ ^ 2 * (H : ℝ)) :
    ∑ p ∈ primeDyadic δ H, (1 : ℝ) / (p : ℝ) ≤ 28 / Real.log (H : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by nlinarith
  have hH_ge64 : (64 : ℝ) ≤ (H : ℝ) := by nlinarith
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hlog_half : (1 / 2 : ℝ) * Real.log (H : ℝ) ≤ Real.log (δ * (H : ℝ)) := by
    have hsq : (H : ℝ) ≤ (δ * (H : ℝ)) ^ 2 := by nlinarith
    have h1 := Real.log_le_log hH_pos hsq
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  set x₁ : ℝ := δ * (H : ℝ) / 2
  set x₂ : ℝ := 2 * δ * (H : ℝ)
  have hx₁ : 1 ≤ x₁ := by dsimp only [x₁]; linarith
  have hx₂ : 1 ≤ x₂ := by dsimp only [x₂]; linarith
  have hm1 := Mertens.sum_mangoldt_div_eq_log hx₁
  have hm2 := Mertens.sum_mangoldt_div_eq_log hx₂
  have hfl_le : ⌊x₁⌋₊ ≤ ⌊x₂⌋₊ := Nat.floor_mono (by dsimp only [x₁, x₂]; linarith)
  have hsplit : ∑ d ∈ Finset.Ioc 0 ⌊x₂⌋₊, (vonMangoldt d) / (d : ℝ) =
      (∑ d ∈ Finset.Ioc 0 ⌊x₁⌋₊, (vonMangoldt d) / (d : ℝ)) +
      (∑ d ∈ Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊, (vonMangoldt d) / (d : ℝ)) := by
    have hun : Finset.Ioc 0 ⌊x₁⌋₊ ∪ Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊ = Finset.Ioc 0 ⌊x₂⌋₊ := by
      ext d; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Ioc 0 ⌊x₁⌋₊) (Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊) :=
      Finset.disjoint_left.mpr fun d h1 h2 => by
        have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [← hun, Finset.sum_union hdisj]
  have hlog_diff : Real.log x₂ - Real.log x₁ = Real.log 4 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; dsimp only [x₁, x₂]; field_simp [hδ_pos.ne', hH_pos.ne']; ring
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_lt_d9]
  have hIoc_le : ∑ d ∈ Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊, (vonMangoldt d) / (d : ℝ) ≤ 14 := by
    have h1 := (abs_le.mp hm1).1
    have h2 := (abs_le.mp hm2).2
    linarith
  have hsub : primeDyadic δ H ⊆ Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊ := fun p hp => by
    have hf := Finset.mem_filter.mp hp
    have hi := Finset.mem_Icc.mp hf.1
    refine Finset.mem_Ioc.mpr ⟨?_, hi.2⟩
    have h1 : (⌊x₁⌋₊ : ℝ) ≤ x₁ := Nat.floor_le (by positivity)
    have h2 : δ * (H : ℝ) ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hi.1)
    have h3 : (⌊x₁⌋₊ : ℝ) < (p : ℝ) := by dsimp only [x₁] at h1; linarith
    exact_mod_cast h3
  have hlow : ((1 / 2 : ℝ) * Real.log (H : ℝ)) * ∑ p ∈ primeDyadic δ H, (1 : ℝ) / (p : ℝ) ≤ 14 := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ primeDyadic δ H, ((1 / 2 : ℝ) * Real.log (H : ℝ)) * (1 / (p : ℝ))
        ≤ ∑ p ∈ primeDyadic δ H, (vonMangoldt p) / (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hf := Finset.mem_filter.mp hp
          rw [vonMangoldt_apply_prime hf.2]
          have hp_ge : δ * (H : ℝ) ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hf.1).1)
          have hlogp : (1 / 2 : ℝ) * Real.log (H : ℝ) ≤ Real.log (p : ℝ) :=
            hlog_half.trans (Real.log_le_log (by positivity) hp_ge)
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hf.2.pos
          calc ((1 / 2 : ℝ) * Real.log (H : ℝ)) * (1 / (p : ℝ))
              = ((1 / 2 : ℝ) * Real.log (H : ℝ)) / (p : ℝ) := by ring
            _ ≤ Real.log (p : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hlogp hp_pos.le
      _ ≤ ∑ d ∈ Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊, (vonMangoldt d) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
            div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg d)
      _ ≤ 14 := hIoc_le
  rw [le_div_iff₀ hlogH_pos]; linarith

/-- Elementary universal upper bound: proper prime powers contribute at most `8` to `∑ Λ(d) / d`. -/
lemma proper_prime_power_vonMangoldt_sum_le (B : ℕ) :
    ∑ d ∈ (Finset.Ioc 0 B).filter (fun d => ¬ d.Prime), (vonMangoldt d) / (d : ℝ) ≤ 8 := by
  set S : Finset ℕ := (Finset.Ioc 0 B).filter (fun d => ¬ d.Prime ∧ IsPrimePow d)
  have hS_eq : ∑ d ∈ (Finset.Ioc 0 B).filter (fun d => ¬ d.Prime), (vonMangoldt d) / (d : ℝ) =
      ∑ d ∈ S, (vonMangoldt d) / (d : ℝ) := by
    symm
    refine Finset.sum_subset (fun d hd => by
      have h := Finset.mem_filter.mp hd; exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩) ?_
    intro d hd hnot
    have h1 := Finset.mem_filter.mp hd
    have hnotpp : ¬ IsPrimePow d := fun hpp => hnot (Finset.mem_filter.mpr ⟨h1.1, h1.2, hpp⟩)
    rw [vonMangoldt_eq_zero_iff.mpr hnotpp, zero_div]
  rw [hS_eq]
  set Pset : Finset ℕ := (Finset.Icc 2 B).filter Nat.Prime
  set Kset : Finset ℕ := Finset.Icc 2 B
  let φ : ℕ → ℕ × ℕ := fun d => (d.minFac, d.factorization d.minFac)
  have hφ_prop : ∀ d ∈ S, (φ d).1.Prime ∧ 2 ≤ (φ d).2 ∧ (φ d).1 ^ (φ d).2 = d ∧
      φ d ∈ Pset ×ˢ Kset ∧ vonMangoldt d = Real.log ((φ d).1 : ℝ) := fun d hd => by
    have h1 := Finset.mem_filter.mp hd
    have hd_Ioc := Finset.mem_Ioc.mp h1.1
    have hnotp : ¬ d.Prime := h1.2.1
    have hpp : IsPrimePow d := h1.2.2
    obtain ⟨p, k, hp_nat, hk_pos, hpk⟩ := (isPrimePow_nat_iff d).mp hpp
    have hd_ne1 : d ≠ 1 := by
      have : 2 ≤ p ^ k := le_trans hp_nat.two_le (Nat.le_self_pow hk_pos.ne' p)
      omega
    have hmf_prime : d.minFac.Prime := Nat.minFac_prime hd_ne1
    have hp_eq : d.minFac = p := by
      have hdvd : d.minFac ∣ p ^ k := hpk ▸ Nat.minFac_dvd d
      exact (Nat.prime_dvd_prime_iff_eq hmf_prime hp_nat).mp (hmf_prime.dvd_of_dvd_pow hdvd)
    have hk_eq : d.factorization d.minFac = k := by
      rw [hp_eq, ← hpk, Nat.Prime.factorization_pow hp_nat, Finsupp.single_eq_same]
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk; exact hnotp (hpk ▸ hp_nat)
    have hp_le : p ≤ B := by
      have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
      omega
    have hk_le : k ≤ B := by
      have h2k : k < 2 ^ k := Nat.lt_two_pow_self
      have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_nat.two_le k
      omega
    have hvm : vonMangoldt d = Real.log (p : ℝ) := by
      rw [← hpk, vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp_nat]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [φ]; rw [hp_eq]; exact hp_nat
    · dsimp only [φ]; rw [hk_eq]; exact hk_ge2
    · dsimp only [φ]; rw [hk_eq, hp_eq]; exact hpk
    · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩,
        Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · dsimp only [φ]; rw [hp_eq]; exact hp_nat.two_le
      · dsimp only [φ]; rw [hp_eq]; exact hp_le
      · dsimp only [φ]; rw [hp_eq]; exact hp_nat
      · dsimp only [φ]; rw [hk_eq]; exact hk_ge2
      · dsimp only [φ]; rw [hk_eq]; exact hk_le
    · dsimp only [φ]; rw [hp_eq]; exact hvm
  have hφ_inj : Set.InjOn φ S := fun d₁ h1 d₂ h2 heq => by
    have hp1 := (hφ_prop d₁ h1).2.2.1
    have hp2 := (hφ_prop d₂ h2).2.2.1
    rw [← hp1, ← hp2, heq]
  have hsum_le_prod : ∑ d ∈ S, (vonMangoldt d) / (d : ℝ) ≤
      ∑ p ∈ Pset, ∑ k ∈ Kset, Real.log (p : ℝ) / ((p : ℝ) ^ k) := by
    have h1 : ∑ d ∈ S, (vonMangoldt d) / (d : ℝ) =
        ∑ d ∈ S, Real.log ((φ d).1 : ℝ) / (((φ d).1 : ℝ) ^ (φ d).2) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hp := hφ_prop d hd
      have hden : (d : ℝ) = ((φ d).1 : ℝ) ^ (φ d).2 := by exact_mod_cast hp.2.2.1.symm
      rw [hp.2.2.2.2, hden]
    have h2 : ∑ d ∈ S, Real.log ((φ d).1 : ℝ) / (((φ d).1 : ℝ) ^ (φ d).2) =
        ∑ pk ∈ S.image φ, Real.log (pk.1 : ℝ) / ((pk.1 : ℝ) ^ pk.2) :=
      (Finset.sum_image (f := fun pk : ℕ × ℕ => Real.log (pk.1 : ℝ) / ((pk.1 : ℝ) ^ pk.2))
        (fun a ha b hb h => hφ_inj ha hb h)).symm
    rw [h1, h2, ← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun pk hpk => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hpk; exact (hφ_prop d hd).2.2.2.1) ?_
    intro pk hpk _
    have hp2 : 2 ≤ pk.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpk).1).1).1
    have hlog_nn : 0 ≤ Real.log (pk.1 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ pk.1))
    positivity
  have hp_term : ∀ p ∈ Pset, ∑ k ∈ Kset, Real.log (p : ℝ) / ((p : ℝ) ^ k) ≤
      8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := fun p hp => by
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
    have hgeom : ∑ k ∈ Kset, (1 : ℝ) / ((p : ℝ) ^ k) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have h1 : ∑ k ∈ Kset, (1 : ℝ) / ((p : ℝ) ^ k) ≤
          ∑ k ∈ Finset.range (B + 1), (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ k := by
        calc ∑ k ∈ Kset, (1 : ℝ) / ((p : ℝ) ^ k)
            = ∑ k ∈ Kset, (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ (k - 2) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
              have hpk : (p : ℝ) ^ k = (p : ℝ) ^ 2 * (p : ℝ) ^ (k - 2) := by
                rw [← pow_add, show 2 + (k - 2) = k by omega]
              rw [hpk, one_div_pow]; field_simp [hp_pos.ne']
          _ ≤ ∑ j ∈ Finset.range (B + 1), (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ j := by
              have hinj : ∑ k ∈ Kset, (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ (k - 2) =
                  ∑ j ∈ Kset.image (fun k => k - 2), (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ j := by
                symm
                refine Finset.sum_image fun a ha b hb h => by
                  have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
              rw [hinj]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
                have := (Finset.mem_Icc.mp hk).2; exact Finset.mem_range.mpr (by omega))
                fun _ _ _ => by positivity
      have h2 : ∑ j ∈ Finset.range (B + 1), (1 / (p : ℝ)) ^ j ≤ 1 / (1 - 1 / (p : ℝ)) := by
        rw [geom_sum_eq (ne_of_lt (by rw [div_lt_one hp_pos]; exact_mod_cast (by omega : 1 < p)))]
        have hpos_den : 0 < 1 - 1 / (p : ℝ) := by
          have : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; exact_mod_cast (by omega : 1 < p)
          linarith
        rw [show ((1 / (p : ℝ)) ^ (B + 1) - 1) / (1 / (p : ℝ) - 1) =
            (1 - (1 / (p : ℝ)) ^ (B + 1)) / (1 - 1 / (p : ℝ)) by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]]
        exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (B + 1) by positivity]) hpos_den.le
      calc ∑ k ∈ Kset, (1 : ℝ) / ((p : ℝ) ^ k)
          ≤ (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.range (B + 1), (1 / (p : ℝ)) ^ j := by rw [Finset.mul_sum]; exact h1
        _ ≤ (1 / (p : ℝ) ^ 2) * (1 / (1 - 1 / (p : ℝ))) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp2]
            have hne2 : 1 - 1 / (p : ℝ) ≠ 0 := by
              have : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; exact_mod_cast (by omega : 1 < p)
              linarith
            field_simp [hp_pos.ne', hne1, hne2]
    have hlog_le_sqrt : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
      have h1 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) := by
        have := Real.add_one_le_exp (Real.sqrt (p : ℝ))
        have h2 := Real.log_le_log (Real.sqrt_pos.mpr hp_pos) (by linarith : Real.sqrt (p : ℝ) ≤ Real.exp (Real.sqrt (p : ℝ)))
        rwa [Real.log_exp] at h2
      have h2 : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; push_cast; ring
      linarith
    have hsqrt_step : 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
        8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
      set s₁ : ℝ := Real.sqrt ((p - 1 : ℕ) : ℝ)
      set s₂ : ℝ := Real.sqrt (p : ℝ)
      have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hp1_pos
      have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hp_pos
      have hs₁_le : s₁ ≤ s₂ := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)
      have hsq_diff : s₂ ^ 2 - s₁ ^ 2 = 1 := by
        dsimp only [s₁, s₂]; rw [Real.sq_sqrt hp_pos.le, Real.sq_sqrt hp1_pos.le, hpm1]; ring
      have hdiff_eq : 1 / s₁ - 1 / s₂ = 1 / (s₁ * s₂ * (s₂ + s₁)) := by
        have hsum_pos : 0 < s₂ + s₁ := by linarith
        field_simp [hs₁_pos.ne', hs₂_pos.ne', hsum_pos.ne']
        nlinarith [hsq_diff]
      rw [hdiff_eq]
      have hden_le : s₁ * s₂ * (s₂ + s₁) ≤ 2 * (p : ℝ) * s₂ := by
        have hsq2 : s₂ * s₂ = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        nlinarith [hs₁_pos, hs₂_pos, hs₁_le, hsq2]
      calc 4 / ((p : ℝ) * s₂) = 8 * (1 / (2 * (p : ℝ) * s₂)) := by ring
        _ ≤ 8 * (1 / (s₁ * s₂ * (s₂ + s₁))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact one_div_le_one_div_of_le (by positivity) hden_le
    have hp_half : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    calc ∑ k ∈ Kset, Real.log (p : ℝ) / ((p : ℝ) ^ k)
        = Real.log (p : ℝ) * ∑ k ∈ Kset, (1 : ℝ) / ((p : ℝ) ^ k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (2 * Real.sqrt (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          mul_le_mul hlog_le_sqrt hgeom (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ (2 * Real.sqrt (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hp_half hp_pos.le)) (by positivity)
      _ = 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
          have hs_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          calc (2 * Real.sqrt (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) / 2)))
              = 4 * Real.sqrt (p : ℝ) / ((p : ℝ) * (p : ℝ)) := by field_simp [hp_pos.ne']; ring
            _ = 4 * Real.sqrt (p : ℝ) / ((p : ℝ) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ))) := by rw [hsq]
            _ = 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by field_simp [hp_pos.ne', hs_ne]
      _ ≤ 8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := hsqrt_step
  have htele : ∑ n ∈ Finset.Icc 2 B, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) ≤ 1 := by
    by_cases hB2 : B < 2
    · have hemp : Finset.Icc 2 B = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; norm_num
    · have hB_ge : 2 ≤ B := by omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hB_ge
      have hexact : ∀ m : ℕ, ∑ n ∈ Finset.Icc 2 (2 + m),
          (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
          1 - 1 / Real.sqrt ((2 + m : ℕ) : ℝ) := fun m => by
        induction m with
        | zero =>
          simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, show 2 - 1 = 1 by rfl,
            Nat.cast_one, Real.sqrt_one, div_one]
        | succ k ih =>
          have hs : Finset.Icc 2 (2 + (k + 1)) = insert (2 + k + 1) (Finset.Icc 2 (2 + k)) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hni : 2 + k + 1 ∉ Finset.Icc 2 (2 + k) := by simp only [Finset.mem_Icc]; omega
          rw [hs, Finset.sum_insert hni, ih, show 2 + k + 1 - 1 = 2 + k by omega,
              show 2 + (k + 1) = 2 + k + 1 by omega]; ring
      rw [hexact d]; linarith [show (0 : ℝ) ≤ 1 / Real.sqrt ((2 + d : ℕ) : ℝ) by positivity]
  calc ∑ d ∈ S, (vonMangoldt d) / (d : ℝ)
      ≤ ∑ p ∈ Pset, ∑ k ∈ Kset, Real.log (p : ℝ) / ((p : ℝ) ^ k) := hsum_le_prod
    _ ≤ ∑ p ∈ Pset, 8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := Finset.sum_le_sum hp_term
    _ ≤ ∑ n ∈ Finset.Icc 2 B, 8 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
        have hpos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n - 1))
        linarith [one_div_le_one_div_of_le hpos h1]
    _ = 8 * ∑ n ∈ Finset.Icc 2 B, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left htele (by norm_num)
    _ = 8 := by ring

/-- **40-Way Dyadic Prime Pigeonhole (`exists_dyadic_prime_sum_ge`):**
From `Mertens.sum_mangoldt_div_eq_log` and `proper_prime_power_vonMangoldt_sum_le`, there is a
dyadic scale `m < 40` with `∑_{p ∈ primeDyadic (2^m δ₀) H} 1 / p ≥ 1 / (5 * log H)`. -/
lemma exists_dyadic_prime_sum_ge {δ₀ : ℝ} {H : ℕ} (hδ₀ : 0 < δ₀)
    (hδ₀_hi : (2 : ℝ) ^ 40 * δ₀ ≤ 1 / 8) (hδH : 64 ≤ δ₀ * (H : ℝ)) :
    ∃ m < 40, (1 : ℝ) / (5 * Real.log (H : ℝ)) ≤
      ∑ p ∈ primeDyadic ((2 : ℝ) ^ m * δ₀) H, (1 : ℝ) / (p : ℝ) := by
  have h240 : (1 : ℝ) ≤ (2 : ℝ) ^ 40 := by norm_num
  have hH_pos : (0 : ℝ) < (H : ℝ) := by nlinarith
  have hH_ge64 : (64 : ℝ) ≤ (H : ℝ) := by
    have hδ1 : δ₀ ≤ 1 := by nlinarith
    nlinarith
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  set x₁ : ℝ := δ₀ * (H : ℝ)
  set x₂ : ℝ := (2 : ℝ) ^ 40 * δ₀ * (H : ℝ)
  have hx₁ : 1 ≤ x₁ := by dsimp only [x₁]; linarith
  have hx₂ : 1 ≤ x₂ := by dsimp only [x₂]; nlinarith
  have hm1 := Mertens.sum_mangoldt_div_eq_log hx₁
  have hm2 := Mertens.sum_mangoldt_div_eq_log hx₂
  have hfl_le : ⌊x₁⌋₊ ≤ ⌊x₂⌋₊ := Nat.floor_mono (by dsimp only [x₁, x₂]; nlinarith)
  have hsplit : ∑ d ∈ Finset.Ioc 0 ⌊x₂⌋₊, (vonMangoldt d) / (d : ℝ) =
      (∑ d ∈ Finset.Ioc 0 ⌊x₁⌋₊, (vonMangoldt d) / (d : ℝ)) +
      (∑ d ∈ Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊, (vonMangoldt d) / (d : ℝ)) := by
    have hun : Finset.Ioc 0 ⌊x₁⌋₊ ∪ Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊ = Finset.Ioc 0 ⌊x₂⌋₊ := by
      ext d; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Ioc 0 ⌊x₁⌋₊) (Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊) :=
      Finset.disjoint_left.mpr fun d h1 h2 => by
        have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [← hun, Finset.sum_union hdisj]
  have hlog_diff : Real.log x₂ - Real.log x₁ = 40 * Real.log 2 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have hr : x₂ / x₁ = (2 : ℝ) ^ 40 := by dsimp only [x₁, x₂]; field_simp [hδ₀.ne', hH_pos.ne']
    rw [hr, Real.log_pow]; push_cast; ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hIoc_ge : 16 ≤ ∑ d ∈ Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊, (vonMangoldt d) / (d : ℝ) := by
    have h1 := (abs_le.mp hm1).2
    have h2 := (abs_le.mp hm2).1
    have hd9 := Real.log_two_gt_d9
    linarith
  have hpart : ∑ d ∈ Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊, (vonMangoldt d) / (d : ℝ) =
      (∑ d ∈ (Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊).filter Nat.Prime, (vonMangoldt d) / (d : ℝ)) +
      (∑ d ∈ (Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊).filter (fun d => ¬ d.Prime), (vonMangoldt d) / (d : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hnonp_le : ∑ d ∈ (Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊).filter (fun d => ¬ d.Prime), (vonMangoldt d) / (d : ℝ) ≤ 8 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
      have h := Finset.mem_filter.mp hd
      have hi := Finset.mem_Ioc.mp h.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hi.2⟩, h.2⟩)
      fun d _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg d)).trans
      (proper_prime_power_vonMangoldt_sum_le ⌊x₂⌋₊)
  have hprime_ge : 8 ≤ ∑ p ∈ (Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊).filter Nat.Prime, (vonMangoldt p) / (p : ℝ) := by linarith
  have hcover : (Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊).filter Nat.Prime ⊆
      (Finset.range 40).biUnion (fun m => primeDyadic ((2 : ℝ) ^ m * δ₀) H) := fun p hp => by
    have hf := Finset.mem_filter.mp hp
    have hi := Finset.mem_Ioc.mp hf.1
    have hp_gt : x₁ < (p : ℝ) := by
      have := Nat.lt_floor_add_one x₁
      have h1 : (⌊x₁⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hi.1
      linarith
    have hp_le : (p : ℝ) ≤ x₂ := (Nat.le_floor_iff (by positivity)).mp hi.2
    set S_p : Finset ℕ := (Finset.range 40).filter (fun m => (2 : ℝ) ^ m * δ₀ * (H : ℝ) < (p : ℝ))
    have h0_mem : 0 ∈ S_p := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [x₁] using hp_gt⟩
    set m : ℕ := S_p.max' ⟨0, h0_mem⟩
    have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S_p ⟨0, h0_mem⟩)
    have hm_lt : m < 40 := Finset.mem_range.mp hm_mem.1
    have hm_lo : (2 : ℝ) ^ m * δ₀ * (H : ℝ) < (p : ℝ) := hm_mem.2
    have hm_hi : (p : ℝ) ≤ 2 * ((2 : ℝ) ^ m * δ₀) * (H : ℝ) := by
      by_cases hm39 : m = 39
      · rw [hm39]; calc (p : ℝ) ≤ x₂ := hp_le
          _ = 2 * ((2 : ℝ) ^ 39 * δ₀) * (H : ℝ) := by dsimp only [x₂]; ring
      · by_contra hgt; push Not at hgt
        have hm1_in : m + 1 ∈ S_p := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
          rw [pow_succ]; linarith⟩
        have := Finset.le_max' S_p (m + 1) hm1_in; omega
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hf.2⟩⟩
    exact ⟨Nat.ceil_le.mpr hm_lo.le, Nat.le_floor hm_hi⟩
  have htot : 8 ≤ Real.log (H : ℝ) * ∑ m ∈ Finset.range 40, ∑ p ∈ primeDyadic ((2 : ℝ) ^ m * δ₀) H, (1 : ℝ) / (p : ℝ) := by
    calc 8 ≤ ∑ p ∈ (Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊).filter Nat.Prime, (vonMangoldt p) / (p : ℝ) := hprime_ge
      _ ≤ ∑ p ∈ (Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊).filter Nat.Prime, Real.log (H : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hf := Finset.mem_filter.mp hp
          rw [vonMangoldt_apply_prime hf.2]
          have hp_leH : (p : ℝ) ≤ (H : ℝ) := by
            have h1 : (p : ℝ) ≤ x₂ := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hf.1).2
            dsimp only [x₂] at h1; nlinarith
          have hlogp : Real.log (p : ℝ) ≤ Real.log (H : ℝ) := Real.log_le_log (Nat.cast_pos.mpr hf.2.pos) hp_leH
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hf.2.pos
          calc Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (H : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hlogp hp_pos.le
            _ = Real.log (H : ℝ) * (1 / (p : ℝ)) := by ring
      _ = Real.log (H : ℝ) * ∑ p ∈ (Finset.Ioc ⌊x₁⌋₊ ⌊x₂⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ Real.log (H : ℝ) * ∑ p ∈ (Finset.range 40).biUnion (fun m => primeDyadic ((2 : ℝ) ^ m * δ₀) H), (1 : ℝ) / (p : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity) hlogH_pos.le
      _ ≤ Real.log (H : ℝ) * ∑ m ∈ Finset.range 40, ∑ p ∈ primeDyadic ((2 : ℝ) ^ m * δ₀) H, (1 : ℝ) / (p : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hlogH_pos.le
          have hbiU : ∀ s : Finset ℕ, ∑ p ∈ s.biUnion (fun m => primeDyadic ((2 : ℝ) ^ m * δ₀) H), (1 : ℝ) / (p : ℝ) ≤
              ∑ m ∈ s, ∑ p ∈ primeDyadic ((2 : ℝ) ^ m * δ₀) H, (1 : ℝ) / (p : ℝ) := fun s => by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hu : ∑ p ∈ primeDyadic ((2 : ℝ) ^ a * δ₀) H ∪ t.biUnion (fun m => primeDyadic ((2 : ℝ) ^ m * δ₀) H), (1 : ℝ) / (p : ℝ) ≤
                  (∑ p ∈ primeDyadic ((2 : ℝ) ^ a * δ₀) H, (1 : ℝ) / (p : ℝ)) +
                  ∑ p ∈ t.biUnion (fun m => primeDyadic ((2 : ℝ) ^ m * δ₀) H), (1 : ℝ) / (p : ℝ) := by
                have h1 := Finset.sum_union_inter (s₁ := primeDyadic ((2 : ℝ) ^ a * δ₀) H)
                  (s₂ := t.biUnion (fun m => primeDyadic ((2 : ℝ) ^ m * δ₀) H)) (f := fun p => (1 : ℝ) / (p : ℝ))
                have hnn : 0 ≤ ∑ p ∈ primeDyadic ((2 : ℝ) ^ a * δ₀) H ∩ t.biUnion (fun m => primeDyadic ((2 : ℝ) ^ m * δ₀) H), (1 : ℝ) / (p : ℝ) :=
                  Finset.sum_nonneg fun _ _ => by positivity
                linarith
              linarith
          exact hbiU (Finset.range 40)
  by_contra hnone; push Not at hnone
  have hsum_lt : ∑ m ∈ Finset.range 40, ∑ p ∈ primeDyadic ((2 : ℝ) ^ m * δ₀) H, (1 : ℝ) / (p : ℝ) <
      ∑ _m ∈ Finset.range 40, (1 : ℝ) / (5 * Real.log (H : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun m hm => hnone m (Finset.mem_range.mp hm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
  have hmul_lt : Real.log (H : ℝ) * ∑ m ∈ Finset.range 40, ∑ p ∈ primeDyadic ((2 : ℝ) ^ m * δ₀) H, (1 : ℝ) / (p : ℝ) < 8 := by
    calc _ < Real.log (H : ℝ) * (40 * (1 / (5 * Real.log (H : ℝ)))) := mul_lt_mul_of_pos_left hsum_lt hlogH_pos
      _ = 8 := by field_simp [hlogH_pos.ne']; ring
  linarith

/-- Non-vacuity witness for `T3D_EntropyDecrementPart2a`. -/
example : 0 < primeProd (1 / 8) 64 :=
  primeProd_pos (1 / 8) 64

end HardGapBarrier1.ShellLowerBound
