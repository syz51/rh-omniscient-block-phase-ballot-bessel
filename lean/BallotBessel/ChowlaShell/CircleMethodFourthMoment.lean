/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.SubblockFactorize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte Appendix C — Signed Fourth-Moment Bound (`CircleMethodFourthMoment`, Lemma C.2)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) formalization of Pilatte
(`arXiv:2310.19357`) Appendix C `Lemma C.2` with arbitrary `1`-bounded weights `|c d| ≤ 1`:
1. `card_diff_subblock_le`: counts pairs `(d₁, d₂) ∈ (D_I ∩ (M/2, M])²` with `d₁ = d₂ + m` via
   `subblock_pair_factorize` and `linear_prime_pair_count_le`.
2. `pilatte_lemma_c2_signed`: combines `parseval_fourth_moment_le`, `card_diff_subblock_le`, and
   `sum_sigma1_div_totient_sq_le` to prove
   `∫ α in (0 : ℝ)..1, ‖Q_c α‖⁴ ≤ (3 * 10^8 * exp 64) * V ^ (4 * I.card) / (M * (log H₀)⁴)`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open OpenAI.PrimeGaps
open HardGapBarrier1.ShellLowerBound
open BallotBessel.PilatteWalks

noncomputable section

/-- Elementary harmonic-sum upper bound `harmonic N ≤ 1 + Real.log N` for `1 ≤ N`. -/
private lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp [harmonic]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hk_pos)
      have h2 : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk_pos.ne', (show (0 : ℝ) < (k : ℝ) + 1 by linarith).ne']; ring
      linarith
    have hhar : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]; push_cast; rw [one_div]
    rw [hhar, Real.log_div (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0) hk_pos.ne'] at *
    linarith

set_option maxHeartbeats 900000 in
/-- **Difference-Count Bound in Pilatte Lemma C.2 (`card_diff_subblock_le`):**
For Pilatte parameters, nonempty `I : Finset (Fin J)`, `M ≥ H₀`, and `1 ≤ m ≤ M`,
the number of pairs `(d₁, d₂) ∈ (D_I ∩ (M/2, M])²` with `d₁ = d₂ + m` is at most
`2500 * V^(2 |I|) * M / (log H₀)² * (∑_{b ∣ m} 1/b) * (m / φ(m))`. -/
theorem card_diff_subblock_le {ε₁ : ℝ} {H J M m : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    {I : Finset (Fin J)} (_hI : I.Nonempty)
    (_hM_lo : pilatteH0 ε₁ H ≤ (M : ℝ)) (hm1 : 1 ≤ m) (_hmM : m ≤ M) :
    let P : Fin J → Finset ℕ := fun j => pilattePrimeSet ε₁ H J j.1
    let D_M : Finset ℕ := (subblockProducts P I).filter (fun d : ℕ => (M : ℝ) / 2 < (d : ℝ) ∧ (d : ℝ) ≤ (M : ℝ))
    (((D_M ×ˢ D_M).filter (fun p : ℕ × ℕ => p.1 = p.2 + m)).card : ℝ) ≤
      2500 * (pilatteVMax ε₁ H J) ^ (2 * I.card) * (M : ℝ) / (Real.log (pilatteH0 ε₁ H)) ^ 2 *
        ((∑ b ∈ m.divisors, (1 : ℝ) / (b : ℝ)) * ((m : ℝ) / (m.totient : ℝ))) := by
  intro P D_M
  have hH200 : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε₁)))).trans hH
  have hP := pilatte_subselection_primeFamily hε (by linarith) hH200 hJ0 hJ id strictMono_id
  have hP_eq : (fun k : Fin J => pilattePrimeSet ε₁ H J (id k).1) = P := rfl
  rw [hP_eq] at hP
  obtain ⟨hH0_e, hH0_4J, hlogH0_1000⟩ := pilatte_H0_large hε hε_le hH hJ
  obtain ⟨hV_ge1, _⟩ := pilatte_VMax_ge_one_and_nonempty hε hε_le hH hJ0 hJ
  suffices haux : ∀ (Q : Fin J → Finset ℕ), (∀ j : Fin J, Q j = pilattePrimeSet ε₁ H J j.1) →
      PrimeFamily Q (pilatteH0 ε₁ H) (H : ℝ) (pilatteVMax ε₁ H J) →
      let D_M' : Finset ℕ := (subblockProducts Q I).filter (fun d : ℕ => (M : ℝ) / 2 < (d : ℝ) ∧ (d : ℝ) ≤ (M : ℝ))
      (((D_M' ×ˢ D_M').filter (fun p : ℕ × ℕ => p.1 = p.2 + m)).card : ℝ) ≤
        2500 * (pilatteVMax ε₁ H J) ^ (2 * I.card) * (M : ℝ) / (Real.log (pilatteH0 ε₁ H)) ^ 2 *
          ((∑ b ∈ m.divisors, (1 : ℝ) / (b : ℝ)) * ((m : ℝ) / (m.totient : ℝ))) by
    exact haux P (fun _ => rfl) hP
  clear hP hP_eq D_M P
  intro P hP_eq hP D_M
  let Pairs : Finset (ℕ × ℕ) := (D_M ×ˢ D_M).filter (fun p : ℕ × ℕ => p.1 = p.2 + m)
  have hgcd_mem : ∀ p ∈ Pairs, Nat.gcd p.1 p.2 ∈ m.divisors := fun p hp => by
    have heq : p.1 = p.2 + m := (Finset.mem_filter.mp hp).2
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    have h3 := Nat.dvd_sub (Nat.gcd_dvd_left p.1 p.2) (Nat.gcd_dvd_right p.1 p.2)
    have hsub : p.1 - p.2 = m := by omega
    rwa [hsub] at h3
  have hcard_fib : (Pairs.card : ℝ) = ∑ b ∈ m.divisors, ((Pairs.filter (fun p => Nat.gcd p.1 p.2 = b)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hgcd_mem
  rw [hcard_fib, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hb_dvd : b ∣ m := (Nat.mem_divisors.mp hb).1
  have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb_dvd (by omega)
  let F_b := Pairs.filter (fun p => Nat.gcd p.1 p.2 = b)
  rcases F_b.eq_empty_or_nonempty with hemp | ⟨⟨d₁₀, d₂₀⟩, hfb₀⟩
  · change (F_b.card : ℝ) ≤ _; rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  let I_b : Finset (Fin J) := I.filter (fun j => ∃ p ∈ P j, p ∣ b)
  let I_rem : Finset (Fin J) := I \ I_b
  have hfac_any : ∀ p ∈ F_b,
      ∃ hne : I_rem.Nonempty,
        let i_max : Fin J := I_rem.max' hne
        ∃ n₁ ∈ subblockProducts P (I_rem.erase i_max),
        ∃ n₂ ∈ subblockProducts P (I_rem.erase i_max),
        ∃ p₁ ∈ P i_max, ∃ p₂ ∈ P i_max,
          p.1 = b * (n₁ * p₁) ∧ p.2 = b * (n₂ * p₂) ∧
          Nat.Coprime n₁ n₂ ∧ Nat.Coprime n₁ (m / b) ∧ Nat.Coprime n₂ (m / b) ∧
          n₁ * p₁ = n₂ * p₂ + m / b ∧
          ((n₁ : ℝ) < (p₁ : ℝ) ^ (1 / 10 : ℝ)) ∧ ((n₂ : ℝ) < (p₂ : ℝ) ^ (1 / 10 : ℝ)) := fun p hp => by
    have hpP := Finset.mem_filter.mp hp
    have hpM := Finset.mem_filter.mp hpP.1
    have hpr := Finset.mem_product.mp hpM.1
    have hPfun : P = fun j : Fin J => pilattePrimeSet ε₁ H J j.1 := funext hP_eq
    have hd1_s : p.1 ∈ subblockProducts (fun j : Fin J => pilattePrimeSet ε₁ H J j.1) I :=
      hPfun ▸ (Finset.mem_filter.mp hpr.1).1
    have hd2_s : p.2 ∈ subblockProducts (fun j : Fin J => pilattePrimeSet ε₁ H J j.1) I :=
      hPfun ▸ (Finset.mem_filter.mp hpr.2).1
    have hres := subblock_pair_factorize hε hε_le hH hJ0 hJ hm1 hd1_s hd2_s hpM.2 hpP.2
    simp only [← hP_eq] at hres
    exact hres
  have hIrem_ne : I_rem.Nonempty := (hfac_any (d₁₀, d₂₀) hfb₀).1
  set i_max : Fin J := I_rem.max' hIrem_ne
  let S_n := subblockProducts P (I_rem.erase i_max)
  -- Partition `F_b` by `(n₁, n₂) ∈ S_n ×ˢ S_n`
  have hcard_Sn : (F_b.card : ℝ) ≤
      ∑ nn ∈ S_n ×ˢ S_n,
        (((P i_max ×ˢ P i_max).filter fun pp =>
          (b * (nn.1 * pp.1), b * (nn.2 * pp.2)) ∈ F_b).card : ℝ) := by
    have hsub : F_b ⊆ (S_n ×ˢ S_n).biUnion fun nn =>
        ((P i_max ×ˢ P i_max).filter fun pp => (b * (nn.1 * pp.1), b * (nn.2 * pp.2)) ∈ F_b).image
          fun pp => (b * (nn.1 * pp.1), b * (nn.2 * pp.2)) := by
      rintro ⟨d₁, d₂⟩ hmem
      obtain ⟨_, n₁, hn1, n₂, hn2, p₁, hp1, p₂, hp2, hd1, hd2, _⟩ := hfac_any (d₁, d₂) hmem
      refine Finset.mem_biUnion.mpr ⟨(n₁, n₂), Finset.mem_product.mpr ⟨hn1, hn2⟩,
        Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, ?_⟩, ?_⟩⟩
      · rwa [← hd1, ← hd2]
      · exact Prod.ext hd1.symm hd2.symm
    exact_mod_cast (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  set U : ℝ := (M : ℝ) / (b : ℝ)
  have hfiber_nn : ∀ nn ∈ S_n ×ˢ S_n,
      (((P i_max ×ˢ P i_max).filter fun pp =>
        (b * (nn.1 * pp.1), b * (nn.2 * pp.2)) ∈ F_b).card : ℝ) ≤
      (2500 * U / (Real.log (pilatteH0 ε₁ H)) ^ 2 * ((m : ℝ) / (m.totient : ℝ))) *
        ((1 : ℝ) / (nn.1 : ℝ)) * ((1 : ℝ) / (nn.2 : ℝ)) := by
    rintro ⟨n₁, n₂⟩ hnn
    let T_nn := (P i_max ×ˢ P i_max).filter fun pp => (b * (n₁ * pp.1), b * (n₂ * pp.2)) ∈ F_b
    rcases T_nn.eq_empty_or_nonempty with hemp | ⟨⟨p₁₀, p₂₀⟩, ht₀⟩
    · change (T_nn.card : ℝ) ≤ _; rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    have hfb_t0 := (Finset.mem_filter.mp ht₀).2
    have hn1_mem := (Finset.mem_product.mp hnn).1
    have hn2_mem := (Finset.mem_product.mp hnn).2
    have hn1_pos : 1 ≤ n₁ := by
      obtain ⟨f, hf, rfl⟩ := mem_subblockProducts_iff.mp hn1_mem
      exact Finset.prod_pos fun j _ => (hP.1 j.1 (f j) (hf j)).1.pos
    have hn2_pos : 1 ≤ n₂ := by
      obtain ⟨f, hf, rfl⟩ := mem_subblockProducts_iff.mp hn2_mem
      exact Finset.prod_pos fun j _ => (hP.1 j.1 (f j) (hf j)).1.pos
    have hr_pos : 1 ≤ m / b := Nat.div_pos (Nat.le_of_dvd (by omega) hb_dvd) hb_pos
    have hp₁₀_P := (Finset.mem_product.mp (Finset.mem_filter.mp ht₀).1).1
    have hp₂₀_P := (Finset.mem_product.mp (Finset.mem_filter.mp ht₀).1).2
    have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have hp1_pos : (0 : ℝ) < (p₁₀ : ℝ) := Nat.cast_pos.mpr (hP.1 i_max p₁₀ hp₁₀_P).1.pos
    have hp2_pos : (0 : ℝ) < (p₂₀ : ℝ) := Nat.cast_pos.mpr (hP.1 i_max p₂₀ hp₂₀_P).1.pos
    have hU_ge_H0 : pilatteH0 ε₁ H < U := by
      have hd1_le : ((b * (n₁ * p₁₀) : ℕ) : ℝ) ≤ (M : ℝ) :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfb_t0).1).1).1).2.2
      have hp1_gt : pilatteH0 ε₁ H < (p₁₀ : ℝ) := (hP.1 i_max p₁₀ hp₁₀_P).2.1
      have hn1_ge1 : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1_pos
      dsimp only [U]; rw [lt_div_iff₀ hb_r]
      push_cast at hd1_le; nlinarith [mul_le_mul_of_nonneg_right hn1_ge1 hp1_pos.le]
    have hU_pos : 0 < U := lt_trans (Real.exp_pos _) hU_ge_H0
    have hU_e1000 : Real.exp 1000 ≤ U := hH0_e.trans hU_ge_H0.le
    obtain ⟨_, n₁', hn1', n₂', hn2', p₁', hp1', p₂', hp2', hd1', hd2', hc12, hc1r, hc2r, _, hlt1, hlt2⟩ :=
      hfac_any _ hfb_t0
    obtain ⟨rfl, rfl⟩ := subblock_mul_prime_unique hP (Finset.notMem_erase i_max I_rem)
      hn1_mem hn1' hp₁₀_P hp1' (Nat.eq_of_mul_eq_mul_left hb_pos hd1')
    obtain ⟨rfl, rfl⟩ := subblock_mul_prime_unique hP (Finset.notMem_erase i_max I_rem)
      hn2_mem hn2' hp₂₀_P hp2' (Nat.eq_of_mul_eq_mul_left hb_pos hd2')
    have hn1_U : (n₁ : ℝ) ≤ U ^ (1 / 10 : ℝ) := by
      have hd1_le : ((b * (n₁ * p₁₀) : ℕ) : ℝ) ≤ (M : ℝ) :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfb_t0).1).1).1).2.2
      have hp1_le_U : (p₁₀ : ℝ) ≤ U := by
        dsimp only [U]; rw [le_div_iff₀ hb_r]
        push_cast at hd1_le
        have : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1_pos
        nlinarith [mul_pos hb_r hp1_pos]
      exact hlt1.le.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hp1_le_U (by norm_num))
    have hn2_U : (n₂ : ℝ) ≤ U ^ (1 / 10 : ℝ) := by
      have hd2_le : ((b * (n₂ * p₂₀) : ℕ) : ℝ) ≤ (M : ℝ) :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfb_t0).1).1).2).2.2
      have hp2_le_U : (p₂₀ : ℝ) ≤ U := by
        dsimp only [U]; rw [le_div_iff₀ hb_r]
        push_cast at hd2_le
        have : (1 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn2_pos
        nlinarith [mul_pos hb_r hp2_pos]
      exact hlt2.le.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hp2_le_U (by norm_num))
    set W : ℝ := U / ((n₁ : ℝ) * (n₂ : ℝ))
    have hW_ge : U ^ (4 / 5 : ℝ) ≤ W := by
      dsimp only [W]; rw [le_div_iff₀ (by positivity)]
      calc U ^ (4 / 5 : ℝ) * ((n₁ : ℝ) * (n₂ : ℝ))
          ≤ U ^ (4 / 5 : ℝ) * (U ^ (1 / 10 : ℝ) * U ^ (1 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hn1_U hn2_U (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = U ^ (4 / 5 + 1 / 10 + 1 / 10 : ℝ) := by
            rw [← Real.rpow_add hU_pos, ← Real.rpow_add hU_pos]; congr 1; ring
        _ = U := by norm_num
    have hW_e800 : Real.exp 800 ≤ W := by
      have h1 : (Real.exp 1000) ^ (4 / 5 : ℝ) ≤ U ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hU_e1000 (by norm_num)
      rw [← Real.exp_mul] at h1; norm_num at h1; exact h1.trans hW_ge
    set Q : ℕ := ⌊W ^ (1 / 3 : ℝ)⌋₊
    have hW13_ge : Real.exp 200 ≤ W ^ (1 / 3 : ℝ) := by
      have h1 : (Real.exp 800) ^ (1 / 3 : ℝ) ≤ W ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hW_e800 (by norm_num)
      rw [← Real.exp_mul] at h1; exact (Real.exp_le_exp.mpr (by norm_num)).trans h1
    have hQ_ge2 : 2 ≤ Q := Nat.le_floor (by linarith [Real.add_one_le_exp (200 : ℝ)])
    have hQ_le : (Q : ℝ) ≤ W ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hQ_gt_half : W ^ (1 / 3 : ℝ) / 2 ≤ (Q : ℝ) := by
      linarith [Nat.lt_floor_add_one (W ^ (1 / 3 : ℝ)), Real.add_one_le_exp (200 : ℝ)]
    have hQ_le_U13 : (Q : ℝ) ≤ U ^ (1 / 3 : ℝ) :=
      hQ_le.trans (Real.rpow_le_rpow (by positivity)
        (div_le_self hU_pos.le (by exact_mod_cast (show 1 ≤ n₁ * n₂ by nlinarith))) (by norm_num))
    have hS_hyp : ∀ pp ∈ T_nn, pp.1.Prime ∧ pp.2.Prime ∧ Q < pp.1 ∧ Q < pp.2 ∧
        n₁ * pp.1 = n₂ * pp.2 + m / b ∧ U / 2 < ((n₁ * pp.1 : ℕ) : ℝ) ∧ ((n₁ * pp.1 : ℕ) : ℝ) ≤ U := by
      intro pp hpp
      have hppP := Finset.mem_product.mp (Finset.mem_filter.mp hpp).1
      have hfb := (Finset.mem_filter.mp hpp).2
      have hM1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfb).1).1).1).2
      have hM2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hfb).1).1).2).2
      have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp hfb).1).2
      have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
      have h1_lo : U / 2 < ((n₁ * pp.1 : ℕ) : ℝ) := by
        dsimp only [U]; rw [div_div, div_lt_iff₀ (by positivity)]
        have := hM1.1; push_cast at this ⊢; linarith
      have h1_hi : ((n₁ * pp.1 : ℕ) : ℝ) ≤ U := by
        dsimp only [U]; rw [le_div_iff₀ hb_rpos]; have := hM1.2; push_cast at this ⊢; linarith
      have h2_lo : U / 2 < ((n₂ * pp.2 : ℕ) : ℝ) := by
        dsimp only [U]; rw [div_div, div_lt_iff₀ (by positivity)]
        have := hM2.1; push_cast at this ⊢; linarith
      have hQ_lt : ∀ {n p : ℕ}, 1 ≤ n → (n : ℝ) ≤ U ^ (1 / 10 : ℝ) → U / 2 < ((n * p : ℕ) : ℝ) → Q < p := by
        intro n p hn hnU hlo
        suffices (Q : ℝ) < (p : ℝ) by exact_mod_cast this
        have hgap : 2 * U ^ (1 / 3 : ℝ) * U ^ (1 / 10 : ℝ) < U := by
          have h1 : U ^ (1 / 3 : ℝ) * U ^ (1 / 10 : ℝ) = U ^ (13 / 30 : ℝ) := by
            rw [← Real.rpow_add hU_pos]; norm_num
          rw [mul_assoc, h1]
          have h2 : (2 : ℝ) < U ^ (17 / 30 : ℝ) := by
            have := Real.rpow_le_rpow (Real.exp_pos _).le hU_e1000 (by norm_num : (0 : ℝ) ≤ 17 / 30)
            rw [← Real.exp_mul] at this; linarith [Real.add_one_le_exp ((1000 : ℝ) * (17 / 30 : ℝ))]
          have h3 := mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hU_pos (13 / 30 : ℝ))
          rw [← Real.rpow_add hU_pos] at h3; norm_num at h3; linarith
        have hnp : (Q : ℝ) * (n : ℝ) < U / 2 :=
          lt_of_le_of_lt (mul_le_mul hQ_le_U13 hnU (Nat.cast_nonneg _) (by positivity)) (by linarith)
        push_cast at hlo; nlinarith [show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn]
      have hlin : n₁ * pp.1 = n₂ * pp.2 + m / b :=
        Nat.eq_of_mul_eq_mul_left hb_pos (by rw [mul_add, Nat.mul_div_cancel' hb_dvd]; exact heq)
      exact ⟨(hP.1 i_max pp.1 hppP.1).1, (hP.1 i_max pp.2 hppP.2).1,
        hQ_lt hn1_pos hn1_U h1_lo, hQ_lt hn2_pos hn2_U h2_lo, hlin, h1_lo, h1_hi⟩
    have hlin_bd := linear_prime_pair_count_le hn1_pos hn2_pos hr_pos hQ_ge2 hU_pos
      hc12 hc1r hc2r T_nn hS_hyp
    have hQ2_har : (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) ≤ W := by
      have hhar_le := harmonic_le_one_add_log (show 1 ≤ Q ^ 2 by nlinarith)
      have hlogQ2 : 1 + Real.log ((Q ^ 2 : ℕ) : ℝ) ≤ W ^ (1 / 3 : ℝ) := by
        have h1 : Real.log ((Q ^ 2 : ℕ) : ℝ) ≤ 2 * Real.log (W ^ (1 / 3 : ℝ)) := by
          push_cast; rw [Real.log_pow]
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hQ_le) (by norm_num)
        have h2 : Real.log (W ^ (1 / 3 : ℝ)) ≤ (W ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) * 2 := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < W ^ (1 / 3 : ℝ)) (1 / 2 : ℝ))
          rw [Real.log_rpow (by positivity)] at this; linarith
        set z := (W ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ)
        have hz_sq : z ^ 2 = W ^ (1 / 3 : ℝ) := by
          dsimp only [z]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
        have hz_ge5 : 5 ≤ z := by
          have := Real.rpow_le_rpow (Real.exp_pos _).le hW13_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.exp_mul] at this; linarith [Real.add_one_le_exp ((200 : ℝ) * (1 / 2 : ℝ))]
        nlinarith
      calc (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)
          ≤ (W ^ (1 / 3 : ℝ)) ^ 2 * W ^ (1 / 3 : ℝ) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2) (hhar_le.trans hlogQ2)
              (by exact_mod_cast (show (0 : ℚ) ≤ harmonic (Q ^ 2) by unfold harmonic; positivity)) (by positivity)
        _ = W := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]; norm_num
    have hlogQ_ge : Real.log (pilatteH0 ε₁ H) / 5 ≤ Real.log (Q : ℝ) := by
      have hlogH0_U : Real.log (pilatteH0 ε₁ H) ≤ Real.log U :=
        Real.log_le_log (Real.exp_pos _) hU_ge_H0.le
      have h1 : (1 / 4 : ℝ) * Real.log U ≤ Real.log (W ^ (1 / 3 : ℝ)) := by
        rw [Real.log_rpow (by positivity)]
        have h2 : (4 / 5 : ℝ) * Real.log U ≤ Real.log W := by
          simpa [Real.log_rpow hU_pos] using Real.log_le_log (by positivity) hW_ge
        linarith
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h2 := Real.log_le_log (by positivity) hQ_gt_half
      rw [Real.log_div (by positivity) (by norm_num)] at h2
      linarith
    have hnum_le : 4 * (W + 2 + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)) ≤ 12 * W := by
      linarith [Real.add_one_le_exp (800 : ℝ)]
    have hden_ge : (Real.log (pilatteH0 ε₁ H)) ^ 2 / 25 ≤ (Real.log (Q : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hlogQ_ge 2; linarith
    have ht1 : (n₁ : ℝ) / (n₁.totient : ℝ) ≤ 2 := div_totient_subblock_le_two hP hH0_4J hn1_mem
    have ht2 : (n₂ : ℝ) / (n₂.totient : ℝ) ≤ 2 := div_totient_subblock_le_two hP hH0_4J hn2_mem
    have htr : ((m / b : ℕ) : ℝ) / ((m / b).totient : ℝ) ≤ (m : ℝ) / (m.totient : ℝ) :=
      div_totient_dvd_le (Nat.div_dvd_of_dvd hb_dvd) (by omega)
    have hfrac : (4 * (W + 2 + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ))) / (Real.log (Q : ℝ)) ^ 2 ≤
        300 * W / (Real.log (pilatteH0 ε₁ H)) ^ 2 :=
      (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq (by ring)
    have htot_prod : ((n₁ : ℝ) / (n₁.totient : ℝ)) * ((n₂ : ℝ) / (n₂.totient : ℝ)) *
          (((m / b : ℕ) : ℝ) / ((m / b).totient : ℝ)) ≤ 4 * ((m : ℝ) / (m.totient : ℝ)) :=
      mul_le_mul (by nlinarith [show 0 ≤ (n₁ : ℝ) / (n₁.totient : ℝ) by positivity,
        show 0 ≤ (n₂ : ℝ) / (n₂.totient : ℝ) by positivity]) htr (by positivity) (by norm_num)
    calc (T_nn.card : ℝ)
        ≤ (4 * (W + 2 + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ))) / (Real.log (Q : ℝ)) ^ 2 *
            (((n₁ : ℝ) / (n₁.totient : ℝ)) * ((n₂ : ℝ) / (n₂.totient : ℝ)) *
              (((m / b : ℕ) : ℝ) / ((m / b).totient : ℝ))) := by simpa only [mul_assoc] using hlin_bd
      _ ≤ (300 * W / (Real.log (pilatteH0 ε₁ H)) ^ 2) * (4 * ((m : ℝ) / (m.totient : ℝ))) :=
          mul_le_mul hfrac htot_prod (by positivity) (by positivity)
      _ ≤ (2500 * U / (Real.log (pilatteH0 ε₁ H)) ^ 2 * ((m : ℝ) / (m.totient : ℝ))) *
            ((1 : ℝ) / (n₁ : ℝ)) * ((1 : ℝ) / (n₂ : ℝ)) := by
          dsimp only [W]
          have hnn_expr : 0 ≤ U / (Real.log (pilatteH0 ε₁ H)) ^ 2 * ((m : ℝ) / (m.totient : ℝ)) *
              ((1 : ℝ) / (n₁ : ℝ)) * ((1 : ℝ) / (n₂ : ℝ)) := by positivity
          have h1 : (300 * (U / ((n₁ : ℝ) * (n₂ : ℝ))) / (Real.log (pilatteH0 ε₁ H)) ^ 2) *
                (4 * ((m : ℝ) / (m.totient : ℝ))) =
              1200 * (U / (Real.log (pilatteH0 ε₁ H)) ^ 2 * ((m : ℝ) / (m.totient : ℝ)) *
                ((1 : ℝ) / (n₁ : ℝ)) * ((1 : ℝ) / (n₂ : ℝ))) := by ring
          have h2 : (2500 * U / (Real.log (pilatteH0 ε₁ H)) ^ 2 * ((m : ℝ) / (m.totient : ℝ))) *
                ((1 : ℝ) / (n₁ : ℝ)) * ((1 : ℝ) / (n₂ : ℝ)) =
              2500 * (U / (Real.log (pilatteH0 ε₁ H)) ^ 2 * ((m : ℝ) / (m.totient : ℝ)) *
                ((1 : ℝ) / (n₁ : ℝ)) * ((1 : ℝ) / (n₂ : ℝ))) := by ring
          rw [h1, h2]; linarith
  have hSn_sum : ∑ nn ∈ S_n ×ˢ S_n, ((1 : ℝ) / (nn.1 : ℝ)) * ((1 : ℝ) / (nn.2 : ℝ)) ≤
      (pilatteVMax ε₁ H J) ^ (2 * I.card) := by
    rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h1 := sum_inv_subblockProducts_le hP (I_rem.erase i_max)
    have h2 : (pilatteVMax ε₁ H J) ^ (I_rem.erase i_max).card ≤ (pilatteVMax ε₁ H J) ^ I.card :=
      pow_le_pow_right₀ hV_ge1 (Finset.card_le_card ((Finset.erase_subset _ _).trans Finset.sdiff_subset))
    have hnn_s : 0 ≤ ∑ d ∈ S_n, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    calc (∑ d ∈ S_n, (1 : ℝ) / (d : ℝ)) * (∑ d ∈ S_n, (1 : ℝ) / (d : ℝ))
        ≤ (pilatteVMax ε₁ H J) ^ I.card * (pilatteVMax ε₁ H J) ^ I.card :=
          mul_le_mul (h1.trans h2) (h1.trans h2) hnn_s (by positivity)
      _ = (pilatteVMax ε₁ H J) ^ (2 * I.card) := by rw [← pow_add, two_mul]
  calc (F_b.card : ℝ)
      ≤ ∑ nn ∈ S_n ×ˢ S_n, (2500 * U / (Real.log (pilatteH0 ε₁ H)) ^ 2 * ((m : ℝ) / (m.totient : ℝ))) *
          ((1 : ℝ) / (nn.1 : ℝ)) * ((1 : ℝ) / (nn.2 : ℝ)) := hcard_Sn.trans (Finset.sum_le_sum hfiber_nn)
    _ = (2500 * U / (Real.log (pilatteH0 ε₁ H)) ^ 2 * ((m : ℝ) / (m.totient : ℝ))) *
          ∑ nn ∈ S_n ×ˢ S_n, ((1 : ℝ) / (nn.1 : ℝ)) * ((1 : ℝ) / (nn.2 : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (2500 * U / (Real.log (pilatteH0 ε₁ H)) ^ 2 * ((m : ℝ) / (m.totient : ℝ))) *
          (pilatteVMax ε₁ H J) ^ (2 * I.card) := mul_le_mul_of_nonneg_left hSn_sum (by positivity)
    _ = 2500 * (pilatteVMax ε₁ H J) ^ (2 * I.card) * (M : ℝ) / (Real.log (pilatteH0 ε₁ H)) ^ 2 *
          (((1 : ℝ) / (b : ℝ)) * ((m : ℝ) / (m.totient : ℝ))) := by dsimp only [U]; ring

set_option maxHeartbeats 600000 in
/-- **Headline Theorem — Signed Pilatte Lemma C.2 (`pilatte_lemma_c2_signed`):**
For Pilatte parameters, any nonempty `I : Finset (Fin J)`, `M : ℕ` with `H₀ ≤ M`, and ANY
`1`-bounded weights `|c d| ≤ 1`:
`∫ α in (0 : ℝ)..1, ‖Q_c α‖⁴ ≤ (3 * 10^8 * exp 64) * V ^ (4 * I.card) / (M * (log H₀)⁴)`. -/
theorem pilatte_lemma_c2_signed {ε₁ : ℝ} {H J M : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    {I : Finset (Fin J)} (hI : I.Nonempty)
    (hM_lo : pilatteH0 ε₁ H ≤ (M : ℝ))
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1) :
    let P : Fin J → Finset ℕ := fun j => pilattePrimeSet ε₁ H J j.1
    let D_M : Finset ℕ := (subblockProducts P I).filter (fun d : ℕ => (M : ℝ) / 2 < (d : ℝ) ∧ (d : ℝ) ≤ (M : ℝ))
    let Q : ℝ → ℂ := fun α => ∑ d ∈ D_M, ((c d / (d : ℝ) : ℝ) : ℂ) * bvExp ((d : ℝ) * α)
    ∫ α in (0 : ℝ)..1, ‖Q α‖ ^ 4 ≤
      (3 * 10 ^ 8 * Real.exp 64) * (pilatteVMax ε₁ H J) ^ (4 * I.card) /
        ((M : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4) := by
  intro P D_M Q
  obtain ⟨hH0_e, _, hlogH0_1000⟩ := pilatte_H0_large hε hε_le hH hJ
  obtain ⟨hV_ge1, _⟩ := pilatte_VMax_ge_one_and_nonempty hε hε_le hH hJ0 hJ
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hM_lo
  have hD_bounds : ∀ d ∈ D_M, 1 ≤ d ∧ d ≤ M := fun d hd => by
    have h := (Finset.mem_filter.mp hd).2
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by linarith [Real.add_one_le_exp (1000 : ℝ)]
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by linarith
    exact ⟨by exact_mod_cast hd_gt1.le, by exact_mod_cast h.2⟩
  have hpars := parseval_fourth_moment_le hD_bounds hc
  have hdiag : (∑ d ∈ D_M, (1 : ℝ) / (d : ℝ) ^ 2) ^ 2 ≤
      16 / ((M : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4) := by
    have hcard_DM : (D_M.card : ℝ) ≤ (M : ℝ) :=
      by exact_mod_cast (Finset.card_le_card (fun d hd => Finset.mem_Icc.mpr (hD_bounds d hd))).trans (by simp)
    have hsum_le : ∑ d ∈ D_M, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 4 / (M : ℝ) := by
      calc _ ≤ ∑ _d ∈ D_M, (4 : ℝ) / (M : ℝ) ^ 2 := Finset.sum_le_sum fun d hd => by
              have hlo : (M : ℝ) / 2 < (d : ℝ) := (Finset.mem_filter.mp hd).2.1
              have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
              have hsq : (M : ℝ) ^ 2 / 4 ≤ (d : ℝ) ^ 2 := by nlinarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        _ = (D_M.card : ℝ) * (4 / (M : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (4 / (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcard_DM (by positivity)
        _ = 4 / (M : ℝ) := by field_simp [hM_pos.ne']
    have hlog4_le_M : (Real.log (pilatteH0 ε₁ H)) ^ 4 ≤ (M : ℝ) := by
      have h4 := Real.pow_div_factorial_le_exp (Real.log (pilatteH0 ε₁ H)) (by linarith) 5
      have hfac : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num
      rw [hfac, Real.exp_log (lt_of_lt_of_le (Real.exp_pos 1000) hH0_e)] at h4
      have hpow : (Real.log (pilatteH0 ε₁ H)) ^ 4 ≤ (Real.log (pilatteH0 ε₁ H)) ^ 5 / 120 := by
        rw [le_div_iff₀ (by norm_num), pow_succ]
        nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log (pilatteH0 ε₁ H)) 4]
      exact (hpow.trans h4).trans hM_lo
    calc (∑ d ∈ D_M, (1 : ℝ) / (d : ℝ) ^ 2) ^ 2
        ≤ (4 / (M : ℝ)) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_le 2
      _ = 16 / ((M : ℝ) * (M : ℝ)) := by ring
      _ ≤ 16 / ((M : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hlog4_le_M hM_pos.le)
  have hoff : 2 * ∑ m ∈ Finset.Icc 1 M,
        (∑ d₁ ∈ D_M, ∑ d₂ ∈ D_M, if d₁ = d₂ + m then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0) ^ 2 ≤
      (2 * 10 ^ 8 * Real.exp 64) * (pilatteVMax ε₁ H J) ^ (4 * I.card) /
        ((M : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4) := by
    have hterm_m : ∀ m ∈ Finset.Icc 1 M,
        (∑ d₁ ∈ D_M, ∑ d₂ ∈ D_M, if d₁ = d₂ + m then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0) ^ 2 ≤
          ((4 / (M : ℝ) ^ 2) * (2500 * (pilatteVMax ε₁ H J) ^ (2 * I.card) * (M : ℝ) /
            (Real.log (pilatteH0 ε₁ H)) ^ 2)) ^ 2 *
            ((∑ b ∈ m.divisors, (1 : ℝ) / (b : ℝ)) * ((m : ℝ) / (m.totient : ℝ))) ^ 2 := fun m hm => by
      have h1 : (∑ d₁ ∈ D_M, ∑ d₂ ∈ D_M, if d₁ = d₂ + m then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0) ≤
          (4 / (M : ℝ) ^ 2) * (((D_M ×ˢ D_M).filter (fun p : ℕ × ℕ => p.1 = p.2 + m)).card : ℝ) := by
        rw [← Finset.sum_product', ← Finset.sum_filter]
        calc _ ≤ ∑ _p ∈ (D_M ×ˢ D_M).filter (fun p : ℕ × ℕ => p.1 = p.2 + m), (4 / (M : ℝ) ^ 2) :=
              Finset.sum_le_sum fun p hp => by
                have hpM := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                have h1 := (Finset.mem_filter.mp hpM.1).2.1
                have h2 := (Finset.mem_filter.mp hpM.2).2.1
                have hmul : (M : ℝ) ^ 2 / 4 ≤ (p.1 : ℝ) * (p.2 : ℝ) := by nlinarith
                rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; linarith
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h2 := card_diff_subblock_le hε hε_le hH hJ0 hJ hI hM_lo (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
      have h3 : (∑ d₁ ∈ D_M, ∑ d₂ ∈ D_M, if d₁ = d₂ + m then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0) ≤
          ((4 / (M : ℝ) ^ 2) * (2500 * (pilatteVMax ε₁ H J) ^ (2 * I.card) * (M : ℝ) /
            (Real.log (pilatteH0 ε₁ H)) ^ 2)) *
            ((∑ b ∈ m.divisors, (1 : ℝ) / (b : ℝ)) * ((m : ℝ) / (m.totient : ℝ))) :=
        h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
      calc _ ≤ _ ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) h3 2
        _ = _ := by ring
    calc 2 * ∑ m ∈ Finset.Icc 1 M,
            (∑ d₁ ∈ D_M, ∑ d₂ ∈ D_M, if d₁ = d₂ + m then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0) ^ 2
        ≤ 2 * (((4 / (M : ℝ) ^ 2) * (2500 * (pilatteVMax ε₁ H J) ^ (2 * I.card) * (M : ℝ) /
              (Real.log (pilatteH0 ε₁ H)) ^ 2)) ^ 2 *
            ∑ m ∈ Finset.Icc 1 M, ((∑ b ∈ m.divisors, (1 : ℝ) / (b : ℝ)) * ((m : ℝ) / (m.totient : ℝ))) ^ 2) := by
          exact mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum hterm_m).trans_eq (Finset.mul_sum _ _ _).symm) (by norm_num)
      _ ≤ 2 * (((4 / (M : ℝ) ^ 2) * (2500 * (pilatteVMax ε₁ H J) ^ (2 * I.card) * (M : ℝ) /
              (Real.log (pilatteH0 ε₁ H)) ^ 2)) ^ 2 * (Real.exp 64 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_sigma1_div_totient_sq_le M) (by positivity)) (by norm_num)
      _ = (2 * 10 ^ 8 * Real.exp 64) * (pilatteVMax ε₁ H J) ^ (4 * I.card) /
            ((M : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4) := by
          have hpow4 : ((pilatteVMax ε₁ H J) ^ (2 * I.card)) ^ 2 = (pilatteVMax ε₁ H J) ^ (4 * I.card) := by
            rw [← pow_mul]; congr 1; ring
          field_simp [hM_pos.ne', (show Real.log (pilatteH0 ε₁ H) ≠ 0 by linarith)]; rw [← hpow4]; ring
  have hdiag2 : 16 / ((M : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4) ≤
      (10 ^ 8 * Real.exp 64) * (pilatteVMax ε₁ H J) ^ (4 * I.card) /
        ((M : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : (1 : ℝ) ≤ (pilatteVMax ε₁ H J) ^ (4 * I.card) := one_le_pow₀ hV_ge1
    have h2 : (1 : ℝ) ≤ Real.exp 64 := Real.one_le_exp (by norm_num)
    nlinarith
  have hsum_rhs : (10 ^ 8 * Real.exp 64) * (pilatteVMax ε₁ H J) ^ (4 * I.card) /
        ((M : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4) +
      (2 * 10 ^ 8 * Real.exp 64) * (pilatteVMax ε₁ H J) ^ (4 * I.card) /
        ((M : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4) =
      (3 * 10 ^ 8 * Real.exp 64) * (pilatteVMax ε₁ H J) ^ (4 * I.card) /
        ((M : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4) := by ring
  linarith [hpars, hdiag, hdiag2, hoff, hsum_rhs]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `harmonic_le_one_add_log` at `N = 1`. -/
example : (harmonic 1 : ℝ) ≤ 1 + Real.log (1 : ℝ) :=
  harmonic_le_one_add_log le_rfl

end BallotBessel.ChowlaShell
