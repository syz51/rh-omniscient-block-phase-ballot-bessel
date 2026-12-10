/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.CircleMethodSlice
import BallotBessel.ShortExpSum.Main
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte Appendix C — Signed Circle-Method Reduction (`CircleMethodPropC1`, Prop. C.1)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) formalization
of Pilatte (`arXiv:2310.19357`) Appendix C `Proposition C.1` / `TT25` §3.3 with arbitrary
`1`-bounded weights `|c d| ≤ 1` and dilation `1 ≤ h ≤ (log X)^c`:
- `pilatte_prop_c1_mu_signed`: dyadic summation over `M_k = 2^k` covering `(H₀, H)` combining
  `dyadic_circle_method_slice_bound`, `pilatte_lemma_c2_signed`, and `tt25_short_exp_sum_mu_bvExp`,
  yielding `|(1/N') ∑_{d ∈ D_I} (c_d / d) ∑_{N' < n ≤ 2 N'} μ(n) μ(n + h d)| ≤ C * V^{|I|} * (log X)^{-c}`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open OpenAI.PrimeGaps
open HardGapBarrier1.ShellLowerBound
open BallotBessel.PilatteWalks
open BallotBessel.ShortExpSum

noncomputable section

/-! ## Dyadic Summation & Headline Theorem (`pilatte_prop_c1_mu_signed`) -/

set_option maxHeartbeats 900000 in
/-- **Headline Unconditional Signed Proposition C.1 (`pilatte_prop_c1_mu_signed`):**
For Pilatte parameters (`0 < ε₁ ≤ exp(-1201)`, `H ≤ exp((1/2) L^{1/10})`, `exp(L^{99/1000}) ≤ H₀`),
any nonempty `I : Finset (Fin J)`, `1 ≤ h ≤ L^{c_C1}`, `X^{4/10} ≤ N' ≤ X`, and arbitrary `|c d| ≤ 1`:
`|(1 / N') ∑_{d ∈ D_I} (c_d / d) ∑_{N' < n ≤ 2 N'} μ(n) μ(n + h d)| ≤ C_C1 * V^{|I|} * L^{-c_C1}`. -/
theorem pilatte_prop_c1_mu_signed :
    ∃ ε₁_max c_C1 C_C1 X₀ : ℝ, 0 < ε₁_max ∧ ε₁_max ≤ Real.exp (-1201) ∧
      0 < c_C1 ∧ 0 < C_C1 ∧ 16 ≤ X₀ ∧
      ∀ {ε₁ : ℝ} {H J h : ℕ} {X N' : ℝ},
        0 < ε₁ → ε₁ ≤ ε₁_max →
        X₀ ≤ X →
        Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) →
        (H : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ (1 / 10 : ℝ)) →
        Real.exp ((Real.log X) ^ (99 / 1000 : ℝ)) ≤ pilatteH0 ε₁ H →
        1 ≤ J → (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) →
        1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ c_C1 →
        X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
        ∀ {I : Finset (Fin J)}, I.Nonempty →
        ∀ {c : ℕ → ℝ}, (∀ d, |c d| ≤ 1) →
          let P : Fin J → Finset ℕ := fun j => pilattePrimeSet ε₁ H J j.1
          |(1 / N') * ∑ d ∈ subblockProducts P I, (c d / (d : ℝ)) *
            ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
              (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ)| ≤
            C_C1 * (pilatteVMax ε₁ H J) ^ I.card * (Real.log X) ^ (-c_C1) := by
  obtain ⟨c_s, C_s, X_s, hc_s, hC_s, hX_s, hShort⟩ := tt25_short_exp_sum_mu_bvExp
  set ε₁_max : ℝ := min (Real.exp (-1201)) (c_s / 2)
  have hε1m_pos : 0 < ε₁_max := lt_min (Real.exp_pos _) (by positivity)
  have hε1m_le : ε₁_max ≤ Real.exp (-1201) := min_le_left _ _
  set c_C1 : ℝ := min (c_s / 12) (1 / 1000)
  have hc_pos : 0 < c_C1 := lt_min (by positivity) (by norm_num)
  have hc_le_cs : c_C1 ≤ c_s / 12 := min_le_left _ _
  set C₄ : ℝ := 3 * 10 ^ 8 * Real.exp 64
  set C_C1 : ℝ := 1 + 18 + 2 * C₄ * C_s
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      10000 ≤ L ∧
      2 * L ^ c_C1 * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ≤ Real.exp (L ^ (1 / 10 : ℝ)) ∧
      2 * Real.exp (L ^ (1 / 10 : ℝ)) * L ^ c_C1 ≤ Real.exp ((4 / 10 : ℝ) * L) ∧
      32 ≤ Real.exp ((4 / 10 : ℝ) * L) := by
    have h1 := eventually_rpow_mul_exp_neg_rpow_le_one (A := c_C1 + 1) (a := 1 / 10) (c := 1 / 2)
      (by norm_num) (by norm_num)
    have h2 := eventually_rpow_le_mul_rpow (a := 1 / 10) (b := 1) (c := 1 / 5) (by norm_num) (by norm_num)
    have h3 := eventually_rpow_mul_exp_neg_rpow_le_one (A := c_C1 + 1) (a := 1) (c := 1 / 5)
      (by norm_num) (by norm_num)
    filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop (10000 : ℝ)] with L hd1 hr2 hd3 hL10k
    have hL_pos : 0 < L := by linarith
    have h2_le_L : 2 * L ^ c_C1 ≤ L ^ (c_C1 + 1) := by
      rw [Real.rpow_add hL_pos, Real.rpow_one]; nlinarith [Real.rpow_pos_of_pos hL_pos c_C1]
    have hm1 : 2 * L ^ c_C1 * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ≤ Real.exp (L ^ (1 / 10 : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_right hd1 (Real.exp_pos (L ^ (1 / 10 : ℝ))).le
      rw [mul_assoc, ← Real.exp_add, show -(1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) + L ^ (1 / 10 : ℝ) = (1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) by ring,
        one_mul] at ha
      exact (mul_le_mul_of_nonneg_right h2_le_L (Real.exp_pos _).le).trans ha
    have hr2' : L ^ (1 / 10 : ℝ) ≤ (1 / 5 : ℝ) * L := by simpa only [one_div, Real.rpow_one] using hr2
    have hm3 : 2 * L ^ c_C1 ≤ Real.exp ((1 / 5 : ℝ) * L) := by
      have ha := mul_le_mul_of_nonneg_right hd3 (Real.exp_pos ((1 / 5 : ℝ) * L)).le
      rw [Real.rpow_one, mul_assoc, ← Real.exp_add, show -(1 / 5 : ℝ) * L + (1 / 5 : ℝ) * L = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at ha
      exact h2_le_L.trans ha
    have hm2 : 2 * Real.exp (L ^ (1 / 10 : ℝ)) * L ^ c_C1 ≤ Real.exp ((4 / 10 : ℝ) * L) := by
      calc _ = (2 * L ^ c_C1) * Real.exp (L ^ (1 / 10 : ℝ)) := by ring
        _ ≤ Real.exp ((1 / 5 : ℝ) * L) * Real.exp ((1 / 5 : ℝ) * L) :=
            mul_le_mul hm3 (Real.exp_le_exp.mpr hr2') (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp ((4 / 10 : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
    exact ⟨hL10k, hm1, hm2, by linarith [Real.add_one_le_exp ((4 / 10 : ℝ) * L)]⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨ε₁_max, c_C1, C_C1, max (max X_s (Real.exp (max L₀ 10000))) 16,
    hε1m_pos, hε1m_le, hc_pos, by positivity, le_max_right _ _, ?_⟩
  intro ε₁ H J h X N' hε_pos hε_le hX hH_lo hH_hi hH0_lo hJ0 hJ hh hh_le hN'_lo hN'_hi I hI c hc P
  set L : ℝ := Real.log X
  set V : ℝ := pilatteVMax ε₁ H J
  have hX_s_le : X_s ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX_16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hL_ge : max L₀ 10000 ≤ L := by
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) (((le_max_right _ _).trans (le_max_left _ _)).trans hX)
  obtain ⟨hL10k, hm1, hm2, hm4⟩ := hL₀ L ((le_max_left _ _).trans hL_ge)
  have hL_pos : 0 < L := by linarith
  have hε_2000 : ε₁ ≤ 1 / 2000 := by
    have he : (2000 : ℝ) ≤ Real.exp 1201 := by
      have h2 := Real.pow_div_factorial_le_exp (1201 : ℝ) (by norm_num) 2
      have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hfac] at h2; linarith
    have : Real.exp (-1201) ≤ 1 / 2000 := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) he
    exact hε_le.trans (hε1m_le.trans this)
  have hε_cs : ε₁ ≤ c_s / 2 := hε_le.trans (min_le_right _ _)
  obtain ⟨hH0_e, _, hlogH0_1000⟩ := pilatte_H0_large hε_pos hε_2000 hH_lo hJ
  obtain ⟨hV_ge1, _⟩ := pilatte_VMax_ge_one_and_nonempty hε_pos hε_2000 hH_lo hJ0 hJ
  have hH200 : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε₁)))).trans hH_lo
  have hP := pilatte_subselection_primeFamily hε_pos (by linarith) hH200 hJ0 hJ id strictMono_id
  have hN'_ge_exp : Real.exp ((4 / 10 : ℝ) * L) ≤ N' := by
    rw [Real.rpow_def_of_pos hX_pos] at hN'_lo; simpa [L, mul_comm] using hN'_lo
  have hN'_32 : 32 ≤ N' := hm4.trans hN'_ge_exp
  have hN'_pos : 0 < N' := by linarith
  have hH_pos : 0 < H := by
    have : (1 : ℝ) ≤ (H : ℝ) := (Real.one_le_exp (Real.exp_pos _).le).trans hH_lo
    exact_mod_cast (by linarith : (0 : ℝ) < (H : ℝ))
  suffices haux : ∀ (Q : Fin J → Finset ℕ), (∀ j : Fin J, Q j = pilattePrimeSet ε₁ H J j.1) →
      PrimeFamily Q (pilatteH0 ε₁ H) (H : ℝ) (pilatteVMax ε₁ H J) →
      |(1 / N') * ∑ d ∈ subblockProducts Q I, (c d / (d : ℝ)) *
        ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ)| ≤
        C_C1 * (pilatteVMax ε₁ H J) ^ I.card * (Real.log X) ^ (-c_C1) by
    exact haux P (fun _ => rfl) hP
  clear hP P
  intro P hP_eq hP
  -- Dyadic partition of `subblockProducts P I` into slices `(2^k / 2, 2^k]` for `k ∈ Icc k_lo k_hi`
  set k_lo : ℕ := Nat.log 2 ⌊pilatteH0 ε₁ H⌋₊ + 1
  set k_hi : ℕ := Nat.log 2 H + 1
  set K : Finset ℕ := Finset.Icc k_lo k_hi
  let slice : ℕ → Finset ℕ := fun k =>
    (subblockProducts P I).filter (fun d : ℕ => ((2 ^ k : ℕ) : ℝ) / 2 < (d : ℝ) ∧ (d : ℝ) ≤ ((2 ^ k : ℕ) : ℝ))
  have hdisj : Set.PairwiseDisjoint (K : Set ℕ) slice := fun k₁ _ k₂ _ hne =>
    Finset.disjoint_left.mpr fun d hd1 hd2 => by
      have h1 := (Finset.mem_filter.mp hd1).2
      have h2 := (Finset.mem_filter.mp hd2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : (2 ^ k₁ : ℕ) * 2 ≤ 2 ^ k₂ := by
          calc 2 ^ k₁ * 2 = 2 ^ (k₁ + 1) := (pow_succ 2 k₁).symm
            _ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
        have hpow_r : ((2 ^ k₁ : ℕ) : ℝ) ≤ ((2 ^ k₂ : ℕ) : ℝ) / 2 := by
          have : ((2 ^ k₁ : ℕ) : ℝ) * 2 ≤ ((2 ^ k₂ : ℕ) : ℝ) := by exact_mod_cast hpow
          linarith
        linarith
      · have hpow : (2 ^ k₂ : ℕ) * 2 ≤ 2 ^ k₁ := by
          calc 2 ^ k₂ * 2 = 2 ^ (k₂ + 1) := (pow_succ 2 k₂).symm
            _ ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
        have hpow_r : ((2 ^ k₂ : ℕ) : ℝ) ≤ ((2 ^ k₁ : ℕ) : ℝ) / 2 := by
          have : ((2 ^ k₂ : ℕ) : ℝ) * 2 ≤ ((2 ^ k₁ : ℕ) : ℝ) := by exact_mod_cast hpow
          linarith
        linarith
  have hcover : subblockProducts P I = K.biUnion slice := by
    ext d; simp only [Finset.mem_biUnion, slice, Finset.mem_filter]
    constructor
    · intro hd
      obtain ⟨f, hf, rfl⟩ := mem_subblockProducts_iff.mp hd
      obtain ⟨j₀, hj₀⟩ := hI
      have hd_gt_H0 : pilatteH0 ε₁ H < ((∏ j : I, f j : ℕ) : ℝ) := by
        have hp0 : pilatteH0 ε₁ H < (f ⟨j₀, hj₀⟩ : ℝ) := (hP.1 j₀ (f ⟨j₀, hj₀⟩) (hf ⟨j₀, hj₀⟩)).2.1
        have hle : f ⟨j₀, hj₀⟩ ≤ ∏ j : I, f j :=
          Nat.le_of_dvd (Finset.prod_pos fun j _ => (hP.1 j.1 (f j) (hf j)).1.pos)
            (Finset.dvd_prod_of_mem f (Finset.mem_univ (⟨j₀, hj₀⟩ : I)))
        exact lt_of_lt_of_le hp0 (by exact_mod_cast hle)
      have hd_le_H : ((∏ j : I, f j : ℕ) : ℝ) ≤ (H : ℝ) := by
        have hex : ∃ g : Fin J → ℕ, (∀ j, g j ∈ P j) ∧ ∀ j : I, g j.1 = f j := by
          obtain ⟨_, hne⟩ := pilatte_VMax_ge_one_and_nonempty hε_pos hε_2000 hH_lo hJ0 hJ
          refine ⟨fun j => if hj : j ∈ I then f ⟨j, hj⟩ else (hne j).choose, fun j => ?_, fun j => by simp⟩
          by_cases hj : j ∈ I
          · simp only [hj, ↓reduceDIte]; exact hf ⟨j, hj⟩
          · simp only [hj, ↓reduceDIte]; rw [hP_eq j]; exact (hne j).choose_spec
        obtain ⟨g, hg, hgf⟩ := hex
        have hg_pil : ∀ j : Fin J, g j ∈ pilattePrimeSet ε₁ H J j.1 := fun j => by rw [← hP_eq j]; exact hg j
        have hsub_le : ∏ j : I, f j ≤ ∏ j : Fin J, g j := by
          calc ∏ j : I, f j = ∏ j ∈ I, g j := by
                rw [← Finset.prod_attach I (fun j => g j)]; exact Finset.prod_congr rfl fun j _ => (hgf j).symm
            _ ≤ ∏ j : Fin J, g j :=
                Nat.le_of_dvd (Finset.prod_pos fun j _ => (hP.1 j (g j) (hg j)).1.pos)
                  (Finset.prod_dvd_prod_of_subset I Finset.univ g (Finset.subset_univ I))
        exact (by exact_mod_cast hsub_le : ((∏ j : I, f j : ℕ) : ℝ) ≤ ((∏ j : Fin J, g j : ℕ) : ℝ)).trans
          (by simpa [Nat.cast_prod] using (pilatte_lemma_2_3_b hε_pos (by linarith) hH200 hJ0 hJ g hg_pil).1.le)
      have hd_ge2 : 2 ≤ ∏ j : I, f j := by
        have : (2 : ℝ) < ((∏ j : I, f j : ℕ) : ℝ) := lt_trans (by linarith [Real.add_one_le_exp (1000 : ℝ)]) hd_gt_H0
        exact_mod_cast this.le
      set d0 : ℕ := ∏ j : I, f j
      set kd : ℕ := Nat.log 2 (d0 - 1) + 1
      have hkd_mem : kd ∈ K := by
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have hfl_le : ⌊pilatteH0 ε₁ H⌋₊ ≤ d0 - 1 := by
            have hlt : ⌊pilatteH0 ε₁ H⌋₊ < d0 :=
              (Nat.floor_lt (Real.exp_pos _).le).mpr hd_gt_H0
            omega
          exact Nat.add_le_add_right (Nat.log_mono_right hfl_le) 1
        · have hd_le : d0 - 1 ≤ H := by
            have : d0 ≤ H := by exact_mod_cast hd_le_H
            omega
          exact Nat.add_le_add_right (Nat.log_mono_right hd_le) 1
      have hlo_d : ((2 ^ kd : ℕ) : ℝ) / 2 < (d0 : ℝ) := by
        have h1 : 2 ^ (Nat.log 2 (d0 - 1)) ≤ d0 - 1 := Nat.pow_log_le_self 2 (by omega)
        have h2 : 2 ^ kd = 2 * 2 ^ (Nat.log 2 (d0 - 1)) := pow_succ' 2 _
        have h3 : 2 ^ (Nat.log 2 (d0 - 1)) < d0 := by omega
        have h3r : ((2 ^ (Nat.log 2 (d0 - 1)) : ℕ) : ℝ) < (d0 : ℝ) := by exact_mod_cast h3
        rw [h2]; push_cast at h3r ⊢; linarith
      have hhi_d : (d0 : ℝ) ≤ ((2 ^ kd : ℕ) : ℝ) := by
        have h1 : d0 - 1 < 2 ^ kd := Nat.lt_pow_succ_log_self (by norm_num) (d0 - 1)
        have h2 : d0 ≤ 2 ^ kd := by omega
        exact_mod_cast h2
      exact ⟨kd, hkd_mem, hd, hlo_d, hhi_d⟩
    · rintro ⟨_, _, hd, _, _⟩; exact hd
  -- Bound `∑_{k ∈ K} V_{slice k} ≤ V ^ I.card` and `K.card ≤ 3 * Real.log H`
  have hsum_V : ∑ k ∈ K, ∑ d ∈ slice k, (1 : ℝ) / (d : ℝ) ≤ V ^ I.card := by
    rw [← Finset.sum_biUnion hdisj, ← hcover]
    exact sum_inv_subblockProducts_le hP I
  have hlogH_pos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) (by
    have := Real.log_le_log (Real.exp_pos _) hH_lo; rwa [Real.log_exp] at this)
  have hlogH_ge1000 : 1000 ≤ Real.log (H : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hH_lo; rw [Real.log_exp] at h1
    have h2 : (1000 : ℝ) ≤ 1000 / ε₁ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith [Real.add_one_le_exp (1000 / ε₁ ^ 2)]
  have hlogH_le : Real.log (H : ℝ) ≤ (1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) := by
    have := Real.log_le_log (by exact_mod_cast hH_pos) hH_hi; rwa [Real.log_exp] at this
  have hK_card : (K.card : ℝ) ≤ 3 * Real.log (H : ℝ) := by
    have hle : K.card ≤ Nat.log 2 H + 2 := by
      dsimp only [K, k_hi]; rw [Nat.card_Icc]; omega
    have hlog2_le : (Nat.log 2 H : ℝ) ≤ 2 * Real.log (H : ℝ) := by
      have hpow : ((2 ^ Nat.log 2 H : ℕ) : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hH_pos.ne'
      have hl := Real.log_le_log (by positivity) hpow
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 H)]
    have hcard_r : (K.card : ℝ) ≤ (Nat.log 2 H : ℝ) + 2 := by exact_mod_cast hle
    linarith
  -- Choose `ε` cleanly for every slice
  set ε : ℝ := V ^ I.card / (Real.log (pilatteH0 ε₁ H) * L ^ (c_s / 6))
  have hε_sl_pos : 0 < ε := by positivity
  -- Apply `dyadic_circle_method_slice_bound` + `pilatte_lemma_c2_signed` + `hShort` on each `k ∈ K`
  have hslice_bd : ∀ k ∈ K,
      |(1 / N') * ∑ d ∈ slice k, (c d / (d : ℝ)) *
        ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ)| ≤
        (L ^ (-c_C1)) * (∑ d ∈ slice k, (1 : ℝ) / (d : ℝ)) + 6 * ε +
        (2 * C₄ * C_s * L ^ (-c_C1)) * (∑ d ∈ slice k, (1 : ℝ) / (d : ℝ)) := fun k hk => by
    set M_k : ℕ := 2 ^ k
    have hMk_pos : 1 ≤ M_k := Nat.one_le_pow k 2 (by norm_num)
    have hMk_lo : pilatteH0 ε₁ H ≤ (M_k : ℝ) := by
      have hk1 : Nat.log 2 ⌊pilatteH0 ε₁ H⌋₊ + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlt : ⌊pilatteH0 ε₁ H⌋₊ < 2 ^ k :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) hk1)
      have hfl : pilatteH0 ε₁ H < (⌊pilatteH0 ε₁ H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hnat : (⌊pilatteH0 ε₁ H⌋₊ : ℝ) + 1 ≤ (M_k : ℝ) := by exact_mod_cast hlt
      linarith
    have hMk_hi : (M_k : ℝ) ≤ 2 * (H : ℝ) := by
      have hk2 : k ≤ Nat.log 2 H + 1 := (Finset.mem_Icc.mp hk).2
      have hpow : 2 ^ k ≤ 2 * H := by
        calc 2 ^ k ≤ 2 ^ (Nat.log 2 H + 1) := Nat.pow_le_pow_right (by norm_num) hk2
          _ = 2 * 2 ^ Nat.log 2 H := by rw [pow_succ']
          _ ≤ 2 * H := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hH_pos.ne')
      exact_mod_cast hpow
    have hD_bounds : ∀ d ∈ slice k, 1 ≤ d ∧ d ≤ M_k := fun d hd => by
      have h := (Finset.mem_filter.mp hd).2
      have hM2 : (2 : ℝ) ≤ (M_k : ℝ) := le_trans (by linarith [Real.add_one_le_exp (1000 : ℝ)]) hMk_lo
      exact ⟨by exact_mod_cast (show (1 : ℝ) ≤ (d : ℝ) by linarith), by exact_mod_cast h.2⟩
    have hQ4 := pilatte_lemma_c2_signed hε_pos hε_2000 hH_lo hJ0 hJ hI hMk_lo hc
    have hPfun : (fun j : Fin J => pilattePrimeSet ε₁ H J j.1) = P := funext fun j => (hP_eq j).symm
    rw [hPfun] at hQ4
    have hhMk_lo : Real.exp (L ^ ((1 - (1 / 100 : ℝ)) / 10)) ≤ ((h * M_k : ℕ) : ℝ) := by
      have h1 : Real.exp (L ^ (99 / 1000 : ℝ)) ≤ (M_k : ℝ) := hH0_lo.trans hMk_lo
      have h2 : (M_k : ℝ) ≤ ((h * M_k : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left M_k hh
      rw [show (1 - (1 / 100 : ℝ)) / 10 = 99 / 1000 by norm_num]
      exact h1.trans h2
    have hhMk_hi : ((h * M_k : ℕ) : ℝ) ≤ Real.exp (L ^ (1 / 10 : ℝ)) := by
      push_cast
      calc (h : ℝ) * (M_k : ℝ) ≤ L ^ c_C1 * (2 * (H : ℝ)) :=
            mul_le_mul hh_le hMk_hi (Nat.cast_nonneg _) (by positivity)
        _ ≤ L ^ c_C1 * (2 * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_hi (by norm_num)) (by positivity)
        _ = 2 * L ^ c_C1 * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) := by ring
        _ ≤ Real.exp (L ^ (1 / 10 : ℝ)) := hm1
    have hExp : ∀ α : ℝ, (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        ‖((1 / ((h * M_k : ℕ) : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc 1 (h * M_k),
          (ArithmeticFunction.moebius (n + m) : ℂ) * bvExp ((m : ℝ) * α)‖ ≤
        C_s * L ^ (-c_s) := fun α =>
      hShort (1 / 100) (by norm_num) le_rfl X hX_s_le N' hN'_lo hN'_hi (h * M_k) hhMk_lo hhMk_hi α
    have hstep := dyadic_circle_method_slice_bound hh hMk_pos hN'_32 hε_sl_pos (by positivity)
      hD_bounds hc hQ4 hExp
    set V_k : ℝ := ∑ d ∈ slice k, (1 : ℝ) / (d : ℝ)
    have hVk_nn : 0 ≤ V_k := Finset.sum_nonneg fun _ _ => by positivity
    -- Bound Term 1: `2 * (h * M_k) / N' ≤ L ^ (-c_C1)`
    have ht1 : 2 * ((h * M_k : ℕ) : ℝ) / N' ≤ L ^ (-c_C1) := by
      rw [Real.rpow_neg hL_pos.le, ← one_div, div_le_div_iff₀ hN'_pos (by positivity), one_mul]
      calc 2 * ((h * M_k : ℕ) : ℝ) * L ^ c_C1
          ≤ 2 * Real.exp (L ^ (1 / 10 : ℝ)) * L ^ c_C1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhMk_hi (by norm_num)) (by positivity)
        _ ≤ Real.exp ((4 / 10 : ℝ) * L) := hm2
        _ ≤ N' := hN'_ge_exp
    -- Bound Term 3: exact cancellation of `M_k`, `V^{4|I|}`, `(log H₀)^4`!
    have hMk_rpos : (0 : ℝ) < (M_k : ℝ) := Nat.cast_pos.mpr hMk_pos
    have hV_pow_pos : 0 < V ^ I.card := pow_pos (by linarith) _
    have ht3_eq : (2 * V_k * ((h * M_k : ℕ) : ℝ) *
          (C₄ * V ^ (4 * I.card) / ((M_k : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4)) / ε ^ 4) *
          (C_s * L ^ (-c_s)) =
        (2 * C₄ * C_s * ((h : ℝ) * L ^ (-(c_s / 3)))) * V_k := by
      have hpow4 : (V ^ I.card) ^ 4 = V ^ (4 * I.card) := by rw [← pow_mul, mul_comm]
      have hL4 : (L ^ (c_s / 6)) ^ 4 * L ^ (-c_s) = L ^ (-(c_s / 3)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; congr 1; ring
      dsimp only [ε]
      rw [Nat.cast_mul, div_pow, mul_pow, hpow4]
      have h1 : (2 * V_k * ((h : ℝ) * (M_k : ℝ)) *
          (C₄ * V ^ (4 * I.card) / ((M_k : ℝ) * Real.log (pilatteH0 ε₁ H) ^ 4)) /
          (V ^ (4 * I.card) / (Real.log (pilatteH0 ε₁ H) ^ 4 * (L ^ (c_s / 6)) ^ 4))) *
          (C_s * L ^ (-c_s)) =
        2 * C₄ * C_s * (h : ℝ) * ((L ^ (c_s / 6)) ^ 4 * L ^ (-c_s)) * V_k := by
        have hV4_ne : V ^ (4 * I.card) ≠ 0 := (pow_pos (by linarith : 0 < V) _).ne'
        have hlog4_ne : Real.log (pilatteH0 ε₁ H) ^ 4 ≠ 0 := (pow_pos (by linarith : 0 < Real.log (pilatteH0 ε₁ H)) 4).ne'
        generalize V ^ (4 * I.card) = v4 at hV4_ne ⊢
        generalize Real.log (pilatteH0 ε₁ H) ^ 4 = lg4 at hlog4_ne ⊢
        generalize (L ^ (c_s / 6)) ^ 4 = lf4
        field_simp [hMk_rpos.ne', hV4_ne, hlog4_ne]
      rw [h1, hL4]; ring
    have hh_L : (h : ℝ) * L ^ (-(c_s / 3)) ≤ L ^ (-c_C1) := by
      calc (h : ℝ) * L ^ (-(c_s / 3)) ≤ L ^ c_C1 * L ^ (-(c_s / 3)) :=
            mul_le_mul_of_nonneg_right hh_le (by positivity)
        _ = L ^ (c_C1 - c_s / 3) := by rw [← Real.rpow_add hL_pos, sub_eq_add_neg]
        _ ≤ L ^ (-c_C1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have ht3 : (2 * V_k * ((h * M_k : ℕ) : ℝ) *
          (C₄ * V ^ (4 * I.card) / ((M_k : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4)) / ε ^ 4) *
          (C_s * L ^ (-c_s)) ≤ (2 * C₄ * C_s * L ^ (-c_C1)) * V_k := by
      rw [ht3_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_L (by positivity)) hVk_nn
    have ht1_v : (2 * ((h * M_k : ℕ) : ℝ) / N') * V_k ≤ L ^ (-c_C1) * V_k :=
      mul_le_mul_of_nonneg_right ht1 hVk_nn
    have hstep' : |(1 / N') * ∑ d ∈ slice k, (c d / (d : ℝ)) *
          ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ)| ≤
        2 * ((h * M_k : ℕ) : ℝ) / N' * V_k + 6 * ε +
        2 * V_k * ((h * M_k : ℕ) : ℝ) *
          (C₄ * V ^ (4 * I.card) / ((M_k : ℝ) * (Real.log (pilatteH0 ε₁ H)) ^ 4)) / ε ^ 4 *
          (C_s * L ^ (-c_s)) := hstep
    linarith [hstep', ht1_v, ht3]
  -- Sum over all dyadic slices `k ∈ K`
  have hsum_split : (1 / N') * ∑ d ∈ subblockProducts P I, (c d / (d : ℝ)) *
        ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ) =
      ∑ k ∈ K, (1 / N') * ∑ d ∈ slice k, (c d / (d : ℝ)) *
        ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ) := by
    rw [hcover, Finset.sum_biUnion hdisj, Finset.mul_sum]
  -- Bound Term 2 sum: `K.card * (6 * ε) ≤ 18 * V^{|I|} * L^{-c_C1}`
  have hK_eps : (K.card : ℝ) * (6 * ε) ≤ 18 * V ^ I.card * L ^ (-c_C1) := by
    have hrat : Real.log (H : ℝ) / Real.log (pilatteH0 ε₁ H) ≤ L ^ (c_s / 20) := by
      rw [pilatteH0, Real.log_exp]
      have hdiv : Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (1 - ε₁) = (Real.log (H : ℝ)) ^ ε₁ := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hlogH_pos _).ne', ← Real.rpow_add hlogH_pos]
        simp
      rw [hdiv]
      calc (Real.log (H : ℝ)) ^ ε₁ ≤ (L ^ (1 / 10 : ℝ)) ^ ε₁ :=
            Real.rpow_le_rpow hlogH_pos.le (hlogH_le.trans (by nlinarith [Real.rpow_pos_of_pos hL_pos (1 / 10 : ℝ)])) hε_pos.le
        _ = L ^ (ε₁ / 10) := by rw [← Real.rpow_mul hL_pos.le]; congr 1; ring
        _ ≤ L ^ (c_s / 20) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hexp_comb : L ^ (c_s / 20) * L ^ (-(c_s / 6)) ≤ L ^ (-c_C1) := by
      rw [← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc (K.card : ℝ) * (6 * ε)
        ≤ (3 * Real.log (H : ℝ)) * (6 * ε) := mul_le_mul_of_nonneg_right hK_card (by positivity)
      _ = 18 * V ^ I.card * ((Real.log (H : ℝ) / Real.log (pilatteH0 ε₁ H)) * L ^ (-(c_s / 6))) := by
          dsimp only [ε]; rw [Real.rpow_neg hL_pos.le]; ring
      _ ≤ 18 * V ^ I.card * (L ^ (c_s / 20) * L ^ (-(c_s / 6))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrat (by positivity)) (by positivity)
      _ ≤ 18 * V ^ I.card * L ^ (-c_C1) :=
          mul_le_mul_of_nonneg_left hexp_comb (by positivity)
  rw [hsum_split]
  calc |∑ k ∈ K, (1 / N') * ∑ d ∈ slice k, (c d / (d : ℝ)) *
          ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ)|
      ≤ ∑ k ∈ K, |(1 / N') * ∑ d ∈ slice k, (c d / (d : ℝ)) *
          ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ K, ((L ^ (-c_C1)) * (∑ d ∈ slice k, (1 : ℝ) / (d : ℝ)) + 6 * ε +
          (2 * C₄ * C_s * L ^ (-c_C1)) * (∑ d ∈ slice k, (1 : ℝ) / (d : ℝ))) :=
        Finset.sum_le_sum hslice_bd
    _ = (1 + 2 * C₄ * C_s) * L ^ (-c_C1) * (∑ k ∈ K, ∑ d ∈ slice k, (1 : ℝ) / (d : ℝ)) +
          (K.card : ℝ) * (6 * ε) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (1 + 2 * C₄ * C_s) * L ^ (-c_C1) * V ^ I.card + 18 * V ^ I.card * L ^ (-c_C1) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_V (by positivity)) hK_eps
    _ = C_C1 * V ^ I.card * L ^ (-c_C1) := by dsimp only [C_C1]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `pilatte_prop_c1_mu_signed` yields positive `ε₁_max, c_C1, C_C1` and `X₀ ≥ 16`. -/
example : ∃ ε₁_max c_C1 C_C1 X₀ : ℝ, 0 < ε₁_max ∧ ε₁_max ≤ Real.exp (-1201) ∧
    0 < c_C1 ∧ 0 < C_C1 ∧ 16 ≤ X₀ := by
  obtain ⟨ε₁_max, c_C1, C_C1, X₀, h1, h2, h3, h4, h5, _⟩ := pilatte_prop_c1_mu_signed
  exact ⟨ε₁_max, c_C1, C_C1, X₀, h1, h2, h3, h4, h5⟩

end BallotBessel.ChowlaShell
