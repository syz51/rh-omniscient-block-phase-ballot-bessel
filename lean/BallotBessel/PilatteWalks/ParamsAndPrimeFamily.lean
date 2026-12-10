/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.PilatteWalks.MertensInterval
import BallotBessel.PilatteWalks.PrimeFamily

/-!
# Pilatte §2.1 Parameters, Lemma 2.3, & Prime-Product Families (`TT25` §3.1)

Pure-Mathlib (`Bucket B = 0`) formalization of Pilatte (`arXiv:2310.19357`) §2.1 (`Notation 2.1`,
`Definition 2.2`, `Lemma 2.3`) and Tao–Teräväinen (`arXiv:2512.01739` §3.1) prime-product families
`D = {p₁ ··· p_{J'} : p_k ∈ P_{i_k}}` for arbitrary sub-selections `1 ≤ i₁ < ··· < i_{J'} ≤ J`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Finset Real

namespace BallotBessel.PilatteWalks

/-! ## Part 1: Pilatte §2.1 Definitions & Helpers -/

/-- Pilatte `H₀ := exp((log H)^{1 - ε₁})` (`Notation 2.1`). -/
noncomputable def pilatteH0 (ε₁ : ℝ) (H : ℕ) : ℝ :=
  Real.exp ((Real.log (H : ℝ)) ^ (1 - ε₁))

/-- Pilatte `ρ := exp(ε₁ log(log H) / (2 J))` (`Definition 2.2`). -/
noncomputable def pilatteRho (ε₁ : ℝ) (H J : ℕ) : ℝ :=
  Real.exp (ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ)))

/-- Lower real endpoint of prime block `P_j` (`0 ≤ j < J`): `exp(ρ^(2j) log H₀)`. -/
noncomputable def pilatteBlockLo (ε₁ : ℝ) (H J j : ℕ) : ℝ :=
  Real.exp (pilatteRho ε₁ H J ^ (2 * j) * Real.log (pilatteH0 ε₁ H))

/-- Upper real endpoint of prime block `P_j` (`0 ≤ j < J`): `exp(ρ^(2j+1) log H₀)`. -/
noncomputable def pilatteBlockHi (ε₁ : ℝ) (H J j : ℕ) : ℝ :=
  Real.exp (pilatteRho ε₁ H J ^ (2 * j + 1) * Real.log (pilatteH0 ε₁ H))

/-- Pilatte prime block `P_j` (`0 ≤ j < J`, `Definition 2.2`). -/
noncomputable def pilattePrimeSet (ε₁ : ℝ) (H J j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 H).filter fun p =>
    p.Prime ∧ pilatteBlockLo ε₁ H J j < (p : ℝ) ∧ (p : ℝ) < pilatteBlockHi ε₁ H J j

/-- Reciprocal prime sum `V_j := ∑_{p ∈ P_j} 1 / p` (`Definition 2.2`). -/
noncomputable def pilatteVj (ε₁ : ℝ) (H J j : ℕ) : ℝ :=
  ∑ p ∈ pilattePrimeSet ε₁ H J j, (1 : ℝ) / (p : ℝ)

/-- Maximum reciprocal sum `V := max_{0 ≤ j < J} V_j` (or `0` if `J = 0`). -/
noncomputable def pilatteVMax (ε₁ : ℝ) (H J : ℕ) : ℝ :=
  if hJ : 0 < J then (Finset.range J).sup' ⟨0, mem_range.mpr hJ⟩ (pilatteVj ε₁ H J) else 0

lemma pilatteRho_ge_of_J_le {ε₁ : ℝ} {H J : ℕ}
    (hε : 0 < ε₁) (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) :
    Real.exp (1 / (2 * ε₁)) ≤ pilatteRho ε₁ H J := by
  unfold pilatteRho
  apply Real.exp_le_exp.mpr
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma pilatteRho_ge20 {ε₁ : ℝ} {H J : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 10) (hJ0 : 1 ≤ J)
    (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) :
    20 ≤ pilatteRho ε₁ H J := by
  have h1 := pilatteRho_ge_of_J_le hε hJ0 hJ
  have h5 : (5 : ℝ) ≤ 1 / (2 * ε₁) := by rw [le_div_iff₀ (by positivity)]; linarith
  have he5 : (20 : ℝ) ≤ Real.exp 5 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 5]
  exact le_trans he5 (le_trans (Real.exp_le_exp.mpr h5) h1)

lemma pilatteRho_pow_2J {ε₁ : ℝ} {H J : ℕ} (hH : 3 ≤ H) (hJ0 : 1 ≤ J) :
    pilatteRho ε₁ H J ^ (2 * J) = (Real.log (H : ℝ)) ^ ε₁ := by
  unfold pilatteRho
  rw [← Real.exp_nat_mul]
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hJ_ne : (J : ℝ) ≠ 0 := by positivity
  have hexp : ((2 * J : ℕ) : ℝ) * (ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ))) =
      ε₁ * Real.log (Real.log (H : ℝ)) := by push_cast; field_simp
  rw [hexp, mul_comm, ← Real.rpow_def_of_pos hlogH_pos]

lemma pilatte_H_ge16 {ε₁ : ℝ} {H : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 20)
    (hH : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ)) : 16 ≤ H := by
  have h200 : (4 : ℝ) ≤ 200 / ε₁ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have he4 : (16 : ℝ) ≤ Real.exp (Real.exp 4) := by
    have h' : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have h'' : (16 : ℝ) ≤ Real.exp 5 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 5]
    exact le_trans h'' (Real.exp_le_exp.mpr h')
  have hle : (16 : ℝ) ≤ (H : ℝ) :=
    le_trans he4 (le_trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h200)) hH)
  exact_mod_cast hle

lemma pilatteBlockHi_lt_H {ε₁ : ℝ} {H J j : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 10) (hH : 16 ≤ H) (hJ0 : 1 ≤ J)
    (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) (hj : j < J) :
    pilatteBlockHi ε₁ H J j < (H : ℝ) := by
  have hρ_gt1 : 1 < pilatteRho ε₁ H J := by linarith [pilatteRho_ge20 hε hε_le hJ0 hJ]
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hlogH0 : Real.log (pilatteH0 ε₁ H) = (Real.log (H : ℝ)) ^ (1 - ε₁) := Real.log_exp _
  have hlogH0_pos : 0 < Real.log (pilatteH0 ε₁ H) := by rw [hlogH0]; positivity
  unfold pilatteBlockHi
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (H : ℝ))]
  apply Real.exp_lt_exp.mpr
  have hpow_lt : pilatteRho ε₁ H J ^ (2 * j + 1) < pilatteRho ε₁ H J ^ (2 * J) :=
    pow_lt_pow_right₀ hρ_gt1 (by omega)
  have hprod : pilatteRho ε₁ H J ^ (2 * J) * Real.log (pilatteH0 ε₁ H) = Real.log (H : ℝ) := by
    rw [pilatteRho_pow_2J (by omega) hJ0, hlogH0, ← Real.rpow_add hlogH_pos]; norm_num
  nlinarith

lemma pilatteH0_le_blockLo {ε₁ : ℝ} {H J j : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 10) (hH : 16 ≤ H) (hJ0 : 1 ≤ J)
    (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) :
    pilatteH0 ε₁ H ≤ pilatteBlockLo ε₁ H J j := by
  have hρ_gt1 : 1 < pilatteRho ε₁ H J := by linarith [pilatteRho_ge20 hε hε_le hJ0 hJ]
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hlogH0_pos : 0 < Real.log (pilatteH0 ε₁ H) := by rw [pilatteH0, Real.log_exp]; positivity
  calc pilatteH0 ε₁ H = Real.exp (1 * Real.log (pilatteH0 ε₁ H)) := by
        rw [one_mul, Real.exp_log (show 0 < pilatteH0 ε₁ H from Real.exp_pos _)]
    _ ≤ pilatteBlockLo ε₁ H J j :=
        Real.exp_le_exp.mpr (by nlinarith [one_le_pow₀ hρ_gt1.le (n := 2 * j)])

/-! ## Part 2: Pilatte Lemma 2.3 (a)–(d) -/

/-- Pilatte Lemma 2.3(a): disjoint prime blocks inside `(H₀, H)`. -/
theorem pilatte_lemma_2_3_a {ε₁ : ℝ} {H J : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 20)
    (hH : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) :
    (∀ j₁ < J, ∀ j₂ < J, j₁ ≠ j₂ →
      Disjoint (pilattePrimeSet ε₁ H J j₁) (pilattePrimeSet ε₁ H J j₂)) ∧
    (∀ j < J, ∀ p ∈ pilattePrimeSet ε₁ H J j,
      p.Prime ∧ pilatteH0 ε₁ H < (p : ℝ) ∧ (p : ℝ) < (H : ℝ)) := by
  have hH16 := pilatte_H_ge16 hε hε_le hH
  have hρ_gt1 : 1 < pilatteRho ε₁ H J := by linarith [pilatteRho_ge20 hε (by linarith) hJ0 hJ]
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hlogH0_pos : 0 < Real.log (pilatteH0 ε₁ H) := by rw [pilatteH0, Real.log_exp]; positivity
  constructor
  · intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [pilattePrimeSet, mem_filter] at hp₁ hp₂
    have hmono : ∀ a b : ℕ, a < b → pilatteBlockHi ε₁ H J a ≤ pilatteBlockLo ε₁ H J b := by
      intro a b hab
      unfold pilatteBlockHi pilatteBlockLo
      apply Real.exp_le_exp.mpr
      have := pow_le_pow_right₀ hρ_gt1.le (show 2 * a + 1 ≤ 2 * b by omega)
      nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hmono j₁ j₂ hlt, hp₁.2.2.2, hp₂.2.2.1]
    · linarith [hmono j₂ j₁ hgt, hp₂.2.2.2, hp₁.2.2.1]
  · intro j hj p hp
    simp only [pilattePrimeSet, mem_filter] at hp
    have hlo := pilatteH0_le_blockLo (j := j) hε (by linarith) hH16 hJ0 hJ
    have hhi := pilatteBlockHi_lt_H hε (by linarith) hH16 hJ0 hJ hj
    exact ⟨hp.2.1, lt_of_le_of_lt hlo hp.2.2.1, lt_trans hp.2.2.2 hhi⟩

/-- Pilatte Lemma 2.3(b): `p_1 ··· p_J < H` and `p_1 ··· p_i < p_{i+1}^{1/10}`. -/
theorem pilatte_lemma_2_3_b {ε₁ : ℝ} {H J : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 20)
    (hH : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (f : Fin J → ℕ) (hf : ∀ j : Fin J, f j ∈ pilattePrimeSet ε₁ H J j.1) :
    (∏ j : Fin J, (f j : ℝ)) < (H : ℝ) ∧
    ∀ i : Fin J, (∏ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < i.1), (f j : ℝ)) <
      (f i : ℝ) ^ (1 / 10 : ℝ) := by
  have hH16 := pilatte_H_ge16 hε hε_le hH
  have hρ20 := pilatteRho_ge20 hε (by linarith) hJ0 hJ
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hlogH0_eq : Real.log (pilatteH0 ε₁ H) = (Real.log (H : ℝ)) ^ (1 - ε₁) := Real.log_exp _
  have hlogH0_pos : 0 < Real.log (pilatteH0 ε₁ H) := by rw [hlogH0_eq]; positivity
  have hgeom_sum : ∀ m : ℕ, ∑ k ∈ range m, pilatteRho ε₁ H J ^ (2 * k + 1) ≤
      pilatteRho ε₁ H J ^ (2 * m) / 10 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hpow1 : pilatteRho ε₁ H J ^ (2 * k + 1) =
          pilatteRho ε₁ H J ^ (2 * k) * pilatteRho ε₁ H J := pow_succ _ _
      have hpow2 : pilatteRho ε₁ H J ^ (2 * (k + 1)) =
          pilatteRho ε₁ H J ^ (2 * k) * pilatteRho ε₁ H J ^ 2 := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      have hnn : 0 ≤ pilatteRho ε₁ H J ^ (2 * k) := by positivity
      have hquad : 1 + 10 * pilatteRho ε₁ H J ≤ pilatteRho ε₁ H J ^ 2 := by nlinarith
      have hstep : pilatteRho ε₁ H J ^ (2 * k) * (1 + 10 * pilatteRho ε₁ H J) ≤
          pilatteRho ε₁ H J ^ (2 * k) * pilatteRho ε₁ H J ^ 2 :=
        mul_le_mul_of_nonneg_left hquad hnn
      linarith
  have hprod_le : ∀ m : ℕ, m ≤ J →
      (∏ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < m), (f j : ℝ)) <
        Real.exp (pilatteRho ε₁ H J ^ (2 * m) / 10 * Real.log (pilatteH0 ε₁ H)) := by
    intro m hm
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
    · simp only [Nat.not_lt_zero, filter_false, prod_empty]
      rw [← Real.exp_zero]; apply Real.exp_lt_exp.mpr; positivity
    · have hprod_lt : (∏ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < m), (f j : ℝ)) <
          ∏ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < m), pilatteBlockHi ε₁ H J j.1 := by
        have hpos_f : ∀ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < m), (0 : ℝ) < (f j : ℝ) :=
          fun j _ => by exact_mod_cast (mem_filter.mp (hf j)).2.1.pos
        have hpos_hi : ∀ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < m),
            0 < pilatteBlockHi ε₁ H J j.1 := fun _ _ => Real.exp_pos _
        rw [← Real.log_lt_log_iff (Finset.prod_pos hpos_f) (Finset.prod_pos hpos_hi),
            Real.log_prod (fun j hj => (hpos_f j hj).ne'),
            Real.log_prod (fun j hj => (hpos_hi j hj).ne')]
        refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, by simp [hm0]⟩ fun j hj => ?_
        exact Real.log_lt_log (hpos_f j hj) (mem_filter.mp (hf j)).2.2.2
      have heq_exp : (∏ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < m),
            pilatteBlockHi ε₁ H J j.1) =
          Real.exp ((∑ k ∈ range m, pilatteRho ε₁ H J ^ (2 * k + 1)) *
            Real.log (pilatteH0 ε₁ H)) := by
        unfold pilatteBlockHi
        rw [← Real.exp_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
        · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          have hkm : k < m := mem_range.mp hk
          exact ⟨⟨k, by omega⟩, by simp [hkm], rfl⟩
        · intro _ _; rfl
      rw [heq_exp] at hprod_lt
      exact lt_of_lt_of_le hprod_lt (Real.exp_le_exp.mpr (by nlinarith [hgeom_sum m]))
  constructor
  · have h1 := hprod_le J le_rfl
    have hfilt : Finset.univ.filter (fun j : Fin J => j.1 < J) = Finset.univ := by
      ext j; simp
    rw [hfilt] at h1
    have h2 : Real.exp (pilatteRho ε₁ H J ^ (2 * J) / 10 * Real.log (pilatteH0 ε₁ H)) ≤ (H : ℝ) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (H : ℝ))]
      apply Real.exp_le_exp.mpr
      have hprodJ : pilatteRho ε₁ H J ^ (2 * J) * Real.log (pilatteH0 ε₁ H) = Real.log (H : ℝ) := by
        rw [pilatteRho_pow_2J (by omega) hJ0, hlogH0_eq, ← Real.rpow_add hlogH_pos]; norm_num
      linarith
    exact lt_of_lt_of_le h1 h2
  · intro i
    have h1 := hprod_le i.1 i.2.le
    have hfi_lo : pilatteBlockLo ε₁ H J i.1 < (f i : ℝ) := (mem_filter.mp (hf i)).2.2.1
    have hfi_pos : 0 < (f i : ℝ) := by exact_mod_cast (mem_filter.mp (hf i)).2.1.pos
    have h2 : Real.exp (pilatteRho ε₁ H J ^ (2 * i.1) / 10 * Real.log (pilatteH0 ε₁ H)) ≤
        (f i : ℝ) ^ (1 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hfi_pos]
      apply Real.exp_le_exp.mpr
      have hlog_lo : pilatteRho ε₁ H J ^ (2 * i.1) * Real.log (pilatteH0 ε₁ H) <
          Real.log (f i : ℝ) := by
        have hlt := Real.log_lt_log (Real.exp_pos _) hfi_lo
        simpa [pilatteBlockLo, Real.log_exp] using hlt
      linarith
    exact lt_of_lt_of_le h1 h2

/-- Pilatte Lemma 2.3(c): Mertens estimate `V_j = ε₁ log log H / (2 J) + O(1 / log H₀)`. -/
theorem pilatte_lemma_2_3_c {ε₁ : ℝ} {H J : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 20)
    (hH : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    {j : ℕ} (hj : j < J) :
    |pilatteVj ε₁ H J j - ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ))| ≤
      32 / Real.log (pilatteH0 ε₁ H) := by
  have hH16 := pilatte_H_ge16 hε hε_le hH
  have hρ_gt1 : 1 < pilatteRho ε₁ H J := by linarith [pilatteRho_ge20 hε (by linarith) hJ0 hJ]
  have hlogH_ge : Real.exp (200 / ε₁ ^ 2) ≤ Real.log (H : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hH; rwa [Real.log_exp] at this
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hlogH0_eq : Real.log (pilatteH0 ε₁ H) = (Real.log (H : ℝ)) ^ (1 - ε₁) := Real.log_exp _
  have hlogH0_pos : 0 < Real.log (pilatteH0 ε₁ H) := by rw [hlogH0_eq]; positivity
  have hH0_ge_e2 : Real.exp 2 ≤ pilatteH0 ε₁ H := by
    unfold pilatteH0
    apply Real.exp_le_exp.mpr
    have h1 : (Real.exp (200 / ε₁ ^ 2)) ^ (1 - ε₁) ≤ (Real.log (H : ℝ)) ^ (1 - ε₁) :=
      Real.rpow_le_rpow (Real.exp_pos _).le hlogH_ge (by linarith)
    rw [← Real.exp_mul] at h1
    have h2 : (2 : ℝ) ≤ (200 / ε₁ ^ 2) * (1 - ε₁) := by
      have : (200 : ℝ) ≤ 200 / ε₁ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      nlinarith
    have h3 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact le_trans h3 (le_trans (Real.exp_le_exp.mpr h2) h1)
  set a := pilatteBlockLo ε₁ H J j
  set b := pilatteBlockHi ε₁ H J j
  have hH0_le_a : pilatteH0 ε₁ H ≤ a := pilatteH0_le_blockLo hε (by linarith) hH16 hJ0 hJ
  have ha_ge : Real.exp 2 ≤ a := le_trans hH0_ge_e2 hH0_le_a
  have hab : a ≤ b := by
    unfold a b pilatteBlockLo pilatteBlockHi
    apply Real.exp_le_exp.mpr
    have := pow_le_pow_right₀ hρ_gt1.le (show 2 * j ≤ 2 * j + 1 by omega)
    nlinarith
  have hb_ltH : b < (H : ℝ) := pilatteBlockHi_lt_H hε (by linarith) hH16 hJ0 hJ hj
  set F : Finset ℕ := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℝ) = b
  have hdiff_set : (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime = pilattePrimeSet ε₁ H J j ∪ F := by
    ext p
    simp only [mem_union, mem_filter, mem_Ioc, pilattePrimeSet, mem_Icc, F]
    have ha_nn : 0 ≤ a := (Real.exp_pos _).le
    have hb_nn : 0 ≤ b := (Real.exp_pos _).le
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      have hlo' : a < (p : ℝ) := (Nat.floor_lt ha_nn).mp hlo
      have hhi' : (p : ℝ) ≤ b := (Nat.le_floor_iff hb_nn).mp hhi
      rcases lt_or_eq_of_le hhi' with hlt | heq
      · left
        have hpH : p ≤ H := by exact_mod_cast (lt_trans hlt hb_ltH).le
        exact ⟨⟨hp.one_lt.le, hpH⟩, hp, hlo', hlt⟩
      · right; exact ⟨⟨hlo, hhi⟩, hp, heq⟩
    · rintro (⟨_, hp, hlo, hhi⟩ | ⟨⟨hlo, hhi⟩, hp, _⟩)
      · exact ⟨⟨(Nat.floor_lt ha_nn).mpr hlo, (Nat.le_floor_iff hb_nn).mpr hhi.le⟩, hp⟩
      · exact ⟨⟨hlo, hhi⟩, hp⟩
  have hdisj_b : Disjoint (pilattePrimeSet ε₁ H J j) F := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [pilattePrimeSet, mem_filter, F] at hp₁ hp₂
    linarith [hp₁.2.2.2, hp₂.2.2]
  have hbd_eq : ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ 1 / Real.log (pilatteH0 ε₁ H) := by
    have hcard : F.card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => by
      have h1 : (p₁ : ℝ) = b := (mem_filter.mp hp₁).2.2
      have h2 : (p₂ : ℝ) = b := (mem_filter.mp hp₂).2.2
      exact_mod_cast h1.trans h2.symm
    calc ∑ p ∈ F, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ F, 1 / Real.log (pilatteH0 ε₁ H) := by
          refine sum_le_sum fun p hp => ?_
          rw [(mem_filter.mp hp).2.2]
          have hlog_le_b : Real.log (pilatteH0 ε₁ H) ≤ b := by
            have h1 := Real.log_le_sub_one_of_pos (x := pilatteH0 ε₁ H) (Real.exp_pos _)
            linarith
          exact one_div_le_one_div_of_le hlogH0_pos hlog_le_b
      _ = (F.card : ℝ) * (1 / Real.log (pilatteH0 ε₁ H)) := by simp
      _ ≤ 1 * (1 / Real.log (pilatteH0 ε₁ H)) := by gcongr; exact_mod_cast hcard
      _ = 1 / Real.log (pilatteH0 ε₁ H) := one_mul _
  have hlog_diff : Real.log (Real.log b) - Real.log (Real.log a) =
      ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ)) := by
    have hla : Real.log a = pilatteRho ε₁ H J ^ (2 * j) * Real.log (pilatteH0 ε₁ H) := Real.log_exp _
    have hlb : Real.log b = pilatteRho ε₁ H J ^ (2 * j + 1) * Real.log (pilatteH0 ε₁ H) := Real.log_exp _
    have hρ_pos : 0 < pilatteRho ε₁ H J := Real.exp_pos _
    rw [hla, hlb, Real.log_mul (pow_pos hρ_pos _).ne' hlogH0_pos.ne',
        Real.log_mul (pow_pos hρ_pos _).ne' hlogH0_pos.ne', Real.log_pow, Real.log_pow]
    have hlogρ : Real.log (pilatteRho ε₁ H J) =
        ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ)) := Real.log_exp _
    rw [hlogρ]; push_cast; ring
  have hm := mertens_second_interval ha_ge hab
  rw [hlog_diff, hdiff_set, sum_union hdisj_b] at hm
  have h30 : 30 / Real.log a ≤ 30 / Real.log (pilatteH0 ε₁ H) :=
    div_le_div_of_nonneg_left (by norm_num) hlogH0_pos (Real.log_le_log (Real.exp_pos _) hH0_le_a)
  have hnn_eq : 0 ≤ ∑ p ∈ F, (1 : ℝ) / (p : ℝ) := sum_nonneg fun _ _ => by positivity
  have h32 : 30 / Real.log (pilatteH0 ε₁ H) + 1 / Real.log (pilatteH0 ε₁ H) ≤
      32 / Real.log (pilatteH0 ε₁ H) := by
    have : 0 ≤ 1 / Real.log (pilatteH0 ε₁ H) := by positivity
    linarith [show 30 / Real.log (pilatteH0 ε₁ H) + 1 / Real.log (pilatteH0 ε₁ H) +
      1 / Real.log (pilatteH0 ε₁ H) = 32 / Real.log (pilatteH0 ε₁ H) by ring]
  unfold pilatteVj
  rw [abs_le] at hm ⊢
  constructor <;> linarith

/-- Pilatte Lemma 2.3(d): `1/2 * V^J ≤ ∏ V_j ≤ V^J ≤ (log H)^{ε₁^2 log(1/ε₁)}`. -/
theorem pilatte_lemma_2_3_d {ε₁ : ℝ} {H J : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 20)
    (hH : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) :
    (1 / 2 : ℝ) * pilatteVMax ε₁ H J ^ J ≤ (∏ j ∈ range J, pilatteVj ε₁ H J j) ∧
    (∏ j ∈ range J, pilatteVj ε₁ H J j) ≤ pilatteVMax ε₁ H J ^ J ∧
    pilatteVMax ε₁ H J ^ J ≤ (Real.log (H : ℝ)) ^ (ε₁ ^ 2 * Real.log (1 / ε₁)) := by
  have hH16 := pilatte_H_ge16 hε hε_le hH
  have hlogH_ge : Real.exp (200 / ε₁ ^ 2) ≤ Real.log (H : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hH; rwa [Real.log_exp] at this
  have hloglogH_ge : 200 / ε₁ ^ 2 ≤ Real.log (Real.log (H : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlogH_ge; rwa [Real.log_exp] at this
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hlogH0_eq : Real.log (pilatteH0 ε₁ H) = (Real.log (H : ℝ)) ^ (1 - ε₁) := Real.log_exp _
  have hlogH0_pos : 0 < Real.log (pilatteH0 ε₁ H) := by rw [hlogH0_eq]; positivity
  set μ : ℝ := ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ))
  have hμ_ge10 : 10 ≤ μ := by
    have h1 : 1 / (2 * ε₁) ≤ μ := by
      unfold μ; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : (10 : ℝ) ≤ 1 / (2 * ε₁) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hδ_le : 64 / Real.log (pilatteH0 ε₁ H) ≤ 1 / (2 * (J : ℝ)) := by
    have hll_pos : 0 < Real.log (Real.log (H : ℝ)) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 200 / ε₁ ^ 2) hloglogH_ge
    have hεsq_le1 : ε₁ ^ 2 ≤ 1 := by nlinarith
    have hJ_le_ll : (J : ℝ) ≤ Real.log (Real.log (H : ℝ)) := by nlinarith
    set x := Real.log (H : ℝ)
    have hx_ge : Real.exp 80000 ≤ x := by
      have : (80000 : ℝ) ≤ 200 / ε₁ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      exact le_trans (Real.exp_le_exp.mpr this) hlogH_ge
    have hhalf : x ^ (1 / 2 : ℝ) ≤ x ^ (1 - ε₁) :=
      Real.rpow_le_rpow_of_exponent_le
        (le_trans (Real.one_le_exp (by norm_num)) hx_ge) (by linarith)
    have hx14_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlogH_pos _
    have hx14_ge : 512 ≤ x ^ (1 / 4 : ℝ) := by
      have h1 : (Real.exp 80000) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hx_ge (by norm_num)
      rw [← Real.exp_mul] at h1
      have h2 : (512 : ℝ) ≤ Real.exp (80000 * (1 / 4 : ℝ)) := by
        have := Real.add_one_le_exp (20000 : ℝ); norm_num at this ⊢; linarith
      linarith
    have hlog_x : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hx14_pos
      rw [Real.log_rpow hlogH_pos] at h1; linarith
    have hsq14 : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hlogH_pos]; norm_num
    have hll_le : 128 * Real.log x ≤ Real.log (pilatteH0 ε₁ H) := by rw [hlogH0_eq]; nlinarith
    rw [div_le_div_iff₀ hlogH0_pos (by positivity)]; linarith
  have hneJ : (range J).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have hVmax_eq : pilatteVMax ε₁ H J = (range J).sup' hneJ (pilatteVj ε₁ H J) := by
    simp [pilatteVMax, show 0 < J by omega]
  have hVj_le_V : ∀ j ∈ range J, pilatteVj ε₁ H J j ≤ pilatteVMax ε₁ H J := fun j hj => by
    rw [hVmax_eq]; exact Finset.le_sup' (pilatteVj ε₁ H J) hj
  have hVj_nn : ∀ j ∈ range J, 0 ≤ pilatteVj ε₁ H J j := fun _ _ =>
    sum_nonneg fun _ _ => by positivity
  have hV_le : pilatteVMax ε₁ H J ≤ μ + 32 / Real.log (pilatteH0 ε₁ H) := by
    rw [hVmax_eq, Finset.sup'_le_iff]
    intro j hj
    have hmj := (abs_le.mp (pilatte_lemma_2_3_c hε hε_le hH hJ0 hJ (mem_range.mp hj))).2
    linarith
  have hV_ge : μ - 32 / Real.log (pilatteH0 ε₁ H) ≤ pilatteVMax ε₁ H J := by
    have h0 := hVj_le_V 0 (mem_range.mpr (by omega))
    have hm0 := (abs_le.mp (pilatte_lemma_2_3_c (j := 0) hε hε_le hH hJ0 hJ (by omega))).1
    linarith
  have hinvJ_le1 : 1 / (2 * (J : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * J)
  have h32_le_64 : 32 / Real.log (pilatteH0 ε₁ H) ≤ 64 / Real.log (pilatteH0 ε₁ H) := by
    gcongr; norm_num
  have hV_ge1 : 1 ≤ pilatteVMax ε₁ H J := by linarith
  have hV_pos : 0 < pilatteVMax ε₁ H J := by linarith
  have hratio : ∀ j ∈ range J, (1 - 1 / (2 * (J : ℝ))) * pilatteVMax ε₁ H J ≤
      pilatteVj ε₁ H J j := by
    intro j hj
    have hmj := (abs_le.mp (pilatte_lemma_2_3_c hε hε_le hH hJ0 hJ (mem_range.mp hj))).1
    have h2 : 1 / (2 * (J : ℝ)) ≤ (1 / (2 * (J : ℝ))) * pilatteVMax ε₁ H J :=
      le_mul_of_one_le_right (by positivity) hV_ge1
    have h64 : 32 / Real.log (pilatteH0 ε₁ H) + 32 / Real.log (pilatteH0 ε₁ H) =
        64 / Real.log (pilatteH0 ε₁ H) := by ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (J : ℝ))) ^ J := by
      have h1 := one_add_mul_le_pow (a := -(1 / (2 * (J : ℝ)))) (by linarith) J
      have hJne : (J : ℝ) ≠ 0 := by positivity
      have h2 : (J : ℝ) * (-(1 / (2 * (J : ℝ)))) = -(1 / 2) := by field_simp
      rw [show (1 : ℝ) + -(1 / (2 * (J : ℝ))) = 1 - 1 / (2 * (J : ℝ)) by ring] at h1
      linarith
    calc (1 / 2 : ℝ) * pilatteVMax ε₁ H J ^ J
        ≤ (1 - 1 / (2 * (J : ℝ))) ^ J * pilatteVMax ε₁ H J ^ J := by gcongr
      _ = ∏ _j ∈ range J, ((1 - 1 / (2 * (J : ℝ))) * pilatteVMax ε₁ H J) := by
          rw [prod_const, card_range, mul_pow]
      _ ≤ ∏ j ∈ range J, pilatteVj ε₁ H J j := by
          have hsub_nn : 0 ≤ (1 - 1 / (2 * (J : ℝ))) * pilatteVMax ε₁ H J :=
            mul_nonneg (by linarith) hV_pos.le
          gcongr with j hj
          exact hratio j hj
  · have hprod_le_const : ∀ s : Finset ℕ, (∀ j ∈ s, 0 ≤ pilatteVj ε₁ H J j ∧
        pilatteVj ε₁ H J j ≤ pilatteVMax ε₁ H J) →
        ∏ j ∈ s, pilatteVj ε₁ H J j ≤ pilatteVMax ε₁ H J ^ s.card := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        have ha' := hs a (mem_insert_self a s)
        have ih' := ih fun j hj => hs j (mem_insert_of_mem hj)
        have hnn_s : 0 ≤ ∏ j ∈ s, pilatteVj ε₁ H J j :=
          Finset.prod_nonneg fun j hj => (hs j (mem_insert_of_mem hj)).1
        exact mul_le_mul ha'.2 ih' hnn_s hV_pos.le
    simpa [card_range] using hprod_le_const (range J) fun j hj => ⟨hVj_nn j hj, hVj_le_V j hj⟩
  · set A := ε₁ * Real.log (Real.log (H : ℝ))
    set x₀ := ε₁ ^ 2 * Real.log (Real.log (H : ℝ))
    have hll_pos : 0 < Real.log (Real.log (H : ℝ)) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 200 / ε₁ ^ 2) hloglogH_ge
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
    have hx₀_pos : 0 < x₀ := by positivity
    have hAx0 : A / x₀ = 1 / ε₁ := by unfold A x₀; field_simp
    have hV_le_AJ : pilatteVMax ε₁ H J ≤ A / (J : ℝ) := by
      have h2μ : 2 * μ = A / (J : ℝ) := by unfold μ A; ring
      linarith
    have hlog_mono : (J : ℝ) * Real.log (A / (J : ℝ)) ≤ x₀ * Real.log (A / x₀) := by
      have hlog_ge1 : 1 ≤ Real.log (1 / ε₁) := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h2 : (3 : ℝ) ≤ 1 / ε₁ := by rw [le_div_iff₀ hε]; linarith
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_trans h1 h2)
      have hsplit : Real.log (A / (J : ℝ)) = Real.log (A / x₀) + Real.log (x₀ / (J : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos hx₀_pos hJ_pos)
      have hmul : (J : ℝ) * Real.log (x₀ / (J : ℝ)) ≤ x₀ - (J : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hlog_le hJ_pos.le
        have h2 : (J : ℝ) * (x₀ / (J : ℝ) - 1) = x₀ - (J : ℝ) := by field_simp
        linarith
      rw [hsplit, hAx0] at *; nlinarith [show (0 : ℝ) ≤ x₀ - (J : ℝ) by linarith]
    calc pilatteVMax ε₁ H J ^ J
        ≤ (A / (J : ℝ)) ^ J := pow_le_pow_left₀ hV_pos.le hV_le_AJ J
      _ = Real.exp ((J : ℝ) * Real.log (A / (J : ℝ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
      _ ≤ Real.exp (x₀ * Real.log (A / x₀)) := Real.exp_le_exp.mpr hlog_mono
      _ = (Real.log (H : ℝ)) ^ (ε₁ ^ 2 * Real.log (1 / ε₁)) := by
          rw [hAx0, Real.rpow_def_of_pos hlogH_pos]; unfold x₀; congr 1; ring

/-- **Pilatte Lemma 2.3 (a)–(d) combined.** -/
theorem pilatte_lemma_2_3 {ε₁ : ℝ} {H J : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 20)
    (hH : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) :
    (∀ j₁ < J, ∀ j₂ < J, j₁ ≠ j₂ →
      Disjoint (pilattePrimeSet ε₁ H J j₁) (pilattePrimeSet ε₁ H J j₂)) ∧
    (∀ j < J, ∀ p ∈ pilattePrimeSet ε₁ H J j,
      p.Prime ∧ pilatteH0 ε₁ H < (p : ℝ) ∧ (p : ℝ) < (H : ℝ)) ∧
    (∀ f : Fin J → ℕ, (∀ j : Fin J, f j ∈ pilattePrimeSet ε₁ H J j.1) →
      (∏ j : Fin J, (f j : ℝ)) < (H : ℝ) ∧
      ∀ i : Fin J, (∏ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < i.1), (f j : ℝ)) <
        (f i : ℝ) ^ (1 / 10 : ℝ)) ∧
    (∀ j < J,
      |pilatteVj ε₁ H J j - ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ))| ≤
        32 / Real.log (pilatteH0 ε₁ H)) ∧
    ((1 / 2 : ℝ) * pilatteVMax ε₁ H J ^ J ≤ (∏ j ∈ range J, pilatteVj ε₁ H J j) ∧
      (∏ j ∈ range J, pilatteVj ε₁ H J j) ≤ pilatteVMax ε₁ H J ^ J ∧
      pilatteVMax ε₁ H J ^ J ≤ (Real.log (H : ℝ)) ^ (ε₁ ^ 2 * Real.log (1 / ε₁))) :=
  let ⟨ha1, ha2⟩ := pilatte_lemma_2_3_a hε hε_le hH hJ0 hJ
  ⟨ha1, ha2, fun f hf => pilatte_lemma_2_3_b hε hε_le hH hJ0 hJ f hf,
   fun _ hj => pilatte_lemma_2_3_c hε hε_le hH hJ0 hJ hj,
   pilatte_lemma_2_3_d hε hε_le hH hJ0 hJ⟩

/-! ## Part 3: General Prime-Product Families & Unique Factorization (`TT25` §3.1) -/

/-- Any strictly increasing sub-selection `idx : Fin J' → Fin J` of Pilatte's blocks forms a
`PrimeFamily` whose products satisfy `∏_k p_k < H`. -/
theorem pilatte_subselection_primeFamily {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 20)
    (hH : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (idx : Fin J' → Fin J) (hidx : StrictMono idx) :
    PrimeFamily (fun k => pilattePrimeSet ε₁ H J (idx k).1)
      (pilatteH0 ε₁ H) (H : ℝ) (pilatteVMax ε₁ H J) := by
  obtain ⟨hdisj, hsub⟩ := pilatte_lemma_2_3_a hε hε_le hH hJ0 hJ
  refine ⟨fun k p hp => hsub (idx k).1 (idx k).2 p hp, fun k₁ k₂ hne => ?_, fun k => ?_⟩
  · exact hdisj (idx k₁).1 (idx k₁).2 (idx k₂).1 (idx k₂).2 fun heq =>
      hne (hidx.injective (Fin.ext heq))
  · simp only [pilatteVMax, show 0 < J by omega, ↓reduceDIte]
    exact Finset.le_sup' (pilatteVj ε₁ H J) (mem_range.mpr (idx k).2)

/-- Concrete non-vacuity witness for `pilatteRho_pow_2J` at `H = 16, J = 1`. -/
example : pilatteRho (1 / 20) 16 1 ^ 2 = (Real.log (16 : ℝ)) ^ (1 / 20 : ℝ) :=
  pilatteRho_pow_2J (by norm_num) (by norm_num)

end BallotBessel.PilatteWalks
