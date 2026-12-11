/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part2b

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Part 2c: MR16 Lemma 12 Mean-Square Error)

Combines `ramare_diff_eq` (`Part2a`) and `ramare_err_pointwise` (`Part2b`) with
`well_spaced_dirichlet_mean_value` to prove `ramare_decomp_l2_bound` (MR16 Lemma 12).
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real

/-- Helper: `ℓ²` norm bound on `ramareErrCoeff` over `Icc (⌊X⌋₊ + 1) ⌊6 * X⌋₊`. -/
private lemma ramare_err_l2_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {P Q D Δ : ℕ} {X : ℝ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hΔ : 1 ≤ Δ) (hX : 16 ≤ X) (hQX : (Q : ℝ) ≤ X / 4) :
    ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊6 * X⌋₊, ‖ramareErrCoeff χ P Q D Δ X n‖ ^ 2 ≤
      (200 / (Δ : ℝ) + 200 / (P : ℝ)) / X := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hX_pos : 0 < X := by linarith
  have hexp_sub : Real.exp (1 / (Δ : ℝ)) - 1 ≤ 3 / (Δ : ℝ) := by
    have h1 : (1 : ℝ) / (Δ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hΔ) hΔ_pos.le
    have h2 := Real.exp_bound (x := 1 / (Δ : ℝ)) (n := 1) (by rw [abs_of_pos (by positivity)]; exact h1) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at h2
    have habs := (abs_le.mp h2).2
    have hpos_abs : |(1 : ℝ) / (Δ : ℝ)| = 1 / (Δ : ℝ) := abs_of_pos (by positivity)
    rw [hpos_abs] at habs
    have hrem : (1 / (Δ : ℝ)) * (((1 : ℕ).succ : ℝ) / (1 * 1)) = 2 / (Δ : ℝ) := by norm_num; ring
    have h23 : 2 / (Δ : ℝ) ≤ 3 / (Δ : ℝ) := div_le_div_of_nonneg_right (by norm_num) hΔ_pos.le
    linarith [habs, hrem, h23]
  set N₁ : ℕ := ⌊X⌋₊ + 1
  set N₂ : ℕ := ⌊6 * X⌋₊
  have hN1_ge1 : 1 ≤ N₁ := by omega
  have hpt2 : ∀ n ∈ Finset.Icc N₁ N₂,
      ‖ramareErrCoeff χ P Q D Δ X n‖ ^ 2 ≤
        (8 / X ^ 2) * (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) +
          (2 / X ^ 2) * (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2 := fun n hn => by
    have hn_gt : X < (n : ℝ) := by
      have h1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      have h2 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      dsimp only [N₁] at h2; push_cast at h2; linarith
    have hn' : n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊6 * X⌋₊ := hn
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (ramare_err_pointwise χ (D := D) hP hPQ hΔ hX hn') 2
    have h2 : ((if n ∈ ramareBdry Δ X then (2 : ℝ) else 0) +
        (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤
        (8 * (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) +
          2 * (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2) / X ^ 2 := by
      have hnum : ((if n ∈ ramareBdry Δ X then (2 : ℝ) else 0) +
          (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ)) ^ 2 ≤
          8 * (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) +
            2 * (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2 := by
        set c_n : ℝ := (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ)
        split_ifs
        · nlinarith [sq_nonneg (c_n - 2)]
        · nlinarith [sq_nonneg c_n]
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hX_pos)
        (pow_le_pow_left₀ hX_pos.le hn_gt.le 2)
    rw [div_pow] at h1
    have := h1.trans h2
    linarith [show (8 * (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) +
        2 * (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2) / X ^ 2 =
        (8 / X ^ 2) * (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) +
        (2 / X ^ 2) * (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2 by ring]
  have hsum1 : ∑ n ∈ Finset.Icc N₁ N₂, (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) ≤
      10 * X / (Δ : ℝ) + 2 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : ((Finset.Icc N₁ N₂).filter (fun n => n ∈ ramareBdry Δ X)).card ≤ (ramareBdry Δ X).card :=
      Finset.card_le_card fun n hn => (Finset.mem_filter.mp hn).2
    have hbdry_card : ((ramareBdry Δ X).card : ℝ) ≤ 10 * X / (Δ : ℝ) + 2 := by
      unfold ramareBdry
      have hu := Finset.card_union_le (Finset.Ioc ⌊X⌋₊ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊)
        (Finset.Ioc ⌊2 * X⌋₊ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊)
      have hle1 : ⌊X⌋₊ ≤ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊ :=
        Nat.floor_mono (le_mul_of_one_le_left hX_pos.le (Real.one_le_exp (by positivity)))
      have hle2 : ⌊2 * X⌋₊ ≤ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊ :=
        Nat.floor_mono (by nlinarith [Real.one_le_exp (show 0 ≤ 1 / (Δ : ℝ) by positivity)])
      have hc1 : ((Finset.Ioc ⌊X⌋₊ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊).card : ℝ) ≤ 3 * X / (Δ : ℝ) + 1 := by
        rw [Nat.card_Ioc, Nat.cast_sub hle1]
        have ha := Nat.floor_le (show 0 ≤ Real.exp (1 / (Δ : ℝ)) * X by positivity)
        have hb := Nat.lt_floor_add_one X
        have hc : (Real.exp (1 / (Δ : ℝ)) - 1) * X ≤ (3 / (Δ : ℝ)) * X :=
          mul_le_mul_of_nonneg_right hexp_sub hX_pos.le
        have hrew : (3 / (Δ : ℝ)) * X = 3 * X / (Δ : ℝ) := by ring
        linarith
      have hc2 : ((Finset.Ioc ⌊2 * X⌋₊ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊).card : ℝ) ≤ 6 * X / (Δ : ℝ) + 1 := by
        rw [Nat.card_Ioc, Nat.cast_sub hle2]
        have ha := Nat.floor_le (show 0 ≤ 2 * Real.exp (1 / (Δ : ℝ)) * X by positivity)
        have hb := Nat.lt_floor_add_one (2 * X)
        have hc : 2 * (Real.exp (1 / (Δ : ℝ)) - 1) * X ≤ 2 * (3 / (Δ : ℝ)) * X := by
          nlinarith [hexp_sub, hX_pos]
        have hrew : 2 * (3 / (Δ : ℝ)) * X = 6 * X / (Δ : ℝ) := by ring
        linarith
      have hu_r : ((Finset.Ioc ⌊X⌋₊ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊ ∪
            Finset.Ioc ⌊2 * X⌋₊ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊).card : ℝ) ≤
          ((Finset.Ioc ⌊X⌋₊ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊).card : ℝ) +
            ((Finset.Ioc ⌊2 * X⌋₊ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊).card : ℝ) := by exact_mod_cast hu
      have hnn : 0 ≤ X / (Δ : ℝ) := by positivity
      have h910 : 3 * X / (Δ : ℝ) + 6 * X / (Δ : ℝ) ≤ 10 * X / (Δ : ℝ) := by
        have : 3 * X / (Δ : ℝ) + 6 * X / (Δ : ℝ) = 9 * (X / (Δ : ℝ)) := by ring
        have : 10 * X / (Δ : ℝ) = 10 * (X / (Δ : ℝ)) := by ring
        linarith
      linarith
    exact (Nat.cast_le.mpr hcard_le).trans hbdry_card
  have hsum2 : ∑ n ∈ Finset.Icc N₁ N₂,
        (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2 ≤
      40 * X / (P : ℝ) := by
    set P_set := (Finset.Icc P Q).filter Nat.Prime
    have hsq_exp : ∀ n ∈ Finset.Icc N₁ N₂,
        (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2 =
          ∑ p₁ ∈ P_set, ∑ p₂ ∈ P_set, if Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n then (1 : ℝ) else 0 := fun n _ => by
      have h1 : (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) =
          ∑ p ∈ P_set, if p ^ 2 ∣ n then (1 : ℝ) else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp only [P_set, Finset.mem_filter]; tauto
      rw [h1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      by_cases h1d : p₁ ^ 2 ∣ n <;> by_cases h2d : p₂ ^ 2 ∣ n
      · simp [h1d, h2d, Nat.lcm_dvd h1d h2d]
      · have : ¬ Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n := fun h => h2d (dvd_trans (Nat.dvd_lcm_right _ _) h)
        simp [h1d, h2d, this]
      · have : ¬ Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n := fun h => h1d (dvd_trans (Nat.dvd_lcm_left _ _) h)
        simp [h1d, h2d, this]
      · have : ¬ Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n := fun h => h1d (dvd_trans (Nat.dvd_lcm_left _ _) h)
        simp [h1d, h2d, this]
    rw [Finset.sum_congr rfl hsq_exp, Finset.sum_comm]
    have hswap : ∑ p₁ ∈ P_set, ∑ n ∈ Finset.Icc N₁ N₂, ∑ p₂ ∈ P_set,
          (if Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n then (1 : ℝ) else 0) =
        ∑ p₁ ∈ P_set, ∑ p₂ ∈ P_set, ∑ n ∈ Finset.Icc N₁ N₂,
          (if Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hcount : ∀ p₁ ∈ P_set, ∀ p₂ ∈ P_set,
        ∑ n ∈ Finset.Icc N₁ N₂, (if Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n then (1 : ℝ) else 0) ≤
          6 * X / ((Nat.lcm (p₁ ^ 2) (p₂ ^ 2) : ℕ) : ℝ) := fun p₁ hp₁ p₂ hp₂ => by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      set L := Nat.lcm (p₁ ^ 2) (p₂ ^ 2)
      have hL_pos : 0 < L := Nat.lcm_pos (pow_pos (Finset.mem_filter.mp hp₁).2.pos 2)
        (pow_pos (Finset.mem_filter.mp hp₂).2.pos 2)
      have hcard : ((Finset.Icc N₁ N₂).filter (fun n => L ∣ n)).card ≤ N₂ / L := by
        let g : ℕ → ℕ := fun n => n / L
        have hg_inj : Set.InjOn g ((Finset.Icc N₁ N₂).filter (fun n => L ∣ n)) := by
          intro n₁ hn₁ n₂ hn₂ hdiv
          have h1 := Nat.div_mul_cancel (Finset.mem_filter.mp hn₁).2
          have h2 := Nat.div_mul_cancel (Finset.mem_filter.mp hn₂).2
          dsimp only [g] at hdiv; rw [← h1, ← h2, hdiv]
        have hg_sub : ((Finset.Icc N₁ N₂).filter (fun n => L ∣ n)).image g ⊆ Finset.Icc 1 (N₂ / L) := fun k hk => by
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
          have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Finset.mem_filter.mp hn).2) hL_pos,
            Nat.div_le_div_right hI.2⟩
        calc _ = (((Finset.Icc N₁ N₂).filter (fun n => L ∣ n)).image g).card :=
              (Finset.card_image_of_injOn hg_inj).symm
          _ ≤ (Finset.Icc 1 (N₂ / L)).card := Finset.card_le_card hg_sub
          _ = N₂ / L := by simp
      have hle_r : ((N₂ / L : ℕ) : ℝ) ≤ 6 * X / (L : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hL_pos)]
        have h1 : ((N₂ / L : ℕ) : ℝ) * (L : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast Nat.div_mul_le_self N₂ L
        exact h1.trans (Nat.floor_le (by linarith))
      exact (Nat.cast_le.mpr hcard).trans hle_r
    have hterm_le : ∀ p₁ ∈ P_set, ∀ p₂ ∈ P_set,
        6 * X / ((Nat.lcm (p₁ ^ 2) (p₂ ^ 2) : ℕ) : ℝ) =
          if p₁ = p₂ then 6 * X / (p₁ : ℝ) ^ 2 else 6 * X * ((1 / (p₁ : ℝ) ^ 2) * (1 / (p₂ : ℝ) ^ 2)) := by
      intro p₁ hp₁ p₂ hp₂
      by_cases heq : p₁ = p₂
      · subst heq; simp [Nat.lcm_self]
      · simp only [heq, ↓reduceIte]
        have hcop : Nat.Coprime (p₁ ^ 2) (p₂ ^ 2) :=
          ((Nat.coprime_primes (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2).mpr heq).pow 2 2
        rw [hcop.lcm_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; ring
    have hsum_lcm : ∑ p₁ ∈ P_set, ∑ p₂ ∈ P_set, 6 * X / ((Nat.lcm (p₁ ^ 2) (p₂ ^ 2) : ℕ) : ℝ) ≤
        6 * X * (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2) +
          6 * X * (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 := by
      have hpt : ∀ p₁ ∈ P_set, ∀ p₂ ∈ P_set,
          6 * X / ((Nat.lcm (p₁ ^ 2) (p₂ ^ 2) : ℕ) : ℝ) ≤
            (if p₁ = p₂ then 6 * X * (1 / (p₁ : ℝ) ^ 2) else 0) +
              6 * X * ((1 / (p₁ : ℝ) ^ 2) * (1 / (p₂ : ℝ) ^ 2)) := fun p₁ hp₁ p₂ hp₂ => by
        rw [hterm_le p₁ hp₁ p₂ hp₂]
        have hdiv_eq : 6 * X * (1 / (p₁ : ℝ) ^ 2) = 6 * X / (p₁ : ℝ) ^ 2 := by ring
        split_ifs <;> linarith [hdiv_eq, show (0 : ℝ) ≤ 6 * X * (1 / (p₁ : ℝ) ^ 2) by positivity,
          show (0 : ℝ) ≤ 6 * X * ((1 / (p₁ : ℝ) ^ 2) * (1 / (p₂ : ℝ) ^ 2)) by positivity]
      refine (Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => hpt p₁ hp₁ p₂ hp₂).trans ?_
      simp_rw [Finset.sum_add_distrib]
      have hdiag : ∑ p₁ ∈ P_set, ∑ p₂ ∈ P_set, (if p₁ = p₂ then 6 * X * (1 / (p₁ : ℝ) ^ 2) else 0) =
          6 * X * ∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ hp₁ => by simp [hp₁]
      have hoff : ∑ p₁ ∈ P_set, ∑ p₂ ∈ P_set, 6 * X * ((1 / (p₁ : ℝ) ^ 2) * (1 / (p₂ : ℝ) ^ 2)) =
          6 * X * (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hdiag, hoff]
    have hinv := sum_primes_inv_sq_tail_le (Q := Q) hP
    have hinv_nn : 0 ≤ ∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have hinv_sq : (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 ≤ 4 / (P : ℝ) := by
      have h1 : (2 / (P : ℝ)) ^ 2 = 4 / (P : ℝ) ^ 2 := by ring
      have h2 : 4 / (P : ℝ) ^ 2 ≤ 4 / (P : ℝ) := by
        have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
        exact div_le_div_of_nonneg_left (by norm_num) hP_pos (by nlinarith)
      calc (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 ≤ (2 / (P : ℝ)) ^ 2 := pow_le_pow_left₀ hinv_nn hinv 2
        _ ≤ 4 / (P : ℝ) := by linarith
    calc _ ≤ ∑ p₁ ∈ P_set, ∑ p₂ ∈ P_set, 6 * X / ((Nat.lcm (p₁ ^ 2) (p₂ ^ 2) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => hcount p₁ hp₁ p₂ hp₂
      _ ≤ 6 * X * (2 / (P : ℝ)) + 6 * X * (4 / (P : ℝ)) :=
          hsum_lcm.trans (add_le_add (mul_le_mul_of_nonneg_left hinv (by positivity))
            (mul_le_mul_of_nonneg_left hinv_sq (by positivity)))
      _ ≤ 40 * X / (P : ℝ) := by
          have hnn : 0 ≤ X / (P : ℝ) := by positivity
          linarith [show 6 * X * (2 / (P : ℝ)) + 6 * X * (4 / (P : ℝ)) = 36 * (X / (P : ℝ)) by ring,
            show 40 * X / (P : ℝ) = 40 * (X / (P : ℝ)) by ring]
  have hP_le_X : (P : ℝ) ≤ X := le_trans (Nat.cast_le.mpr hPQ) (by linarith)
  have h2_le : (2 : ℝ) ≤ 2 * X / (P : ℝ) := by rw [le_div_iff₀ hP_pos]; nlinarith
  calc ∑ n ∈ Finset.Icc N₁ N₂, ‖ramareErrCoeff χ P Q D Δ X n‖ ^ 2
      ≤ ∑ n ∈ Finset.Icc N₁ N₂, ((8 / X ^ 2) * (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) +
          (2 / X ^ 2) * (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2) :=
        Finset.sum_le_sum hpt2
    _ = (8 / X ^ 2) * (∑ n ∈ Finset.Icc N₁ N₂, if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) +
        (2 / X ^ 2) * (∑ n ∈ Finset.Icc N₁ N₂, (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (8 / X ^ 2) * (10 * X / (Δ : ℝ) + 2 * X / (P : ℝ)) + (2 / X ^ 2) * (40 * X / (P : ℝ)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_left hsum2 (by positivity))
    _ = (80 / (Δ : ℝ) + 96 / (P : ℝ)) / X := by field_simp [hX_pos.ne', hP_pos.ne', hΔ_pos.ne']; ring
    _ ≤ (200 / (Δ : ℝ) + 200 / (P : ℝ)) / X := by
        refine div_le_div_of_nonneg_right ?_ hX_pos.le
        have h1 : 0 ≤ 1 / (Δ : ℝ) := by positivity
        have h2 : 0 ≤ 1 / (P : ℝ) := by positivity
        linarith [show 80 / (Δ : ℝ) = 80 * (1 / (Δ : ℝ)) by ring, show 96 / (P : ℝ) = 96 * (1 / (P : ℝ)) by ring,
          show 200 / (Δ : ℝ) = 200 * (1 / (Δ : ℝ)) by ring, show 200 / (P : ℝ) = 200 * (1 / (P : ℝ)) by ring]

/-- **MR16 Lemma 12 (`ramare_decomp_l2_bound`):**
Exact Ramaré splitting of `muChiSubPoly χ S t` over multiplicative prime buckets `[P, Q]`
with multiplicity cap `1 ≤ omegaIcc P Q n ≤ D`, controlling the mean-square error over any
`1`-separated set `𝒯 ⊆ [-T, T]` by `C₁₂ * ((T + 1) / X + 1) * (1 / P + 1 / Δ)`. -/
theorem ramare_decomp_l2_bound :
    ∃ C₁₂ : ℝ, 0 < C₁₂ ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (P Q D Δ : ℕ) (X T : ℝ),
        2 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X → (Q : ℝ) ≤ X / 4 → 0 ≤ T →
        ∀ (𝒯 : Finset ℝ),
          (∀ t ∈ 𝒯, |t| ≤ T) →
          (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
          let S := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => 1 ≤ omegaIcc P Q n ∧ omegaIcc P Q n ≤ D)
          ∑ t ∈ 𝒯, ‖muChiSubPoly χ S t -
              ∑ r ∈ Finset.range (bucketCount P Q Δ),
                primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 ≤
            C₁₂ * ((T + 1) / X + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ)) := by
  obtain ⟨C_MV, hC_MV, hmv7⟩ := well_spaced_dirichlet_mean_value
  refine ⟨C_MV * 200000, by positivity, fun {q} _ χ P Q D Δ X T hP hPQ _hD hΔ hX hQX hT 𝒯 h𝒯_bd h𝒯_sep => ?_⟩
  intro S
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hX_pos : 0 < X := by linarith
  set N₁ : ℕ := ⌊X⌋₊ + 1
  set N₂ : ℕ := ⌊6 * X⌋₊
  have hN1_ge1 : 1 ≤ N₁ := by omega
  have hN1_le_N2 : N₁ ≤ N₂ := by
    have h1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_pos.le
    have h2 : 6 * X < (⌊6 * X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (6 * X)
    have : (N₁ : ℝ) ≤ (N₂ : ℝ) := by dsimp only [N₁, N₂]; push_cast; linarith
    exact_mod_cast this
  have hdiff_eq : ∀ t : ℝ,
      muChiSubPoly χ S t -
          ∑ r ∈ Finset.range (bucketCount P Q Δ),
            primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t =
        ∑ n ∈ Finset.Icc N₁ N₂, ramareErrCoeff χ P Q D Δ X n * (n : ℂ) ^ (-(t : ℂ) * I) :=
    fun t => ramare_diff_eq χ hP hΔ hX t
  simp_rw [hdiff_eq]
  have hmv := hmv7 N₁ N₂ hN1_ge1 hN1_le_N2 (ramareErrCoeff χ P Q D Δ X) T hT 𝒯 h𝒯_bd h𝒯_sep
  have hl2_e := ramare_err_l2_bound χ (D := D) hP hPQ hΔ hX hQX
  have hlog_ratio : 2 + (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2 ≤ 10 := by
    have hN1_gt : X < (N₁ : ℝ) := by dsimp only [N₁]; push_cast; linarith [Nat.lt_floor_add_one X]
    have hN2_le : (N₂ : ℝ) ≤ 6 * X := Nat.floor_le (by linarith)
    have hrat_ge1 : (1 : ℝ) ≤ (N₂ : ℝ) / (N₁ : ℝ) :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast hN1_le_N2)
    have hrat_le6 : (N₂ : ℝ) / (N₁ : ℝ) ≤ 6 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hlog_nn : 0 ≤ Real.log ((N₂ : ℝ) / (N₁ : ℝ)) := Real.log_nonneg hrat_ge1
    have hlog_le2 : Real.log ((N₂ : ℝ) / (N₁ : ℝ)) ≤ 2 := by
      have h6 : (6 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith
      calc Real.log ((N₂ : ℝ) / (N₁ : ℝ)) ≤ Real.log 6 := Real.log_le_log (by positivity) hrat_le6
        _ ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h6
        _ = 2 := Real.log_exp 2
    nlinarith
  have hN2_le : (N₂ : ℝ) ≤ 6 * X := Nat.floor_le (by linarith)
  have hpref : T + 1 + (N₂ : ℝ) ≤ 6 * X * ((T + 1) / X + 1) := by
    have : 6 * X * ((T + 1) / X + 1) = 6 * (T + 1) + 6 * X := by field_simp [hX_pos.ne']
    linarith
  calc ∑ t ∈ 𝒯, ‖∑ n ∈ Finset.Icc N₁ N₂, ramareErrCoeff χ P Q D Δ X n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
      ≤ C_MV * (T + 1 + (N₂ : ℝ)) * (2 + (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) *
          ∑ n ∈ Finset.Icc N₁ N₂, ‖ramareErrCoeff χ P Q D Δ X n‖ ^ 2 := hmv
    _ ≤ C_MV * (6 * X * ((T + 1) / X + 1)) * 10 * ((200 / (Δ : ℝ) + 200 / (P : ℝ)) / X) := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpref hC_MV.le) hlog_ratio (by positivity) (by positivity))
          hl2_e (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = C_MV * 12000 * ((T + 1) / X + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ)) := by
        field_simp [hX_pos.ne', hP_pos.ne', hΔ_pos.ne']; ring
    _ ≤ C_MV * 200000 * ((T + 1) / X + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ)) := by
        have hnn : 0 ≤ C_MV * ((T + 1) / X + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ)) := by positivity
        linarith

/-- Non-vacuity witness for `T3D_MR_Prop1Part2c`. -/
example : ∃ C₁₂ : ℝ, 0 < C₁₂ ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (P Q D Δ : ℕ) (X T : ℝ),
      2 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X → (Q : ℝ) ≤ X / 4 → 0 ≤ T →
      ∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) → (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        let S := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => 1 ≤ omegaIcc P Q n ∧ omegaIcc P Q n ≤ D)
        ∑ t ∈ 𝒯, ‖muChiSubPoly χ S t -
            ∑ r ∈ Finset.range (bucketCount P Q Δ),
              primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 ≤
          C₁₂ * ((T + 1) / X + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ)) :=
  ramare_decomp_l2_bound

end HardGapBarrier1.ShellLowerBound
