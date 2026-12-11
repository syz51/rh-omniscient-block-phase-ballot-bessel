/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part4a

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Part 4: Cofactor Halász Decay)

Proves `cofactor_halasz_bound_rh`: uniform pointwise bound on `‖cofactorBucketPoly χ P Q D X Δ r t‖`
using `halasz_mu_chi_div_rh` and the binomial-tail lemmas from `T3D_MR_Prop1Part4a`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- **Uniform Cofactor Halász Bound (`cofactor_halasz_bound_rh`):**
Under `RiemannHypothesis`, for every `q ≥ 1` and `χ : DirichletCharacter ℂ q`, there exist
`c_h, C_h > 0` such that whenever `2 ≤ P ≤ Q`, `1 ≤ D`, `1 ≤ Δ`, `16 ≤ X`,
`M := X / bucketLeft P Δ r` satisfies `16 * Q^(D - 1) ≤ M` and `|t| ≤ (M / Q^(D - 1))²`:
`‖cofactorBucketPoly χ P Q D X Δ r t‖ ≤ D * (1 + M_P)^D * (C_h * (log (M / Q^(D - 1)))^(-c_h) + 2 * D / P) + 2 * D * 4^D * M_P^D / D!`. -/
theorem cofactor_halasz_bound_rh (hRH : RiemannHypothesis) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∃ c_h C_h : ℝ, 0 < c_h ∧ 0 < C_h ∧
      ∀ (P Q D Δ r : ℕ) (X t : ℝ),
        2 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X →
        let M : ℝ := X / bucketLeft P Δ r
        let M_P : ℝ := ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        16 * (Q : ℝ) ^ (D - 1) ≤ M →
        |t| ≤ (M / (Q : ℝ) ^ (D - 1)) ^ 2 →
        ‖cofactorBucketPoly χ P Q D X Δ r t‖ ≤
          (D : ℝ) * (1 + M_P) ^ D * (C_h * (Real.log (M / (Q : ℝ) ^ (D - 1))) ^ (-c_h) + 2 * (D : ℝ) / (P : ℝ)) +
            2 * (D : ℝ) * (4 : ℝ) ^ D * M_P ^ D / (D.factorial : ℝ) := by
  obtain ⟨c_h, C_h, hch_pos, _, hCh_pos, hdiv⟩ := halasz_mu_chi_div_rh hRH χ
  refine ⟨c_h, C_h, hch_pos, hCh_pos, ?_⟩
  intro P Q D Δ r X t hP hPQ hD _hΔ _hX M M_P hM_ge ht_le
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge
  have hMP_nn : 0 ≤ M_P := Finset.sum_nonneg fun _ _ => by positivity
  set I_M : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  set P_set : Finset ℕ := (Finset.Icc P Q).filter Nat.Prime
  let W : ℕ → ℝ := fun w => ∑ d ∈ Finset.range D, ((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * (Nat.choose w d : ℝ)
  have hμ_le1 : ∀ n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := fun n => by
    by_cases h : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
  -- Split `cofactorBucketPoly = Main - Tail`
  have hsplit : cofactorBucketPoly χ P Q D X Δ r t =
      (∑ m ∈ I_M, ((ArithmeticFunction.moebius m : ℂ) * χ m * (W (omegaIcc P Q m) : ℂ) / (m : ℂ)) *
        (m : ℂ) ^ (-(t : ℂ) * I)) -
      (∑ m ∈ I_M.filter (fun m => D ≤ omegaIcc P Q m),
        ((ArithmeticFunction.moebius m : ℂ) * χ m * (W (omegaIcc P Q m) : ℂ) / (m : ℂ)) *
          (m : ℂ) ^ (-(t : ℂ) * I)) := by
    unfold cofactorBucketPoly
    have hpart := Finset.sum_filter_add_sum_filter_not I_M (fun m => omegaIcc P Q m < D)
      (fun m => ((ArithmeticFunction.moebius m : ℂ) * χ m * (W (omegaIcc P Q m) : ℂ) / (m : ℂ)) *
        (m : ℂ) ^ (-(t : ℂ) * I))
    have hnot_eq : I_M.filter (fun m => ¬ omegaIcc P Q m < D) = I_M.filter (fun m => D ≤ omegaIcc P Q m) := by
      ext m; simp only [Finset.mem_filter, not_lt]
    rw [hnot_eq] at hpart
    have hlt_eq : ∑ m ∈ I_M.filter (fun m => omegaIcc P Q m < D),
          ((ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ)) *
            (m : ℂ) ^ (-(t : ℂ) * I) =
        ∑ m ∈ I_M.filter (fun m => omegaIcc P Q m < D),
          ((ArithmeticFunction.moebius m : ℂ) * χ m * (W (omegaIcc P Q m) : ℂ) / (m : ℂ)) *
            (m : ℂ) ^ (-(t : ℂ) * I) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hW : W (omegaIcc P Q m) = 1 / ((1 + omegaIcc P Q m : ℕ) : ℝ) :=
        sum_alt_choose_div_eq_inv_succ (Finset.mem_filter.mp hm).2
      rw [hW]; push_cast; ring
    have h2M : 2 * X / bucketLeft P Δ r = 2 * M := by dsimp only [M]; ring
    rw [h2M, hlt_eq]; linear_combination hpart
  -- Bound the tail `ω ≥ D`
  have htail_bd : ‖∑ m ∈ I_M.filter (fun m => D ≤ omegaIcc P Q m),
        ((ArithmeticFunction.moebius m : ℂ) * χ m * (W (omegaIcc P Q m) : ℂ) / (m : ℂ)) *
          (m : ℂ) ^ (-(t : ℂ) * I)‖ ≤
      2 * (D : ℝ) * (4 : ℝ) ^ D * M_P ^ D / (D.factorial : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ m ∈ I_M.filter (fun m => D ≤ omegaIcc P Q m),
        ‖((ArithmeticFunction.moebius m : ℂ) * χ m * (W (omegaIcc P Q m) : ℂ) / (m : ℂ)) *
          (m : ℂ) ^ (-(t : ℂ) * I)‖ ≤
          ((D : ℝ) * (4 : ℝ) ^ D / M) * (Nat.choose (omegaIcc P Q m) D : ℝ) := fun m hm => by
      have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
      have hωD : D ≤ omegaIcc P Q m := (Finset.mem_filter.mp hm).2
      have hm_gt : M < (m : ℝ) := by
        have : (⌊M⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmI.1
        linarith [Nat.lt_floor_add_one M]
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (by omega : 0 < m)]
      have hre : (-(t : ℂ) * I).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
      have h1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖χ m‖ * |W (omegaIcc P Q m)| ≤
          (D : ℝ) * (4 : ℝ) ^ D * (Nat.choose (omegaIcc P Q m) D : ℝ) := by
        calc _ ≤ 1 * |W (omegaIcc P Q m)| :=
              mul_le_mul_of_nonneg_right ((mul_le_mul (hμ_le1 m) (norm_dirichletChar_le_one χ m) (norm_nonneg _) zero_le_one).trans (by norm_num)) (abs_nonneg _)
          _ = |W (omegaIcc P Q m)| := one_mul _
          _ ≤ (D : ℝ) * (4 : ℝ) ^ D * (Nat.choose (omegaIcc P Q m) D : ℝ) := abs_alt_choose_sum_le hD hωD
      calc _ ≤ ((D : ℝ) * (4 : ℝ) ^ D * (Nat.choose (omegaIcc P Q m) D : ℝ)) / M :=
            div_le_div₀ (by positivity) h1 hM_pos hm_gt.le
        _ = ((D : ℝ) * (4 : ℝ) ^ D / M) * (Nat.choose (omegaIcc P Q m) D : ℝ) := by ring
    have hchoose_sum : ∑ m ∈ I_M, (Nat.choose (omegaIcc P Q m) D : ℝ) ≤
        2 * M * (M_P ^ D / (D.factorial : ℝ)) := by
      simp_rw [choose_omegaIcc_eq_sum_powersetCard]
      rw [Finset.sum_comm]
      calc ∑ T ∈ P_set.powersetCard D, ∑ m ∈ I_M, (if (∏ p ∈ T, p) ∣ m then (1 : ℝ) else 0)
          ≤ ∑ T ∈ P_set.powersetCard D, (2 * M) * ((1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun T hT => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hk_pos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp =>
              (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 hp)).2.pos
            exact (card_Ioc_multiples_le hM_pos.le hk_pos).trans_eq (by ring)
        _ = (2 * M) * ∑ T ∈ P_set.powersetCard D, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * M) * (M_P ^ D / (D.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_powersetCard_inv_prod_le (fun p hp => (Finset.mem_filter.mp hp).2.pos) D) (by positivity)
    calc ∑ m ∈ I_M.filter (fun m => D ≤ omegaIcc P Q m), _
        ≤ ∑ m ∈ I_M.filter (fun m => D ≤ omegaIcc P Q m),
            ((D : ℝ) * (4 : ℝ) ^ D / M) * (Nat.choose (omegaIcc P Q m) D : ℝ) := Finset.sum_le_sum hpt
      _ ≤ ∑ m ∈ I_M, ((D : ℝ) * (4 : ℝ) ^ D / M) * (Nat.choose (omegaIcc P Q m) D : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = ((D : ℝ) * (4 : ℝ) ^ D / M) * ∑ m ∈ I_M, (Nat.choose (omegaIcc P Q m) D : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((D : ℝ) * (4 : ℝ) ^ D / M) * (2 * M * (M_P ^ D / (D.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hchoose_sum (by positivity)
      _ = 2 * (D : ℝ) * (4 : ℝ) ^ D * M_P ^ D / (D.factorial : ℝ) := by field_simp [hM_pos.ne']
  -- Bound the main term by expanding `W` into `∑_{d < D} ∑_{T ∈ P_set.powersetCard d}` and invoking `halasz_mu_chi_div_rh`
  have hmain_bd : ‖∑ m ∈ I_M, ((ArithmeticFunction.moebius m : ℂ) * χ m * (W (omegaIcc P Q m) : ℂ) / (m : ℂ)) *
        (m : ℂ) ^ (-(t : ℂ) * I)‖ ≤
      (D : ℝ) * (1 + M_P) ^ D * (C_h * (Real.log (M / (Q : ℝ) ^ (D - 1))) ^ (-c_h) + 2 * (D : ℝ) / (P : ℝ)) := by
    let g : ℕ → ℂ := fun m => ((ArithmeticFunction.moebius m : ℂ) * χ m / (m : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * I)
    have hexp : ∑ m ∈ I_M, ((ArithmeticFunction.moebius m : ℂ) * χ m * (W (omegaIcc P Q m) : ℂ) / (m : ℂ)) *
          (m : ℂ) ^ (-(t : ℂ) * I) =
        ∑ d ∈ Finset.range D, (((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ T ∈ P_set.powersetCard d, ∑ m ∈ I_M.filter (fun m => (∏ p ∈ T, p) ∣ m), g m := by
      have hterm : ∀ m ∈ I_M,
          ((ArithmeticFunction.moebius m : ℂ) * χ m * (W (omegaIcc P Q m) : ℂ) / (m : ℂ)) *
            (m : ℂ) ^ (-(t : ℂ) * I) =
          ∑ d ∈ Finset.range D, (((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ T ∈ P_set.powersetCard d, if (∏ p ∈ T, p) ∣ m then g m else 0 := fun m _ => by
        dsimp only [W, g]
        rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Complex.ofReal_mul, choose_omegaIcc_eq_sum_powersetCard, Complex.ofReal_sum]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => by
          split_ifs
          · simp; ring
          · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun T _ => by rw [Finset.sum_filter]
    rw [hexp]
    have hT_bd : ∀ d ∈ Finset.range D, ∀ T ∈ P_set.powersetCard d,
        ‖∑ m ∈ I_M.filter (fun m => (∏ p ∈ T, p) ∣ m), g m‖ ≤
          ((1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) *
            (C_h * (Real.log (M / (Q : ℝ) ^ (D - 1))) ^ (-c_h) + 2 * (D : ℝ) / (P : ℝ)) := fun d hd T hT => by
      have hd_lt : d < D := Finset.mem_range.mp hd
      have ⟨hTP, hTcard⟩ := Finset.mem_powersetCard.mp hT
      set k := ∏ p ∈ T, p
      have hk_pos : 0 < k := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hTP hp)).2.pos
      have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hk_le_Qd : (k : ℝ) ≤ (Q : ℝ) ^ d := by
        have hk_nat : k ≤ Q ^ d := by
          calc k = ∏ p ∈ T, p := rfl
            _ ≤ ∏ _p ∈ T, Q := by
                gcongr with p hp
                exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hTP hp)).1).2
            _ = Q ^ d := by rw [Finset.prod_const, hTcard]
        exact_mod_cast hk_nat
      have hk_le_QD : (k : ℝ) ≤ (Q : ℝ) ^ (D - 1) :=
        hk_le_Qd.trans (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Q)) (by omega))
      -- Substitute `m = k * m'` with `m' ∈ Ioc ⌊M / k⌋₊ ⌊2 * M / k⌋₊`
      set Y : ℝ := M / (k : ℝ)
      have hY_ge16 : 16 ≤ Y := by
        dsimp only [Y]; rw [le_div_iff₀ hk_rpos]
        exact (mul_le_mul_of_nonneg_left hk_le_QD (by norm_num)).trans hM_ge
      have hY_ge_base : M / (Q : ℝ) ^ (D - 1) ≤ Y :=
        div_le_div_of_nonneg_left hM_pos.le hk_rpos hk_le_QD
      have ht_Y : |t| ≤ Y ^ 2 := ht_le.trans (pow_le_pow_left₀ (by positivity) hY_ge_base 2)
      have h2Y : 2 * Y = 2 * M / (k : ℝ) := by dsimp only [Y]; ring
      have hsub_sum : ∑ m ∈ I_M.filter (fun m => k ∣ m), g m =
          ∑ m' ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g (k * m') := by
        refine Finset.sum_bij (fun m _ => m / k) ?_ ?_ ?_ ?_
        · intro m hm
          have ⟨hmI, hkm⟩ := Finset.mem_filter.mp hm
          have hm1 := (Finset.mem_Ioc.mp hmI).1
          have hm2 := (Finset.mem_Ioc.mp hmI).2
          have hmul_eq : k * (m / k) = m := Nat.mul_div_cancel' hkm
          have hgt : M < (k : ℝ) * ((m / k : ℕ) : ℝ) := by
            have : (⌊M⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
            have : (m : ℝ) = (k : ℝ) * ((m / k : ℕ) : ℝ) := by exact_mod_cast hmul_eq.symm
            linarith [Nat.lt_floor_add_one M]
          have hle : (k : ℝ) * ((m / k : ℕ) : ℝ) ≤ 2 * M := by
            have : (m : ℝ) ≤ 2 * M := (Nat.le_floor_iff (by positivity)).mp hm2
            have : (m : ℝ) = (k : ℝ) * ((m / k : ℕ) : ℝ) := by exact_mod_cast hmul_eq.symm
            linarith
          refine Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr ?_, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
          · dsimp only [Y]; rwa [div_lt_iff₀ hk_rpos, mul_comm]
          · rw [h2Y, le_div_iff₀ hk_rpos, mul_comm]; exact hle
        · intro m₁ h1 m₂ h2 hdiv
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2, hdiv]
        · intro m' hm'
          have hI := Finset.mem_Ioc.mp hm'
          have hgt : Y < (m' : ℝ) := (Nat.floor_lt (by positivity)).mp hI.1
          have hle : (m' : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by positivity)).mp hI.2
          refine ⟨k * m', Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right k m'⟩, Nat.mul_div_right m' hk_pos⟩
          · refine (Nat.floor_lt hM_pos.le).mpr ?_
            dsimp only [Y] at hgt; rw [div_lt_iff₀ hk_rpos] at hgt; push_cast; linarith
          · refine (Nat.le_floor_iff (by positivity)).mpr ?_
            rw [h2Y, le_div_iff₀ hk_rpos] at hle; push_cast; linarith
        · intro m hm; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]
      rw [hsub_sum]
      -- Factor `g (k * m') = coeff_k * g m'` for `Nat.Coprime k m'`, and `0` otherwise
      let c_k : ℂ := ((ArithmeticFunction.moebius k : ℂ) * χ k / (k : ℂ)) * (k : ℂ) ^ (-(t : ℂ) * I)
      have hck_norm : ‖c_k‖ ≤ 1 / (k : ℝ) := by
        dsimp only [c_k]
        rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hk_pos]
        have hre : (-(t : ℂ) * I).re = 0 := by simp
        rw [hre, Real.rpow_zero, mul_one]
        exact div_le_div_of_nonneg_right ((mul_le_mul (hμ_le1 k) (norm_dirichletChar_le_one χ k) (norm_nonneg _) zero_le_one).trans (by norm_num)) hk_rpos.le
      have hdecomp : ∑ m' ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g (k * m') =
          c_k * (∑ m' ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g m') -
          c_k * (∑ m' ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m'), g m') := by
        rw [← mul_sub]
        have hsub : (∑ m' ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g m') -
              ∑ m' ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m'), g m' =
            ∑ m' ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, if Nat.Coprime k m' then g m' else 0 := by
          rw [← Finset.sum_filter]
          have := Finset.sum_filter_add_sum_filter_not (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (fun m' => Nat.Coprime k m') g
          linear_combination -this
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        split_ifs with hcop
        · dsimp only [g, c_k]
          have hμ_mul : ArithmeticFunction.moebius (k * m') = ArithmeticFunction.moebius k * ArithmeticFunction.moebius m' :=
            ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
          have hcpow : ((k * m' : ℕ) : ℂ) ^ (-(t : ℂ) * I) = (k : ℂ) ^ (-(t : ℂ) * I) * (m' : ℂ) ^ (-(t : ℂ) * I) := by
            rw [Nat.cast_mul, ← Complex.ofReal_natCast k, ← Complex.ofReal_natCast m',
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg m')]
          rw [hμ_mul, Int.cast_mul, hcpow, Nat.cast_mul, Nat.cast_mul, map_mul]; ring
        · rw [mul_zero]
          dsimp only [g]
          -- `¬ Coprime k m'` with `k = ∏ p ∈ T, p` implies `∃ p ∈ T, p ∣ m'`, so `p^2 ∣ k * m'`, so `μ (k * m') = 0`
          have hnot_sq : ¬ Squarefree (k * m') := by
            intro hsq
            have hgt1 : 1 < Nat.gcd k m' := by
              have hne1 : Nat.gcd k m' ≠ 1 := hcop
              have hpos : 0 < Nat.gcd k m' := Nat.gcd_pos_of_pos_left m' hk_pos
              omega
            obtain ⟨p, hp_pr, hp_gcd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd k m' ≠ 1)
            have hpk : p ∣ k := dvd_trans hp_gcd (Nat.gcd_dvd_left k m')
            have hpm' : p ∣ m' := dvd_trans hp_gcd (Nat.gcd_dvd_right k m')
            exact hp_pr.1 (hsq p (mul_dvd_mul hpk hpm'))
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp
      rw [hdecomp]
      have h1 : ‖c_k * ∑ m' ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g m'‖ ≤
          (1 / (k : ℝ)) * (C_h * (Real.log (M / (Q : ℝ) ^ (D - 1))) ^ (-c_h)) := by
        rw [norm_mul]
        have hhal := hdiv Y hY_ge16 t ht_Y
        have hlog_mono : (Real.log Y) ^ (-c_h) ≤ (Real.log (M / (Q : ℝ) ^ (D - 1))) ^ (-c_h) := by
          have hbase_ge16 : 16 ≤ M / (Q : ℝ) ^ (D - 1) := (le_div_iff₀ (by positivity)).mpr hM_ge
          have hlog_pos1 : 0 < Real.log (M / (Q : ℝ) ^ (D - 1)) := Real.log_pos (by linarith)
          rw [Real.rpow_neg (Real.log_pos (by linarith)).le, Real.rpow_neg hlog_pos1.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos1 c_h)
            (Real.rpow_le_rpow hlog_pos1.le (Real.log_le_log (by linarith) hY_ge_base) hch_pos.le)
        calc ‖c_k‖ * ‖∑ m' ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g m'‖
            ≤ (1 / (k : ℝ)) * (C_h * (Real.log Y) ^ (-c_h)) := mul_le_mul hck_norm hhal (norm_nonneg _) (by positivity)
          _ ≤ (1 / (k : ℝ)) * (C_h * (Real.log (M / (Q : ℝ) ^ (D - 1))) ^ (-c_h)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_mono hCh_pos.le) (by positivity)
      have h2 : ‖c_k * ∑ m' ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m'), g m'‖ ≤
          (1 / (k : ℝ)) * (2 * (D : ℝ) / (P : ℝ)) := by
        rw [norm_mul]
        have hsum_nc : ‖∑ m' ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m'), g m'‖ ≤
            2 * (D : ℝ) / (P : ℝ) := by
          have hpt : ∀ m' ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m'),
              ‖g m'‖ ≤ 1 / Y := fun m' hm' => by
            have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm').1
            have hm'_gt : Y < (m' : ℝ) := (Nat.floor_lt (by positivity)).mp hmI.1
            dsimp only [g]
            rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast,
              Complex.norm_natCast_cpow_of_pos (by omega : 0 < m')]
            have hre : (-(t : ℂ) * I).re = 0 := by simp
            rw [hre, Real.rpow_zero, mul_one]
            exact div_le_div₀ zero_le_one
              ((mul_le_mul (hμ_le1 m') (norm_dirichletChar_le_one χ m') (norm_nonneg _) zero_le_one).trans (by norm_num))
              (by linarith) hm'_gt.le
          have hcard_nc : (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m')).card : ℝ) ≤
              2 * Y * ((D : ℝ) / (P : ℝ)) := by
            have hsub_u : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m') ⊆
                T.biUnion (fun p => (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => p ∣ m')) := fun m' hm' => by
              have ⟨hmI, hnc⟩ := Finset.mem_filter.mp hm'
              have hpos : 0 < Nat.gcd k m' := Nat.gcd_pos_of_pos_left m' hk_pos
              obtain ⟨q, hq_pr, hq_gcd⟩ := Nat.exists_prime_and_dvd (by have : Nat.gcd k m' ≠ 1 := hnc; omega)
              have hqk : q ∣ ∏ p ∈ T, p := dvd_trans hq_gcd (Nat.gcd_dvd_left k m')
              have hqm' : q ∣ m' := dvd_trans hq_gcd (Nat.gcd_dvd_right k m')
              have hex_p : ∃ p ∈ T, q ∣ p := by
                have hgen : ∀ (A : Finset ℕ), q ∣ ∏ p ∈ A, p → ∃ p ∈ A, q ∣ p := by
                  intro A; induction A using Finset.induction_on with
                  | empty => intro h; simp at h; exact absurd h (by have := hq_pr.two_le; omega)
                  | @insert a s ha ih =>
                      intro h; rw [Finset.prod_insert ha] at h
                      rcases hq_pr.dvd_mul.mp h with h1 | h2
                      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
                      · obtain ⟨p, hp, hqp⟩ := ih h2; exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
                exact hgen T hqk
              obtain ⟨p, hpT, hqp⟩ := hex_p
              have hp_pr := (Finset.mem_filter.mp (hTP hpT)).2
              have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hqp
              exact Finset.mem_biUnion.mpr ⟨p, hpT, Finset.mem_filter.mpr ⟨hmI, hqp_eq ▸ hqm'⟩⟩
            calc (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m')).card : ℝ)
                ≤ ((T.biUnion (fun p => (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => p ∣ m'))).card : ℝ) :=
                  Nat.cast_le.mpr (Finset.card_le_card hsub_u)
              _ ≤ ∑ p ∈ T, (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => p ∣ m')).card : ℝ) := by
                  exact_mod_cast Finset.card_biUnion_le
              _ ≤ ∑ p ∈ T, (2 * Y / (p : ℝ)) := Finset.sum_le_sum fun p hp =>
                  card_Ioc_multiples_le (by linarith) (Finset.mem_filter.mp (hTP hp)).2.pos
              _ ≤ ∑ _p ∈ T, (2 * Y / (P : ℝ)) := Finset.sum_le_sum fun p hp =>
                  div_le_div_of_nonneg_left (by linarith) hP_pos
                    (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (hTP hp)).1).1)
              _ = (d : ℝ) * (2 * Y / (P : ℝ)) := by rw [Finset.sum_const, hTcard, nsmul_eq_mul]
              _ ≤ (D : ℝ) * (2 * Y / (P : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hd_lt.le) (by positivity)
              _ = 2 * Y * ((D : ℝ) / (P : ℝ)) := by ring
          calc ‖∑ m' ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m'), g m'‖
              ≤ ∑ m' ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m'), (1 / Y) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
            _ = (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m')).card : ℝ) * (1 / Y) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * Y * ((D : ℝ) / (P : ℝ))) * (1 / Y) := mul_le_mul_of_nonneg_right hcard_nc (by positivity)
            _ = 2 * (D : ℝ) / (P : ℝ) := by field_simp [(by linarith : Y ≠ 0)]
        exact mul_le_mul hck_norm hsum_nc (norm_nonneg _) (by positivity)
      calc ‖c_k * (∑ m' ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g m') -
              c_k * (∑ m' ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m'), g m')‖
          ≤ ‖c_k * ∑ m' ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, g m'‖ +
              ‖c_k * ∑ m' ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m' => ¬ Nat.Coprime k m'), g m'‖ := norm_sub_le _ _
        _ ≤ (1 / (k : ℝ)) * (C_h * (Real.log (M / (Q : ℝ) ^ (D - 1))) ^ (-c_h)) +
              (1 / (k : ℝ)) * (2 * (D : ℝ) / (P : ℝ)) := add_le_add h1 h2
        _ = (1 / (k : ℝ)) * (C_h * (Real.log (M / (Q : ℝ) ^ (D - 1))) ^ (-c_h) + 2 * (D : ℝ) / (P : ℝ)) := by ring
    set E_val : ℝ := C_h * (Real.log (M / (Q : ℝ) ^ (D - 1))) ^ (-c_h) + 2 * (D : ℝ) / (P : ℝ)
    have hE_nn : 0 ≤ E_val := by
      have hbase_ge16 : 16 ≤ M / (Q : ℝ) ^ (D - 1) := (le_div_iff₀ (by positivity)).mpr hM_ge
      have hlog_pos : 0 < Real.log (M / (Q : ℝ) ^ (D - 1)) := Real.log_pos (by linarith)
      dsimp only [E_val]; positivity
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ Finset.range D, ‖(((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ T ∈ P_set.powersetCard d, ∑ m ∈ I_M.filter (fun m => (∏ p ∈ T, p) ∣ m), g m‖
        ≤ ∑ d ∈ Finset.range D, ((1 + M_P) ^ D * E_val) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ))]
          have hcoef : (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos d) (by positivity)
          have hinner : ‖∑ T ∈ P_set.powersetCard d, ∑ m ∈ I_M.filter (fun m => (∏ p ∈ T, p) ∣ m), g m‖ ≤
              (1 + M_P) ^ D * E_val := by
            calc _ ≤ ∑ T ∈ P_set.powersetCard d, ((1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * E_val :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun T hT => hT_bd d hd T hT)
              _ = (∑ T ∈ P_set.powersetCard d, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * E_val := (Finset.sum_mul _ _ _).symm
              _ ≤ (M_P ^ d / (d.factorial : ℝ)) * E_val :=
                  mul_le_mul_of_nonneg_right (sum_powersetCard_inv_prod_le (fun p hp => (Finset.mem_filter.mp hp).2.pos) d) hE_nn
              _ ≤ (1 + M_P) ^ D * E_val := by
                  refine mul_le_mul_of_nonneg_right ?_ hE_nn
                  calc M_P ^ d / (d.factorial : ℝ) ≤ M_P ^ d :=
                        div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos d)
                    _ ≤ (1 + M_P) ^ d := pow_le_pow_left₀ hMP_nn (by linarith) d
                    _ ≤ (1 + M_P) ^ D := pow_le_pow_right₀ (by linarith) (Finset.mem_range.mp hd).le
          exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans hinner
      _ = (D : ℝ) * (1 + M_P) ^ D * E_val := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add hmain_bd htail_bd)

/-- Non-vacuity witness for `T3D_MR_Prop1Part4`. -/
example : |(∑ d ∈ Finset.range 1, ((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * (Nat.choose 1 d : ℝ))| ≤
    (1 : ℝ) * (4 : ℝ) ^ 1 * (Nat.choose 1 1 : ℝ) :=
  abs_alt_choose_sum_le le_rfl le_rfl

end HardGapBarrier1.ShellLowerBound
