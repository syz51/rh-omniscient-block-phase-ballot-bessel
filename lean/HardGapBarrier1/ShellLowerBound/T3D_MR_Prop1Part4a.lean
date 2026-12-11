/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part3
import HardGapBarrier1.ShellLowerBound.T3D_MR_HalaszMuChi

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Part 4: Cofactor Halász Decay)

Proves the uniform pointwise Halász bound on the Ramaré cofactor polynomial for MR16 Proposition 1:
1. `halasz_mu_chi_div_rh`: quantitative Halász decay for the `1/n`-weighted dyadic polynomial
   `∑_{n ∈ Ioc ⌊Y⌋₊ ⌊2 Y⌋₊} (μ(n) χ(n) / n) * n^{-it} = O((log Y)^{-c_h})` for all `|t| ≤ Y²`.
2. `abs_alt_choose_sum_le`: for `w ≥ D ≥ 1`,
   `|∑_{d < D} (-1)^d / (d + 1) * C(w, d)| ≤ D * 4^D * C(w, D)`.
3. `sum_powersetCard_inv_prod_le`: `∑_{T ∈ S.powersetCard k} 1 / ∏ T ≤ (∑_{p ∈ S} 1 / p)^k / k!`.
4. `cofactor_halasz_bound_rh`: uniform pointwise bound on `‖cofactorBucketPoly χ P Q D X Δ r t‖`
   decomposing `1 / (1 + ω)` via `sum_alt_choose_div_eq_inv_succ` into `halasz_mu_chi_div_rh`
   plus an exponentially decaying `4^D M_P^D / D!` tail.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- Elementary summation by parts with monotone non-negative decreasing real weights `w`. -/
private lemma norm_sum_Ioc_mul_antitone_le {M₁ M₂ : ℕ} (a : ℕ → ℂ) (w : ℕ → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hw_nn : ∀ n ∈ Finset.Ioc M₁ M₂, 0 ≤ w n)
    (hw_anti : ∀ n ∈ Finset.Ioc M₁ M₂, n + 1 ≤ M₂ → w (n + 1) ≤ w n)
    (hS_bd : ∀ k ∈ Finset.Ioc M₁ M₂, ‖∑ m ∈ Finset.Ioc M₁ k, a m‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M₁ M₂, a n * (w n : ℂ)‖ ≤ if M₁ < M₂ then B * w (M₁ + 1) else 0 := by
  by_cases hlt : M₁ < M₂
  · simp only [hlt, ↓reduceIte]
    let S : ℕ → ℂ := fun k => ∑ m ∈ Finset.Ioc M₁ k, a m
    have hparts : ∀ k : ℕ, M₁ < k → k ≤ M₂ →
        ∑ n ∈ Finset.Ioc M₁ k, a n * (w n : ℂ) =
          S k * (w k : ℂ) + ∑ n ∈ Finset.Ico (M₁ + 1) k, S n * ((w n - w (n + 1) : ℝ) : ℂ) := by
      intro k hk1 hk2
      induction k with
      | zero => omega
      | succ j ih =>
          by_cases hj : j = M₁
          · rw [hj]
            have hI : Finset.Ioc M₁ (M₁ + 1) = {M₁ + 1} := by ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
            simp [S, hI]
          · have hI1 : Finset.Ioc M₁ (j + 1) = insert (j + 1) (Finset.Ioc M₁ j) := by
              ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            have hI2 : Finset.Ico (M₁ + 1) (j + 1) = insert j (Finset.Ico (M₁ + 1) j) := by
              ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hI1, Finset.sum_insert (by simp), ih (by omega) (by omega), hI2, Finset.sum_insert (by simp)]
            have hS_step : S (j + 1) = S j + a (j + 1) := by
              dsimp only [S]; rw [hI1, Finset.sum_insert (by simp)]; ring
            rw [hS_step]; push_cast; ring
    rw [hparts M₂ hlt le_rfl]
    have htele : w M₂ + ∑ n ∈ Finset.Ico (M₁ + 1) M₂, (w n - w (n + 1)) = w (M₁ + 1) := by
      have hgen : ∀ k : ℕ, M₁ < k → w k + ∑ n ∈ Finset.Ico (M₁ + 1) k, (w n - w (n + 1)) = w (M₁ + 1) := by
        intro k hk; induction k with
        | zero => omega
        | succ j ih =>
            by_cases hj : j = M₁
            · subst hj; simp
            · have hI2 : Finset.Ico (M₁ + 1) (j + 1) = insert j (Finset.Ico (M₁ + 1) j) := by
                ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hI2, Finset.sum_insert (by simp)]; linarith [ih (by omega)]
      exact hgen M₂ hlt
    have h1 : ‖S M₂ * (w M₂ : ℂ)‖ ≤ B * w M₂ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn M₂ (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩))]
      exact mul_le_mul_of_nonneg_right (hS_bd M₂ (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩))
        (hw_nn M₂ (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩))
    have h2 : ‖∑ n ∈ Finset.Ico (M₁ + 1) M₂, S n * ((w n - w (n + 1) : ℝ) : ℂ)‖ ≤
        B * ∑ n ∈ Finset.Ico (M₁ + 1) M₂, (w n - w (n + 1)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hI := Finset.mem_Ico.mp hn
      have hn_in : n ∈ Finset.Ioc M₁ M₂ := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hdiff_nn : 0 ≤ w n - w (n + 1) := sub_nonneg.mpr (hw_anti n hn_in (by omega))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_right (hS_bd n hn_in) hdiff_nn
    calc ‖S M₂ * (w M₂ : ℂ) + ∑ n ∈ Finset.Ico (M₁ + 1) M₂, S n * ((w n - w (n + 1) : ℝ) : ℂ)‖
        ≤ ‖S M₂ * (w M₂ : ℂ)‖ + ‖∑ n ∈ Finset.Ico (M₁ + 1) M₂, S n * ((w n - w (n + 1) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ B * w M₂ + B * ∑ n ∈ Finset.Ico (M₁ + 1) M₂, (w n - w (n + 1)) := add_le_add h1 h2
      _ = B * (w M₂ + ∑ n ∈ Finset.Ico (M₁ + 1) M₂, (w n - w (n + 1))) := by ring
      _ = B * w (M₁ + 1) := by rw [htele]
  · simp only [hlt, ↓reduceIte]
    have hemp : Finset.Ioc M₁ M₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [hemp]

/-- **`1/n`-Weighted Quantitative Halász Decay under RH (`halasz_mu_chi_div_rh`):**
Under `RiemannHypothesis`, for every `q ≥ 1` and `χ : DirichletCharacter ℂ q`, there exist
`c_h, C_h > 0` (`c_h ≤ 1/2`) such that for all `Y ≥ 16` and `|u| ≤ Y²`:
`‖∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ((μ n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(u : ℂ) * I)‖ ≤ C_h * (Real.log Y) ^ (-c_h)`. -/
theorem halasz_mu_chi_div_rh (hRH : RiemannHypothesis) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∃ c_h C_h : ℝ, 0 < c_h ∧ c_h ≤ 1 / 2 ∧ 0 < C_h ∧
      ∀ Y : ℝ, 16 ≤ Y → ∀ u : ℝ, |u| ≤ Y ^ 2 →
        ‖∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
            ((ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(u : ℂ) * I)‖ ≤
          C_h * (Real.log Y) ^ (-c_h) := by
  obtain ⟨c_h, C_p, hch_pos, hch_le16, hCp_pos, hpref⟩ := halasz_mu_chi_log_prefix_rh hRH χ
  refine ⟨c_h, 2 * C_p, hch_pos, by linarith, by positivity, fun Y hY u hu => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hlogY_gt2 : 2 < Real.log Y := by
    have h1 : Real.exp 2 < 16 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have h2 := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h1 hY)
    rwa [Real.log_exp] at h2
  have hlogY_pos : 0 < Real.log Y := by linarith
  let b : ℕ → ℂ := fun n =>
    (ArithmeticFunction.moebius n : ℂ) * χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)
  let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  have hrew : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        ((ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(u : ℂ) * I) =
      ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, b n * (w n : ℂ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_gt : Y < (n : ℝ) := by
      have : (⌊Y⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
      linarith [Nat.lt_floor_add_one Y]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hlogn_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne'
    dsimp only [b, w]
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_natCast]
    field_simp [hn_ne, hlogn_ne]
  rw [hrew]
  have hS_bd : ∀ k ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      ‖∑ m ∈ Finset.Ioc ⌊Y⌋₊ k, b m‖ ≤ 2 * C_p * Y * (Real.log Y) ^ (1 - c_h) := fun k hk => by
    have hI := Finset.mem_Ioc.mp hk
    have hk_ge : Y ≤ (k : ℝ) := by
      have : (⌊Y⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hI.1
      linarith [Nat.lt_floor_add_one Y]
    have hk_le : (k : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by positivity)).mp hI.2
    have hsp : Finset.Ioc 0 k = Finset.Ioc 0 ⌊Y⌋₊ ∪ Finset.Ioc ⌊Y⌋₊ k := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc 0 ⌊Y⌋₊) (Finset.Ioc ⌊Y⌋₊ k) :=
      Finset.disjoint_left.mpr fun m h1 h2 => by have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hdiff : ∑ m ∈ Finset.Ioc ⌊Y⌋₊ k, b m = (∑ m ∈ Finset.Ioc 0 k, b m) - ∑ m ∈ Finset.Ioc 0 ⌊Y⌋₊, b m := by
      rw [hsp, Finset.sum_union hdisj]; ring
    rw [hdiff]
    have h1 := hpref Y hY u hu (k : ℝ) hk_ge hk_le
    rw [Nat.floor_natCast] at h1
    have h2 := hpref Y hY u hu Y le_rfl (by linarith)
    exact (norm_sub_le _ _).trans (by linarith)
  have habel := norm_sum_Ioc_mul_antitone_le b w (B := 2 * C_p * Y * (Real.log Y) ^ (1 - c_h))
    (by positivity)
    (fun n hn => by
      have hn_gt : Y < (n : ℝ) := by
        have : (⌊Y⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
        linarith [Nat.lt_floor_add_one Y]
      dsimp only [w]; have := Real.log_pos (by linarith : 1 < (n : ℝ)); positivity)
    (fun n hn _ => by
      have hn_gt : Y < (n : ℝ) := by
        have : (⌊Y⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
        linarith [Nat.lt_floor_add_one Y]
      dsimp only [w]
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      refine one_div_le_one_div_of_le (mul_pos (by linarith) hlogn) ?_
      exact mul_le_mul (by push_cast; linarith) (Real.log_le_log (by linarith) (by push_cast; linarith)) hlogn.le (by positivity))
    hS_bd
  refine habel.trans ?_
  split_ifs with hlt
  · have hM1_gt : Y < ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one Y
    have hw_le : w (⌊Y⌋₊ + 1) ≤ 1 / (Y * Real.log Y) := by
      dsimp only [w]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul hM1_gt.le (Real.log_le_log hY_pos hM1_gt.le) hlogY_pos.le (by positivity))
    calc 2 * C_p * Y * (Real.log Y) ^ (1 - c_h) * w (⌊Y⌋₊ + 1)
        ≤ 2 * C_p * Y * (Real.log Y) ^ (1 - c_h) * (1 / (Y * Real.log Y)) :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ = 2 * C_p * (Real.log Y) ^ (-c_h) := by
          rw [show (1 - c_h : ℝ) = 1 + (-c_h) by ring, Real.rpow_add hlogY_pos, Real.rpow_one]
          field_simp [hY_pos.ne', hlogY_pos.ne']
  · positivity

/-- Elementary bound on the alternating binomial sum for `w ≥ D ≥ 1`:
`|∑_{d < D} (-1)^d / (d + 1) * C(w, d)| ≤ D * 4^D * C(w, D)`. -/
lemma abs_alt_choose_sum_le {w D : ℕ} (_hD : 1 ≤ D) (hw : D ≤ w) :
    |∑ d ∈ Finset.range D, ((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * (Nat.choose w d : ℝ)| ≤
      (D : ℝ) * (4 : ℝ) ^ D * (Nat.choose w D : ℝ) := by
  have h1 : |∑ d ∈ Finset.range D, ((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * (Nat.choose w d : ℝ)| ≤
      ∑ d ∈ Finset.range D, (Nat.choose w d : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ)), abs_of_nonneg (Nat.cast_nonneg _)]
    have hinv : (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos d) (by positivity)
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hinv
  have hterm : ∀ d ∈ Finset.range D, (Nat.choose w d : ℝ) ≤ (4 : ℝ) ^ D * (Nat.choose w D : ℝ) := fun d hd => by
    have hd_lt : d < D := Finset.mem_range.mp hd
    by_cases h2D : 2 * D ≤ w
    · have hmono : Nat.choose w d ≤ Nat.choose w D := by
        have hstep : ∀ k, k < D → Nat.choose w k ≤ Nat.choose w (k + 1) := fun k hk => by
          have hid := Nat.choose_succ_right_eq w k
          have hle : k + 1 ≤ w - k := by omega
          nlinarith
        have hrec : ∀ j, d + j ≤ D → Nat.choose w d ≤ Nat.choose w (d + j) := fun j => by
          induction j with
          | zero => intro _; simp
          | succ m ih => intro hm; exact (ih (by omega)).trans (hstep (d + m) (by omega))
        simpa [Nat.add_sub_cancel' hd_lt.le] using hrec (D - d) (by omega)
      have h14 : (1 : ℝ) ≤ (4 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      calc (Nat.choose w d : ℝ) ≤ (Nat.choose w D : ℝ) := Nat.cast_le.mpr hmono
        _ ≤ (4 : ℝ) ^ D * (Nat.choose w D : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) h14
    · have hw_lt : w ≤ 2 * D := by omega
      have hc_le : Nat.choose w d ≤ 2 ^ w := by
        rw [← Nat.sum_range_choose w]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hpow : (2 : ℕ) ^ w ≤ 4 ^ D := by
        calc 2 ^ w ≤ 2 ^ (2 * D) := Nat.pow_le_pow_right (by norm_num) hw_lt
          _ = (2 ^ 2) ^ D := by rw [pow_mul]
          _ = 4 ^ D := by norm_num
      have hcD_ge1 : 1 ≤ Nat.choose w D := Nat.choose_pos hw
      calc (Nat.choose w d : ℝ) ≤ ((4 : ℕ) ^ D : ℝ) := by exact_mod_cast hc_le.trans hpow
        _ = (4 : ℝ) ^ D * 1 := by push_cast; ring
        _ ≤ (4 : ℝ) ^ D * (Nat.choose w D : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hcD_ge1) (by positivity)
  calc _ ≤ ∑ d ∈ Finset.range D, (Nat.choose w d : ℝ) := h1
    _ ≤ ∑ _d ∈ Finset.range D, ((4 : ℝ) ^ D * (Nat.choose w D : ℝ)) := Finset.sum_le_sum hterm
    _ = (D : ℝ) * (4 : ℝ) ^ D * (Nat.choose w D : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Subset-product reciprocal bound: `∑ T ∈ S.powersetCard k, 1 / ∏ p ∈ T, p ≤ (∑ p ∈ S, 1 / p)^k / k!`. -/
lemma sum_powersetCard_inv_prod_le {S : Finset ℕ} (_hS : ∀ p ∈ S, 0 < p) (k : ℕ) :
    ∑ T ∈ S.powersetCard k, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) ≤
      (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ k / (k.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀ hfac_pos]
  let U := Fintype.piFinset (fun _ : Fin k => S)
  let U_inj := U.filter (fun u => Function.Injective u)
  have hpow_eq : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ k =
      ∑ u ∈ U, (1 : ℝ) / ((∏ i : Fin k, u i : ℕ) : ℝ) := by
    have h1 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ k = ∏ _i : Fin k, ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      simp [Finset.prod_const]
    rw [h1, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hpow_eq]
  have hsub : U_inj ⊆ U := Finset.filter_subset _ _
  have hmaps : ∀ u ∈ U_inj, Finset.univ.image u ∈ S.powersetCard k := fun u hu => by
    have ⟨huU, hinj⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_powersetCard.mpr ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact Fintype.mem_piFinset.mp huU i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hfib_card : ∀ T ∈ S.powersetCard k,
      (U_inj.filter (fun u => Finset.univ.image u = T)).card = k.factorial := fun T hT => by
    have ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have heq_equiv : (U_inj.filter (fun u => Finset.univ.image u = T)).card = Fintype.card (Fin k ≃ T) := by
      refine Finset.card_bij (fun u hu => Equiv.ofBijective (fun i => ⟨u i, by
          have := (Finset.mem_filter.mp hu).2; rw [← this]; exact Finset.mem_image_of_mem u (Finset.mem_univ i)⟩) ?_) ?_ ?_ ?_
      · have ⟨hu_in, himg⟩ := Finset.mem_filter.mp hu
        have hinj := (Finset.mem_filter.mp hu_in).2
        refine ⟨fun i₁ i₂ h => hinj (congrArg Subtype.val h), fun ⟨p, hp⟩ => ?_⟩
        rw [← himg] at hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨i, rfl⟩
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ _ u₂ _ h; funext i; exact congrArg Subtype.val (Equiv.congr_fun h i)
      · intro e _
        refine ⟨fun i => (e i).1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i => hTS (e i).2, fun i₁ i₂ h => e.injective (Subtype.ext h)⟩, ?_⟩, ?_⟩
        · ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hp => ⟨e.symm ⟨p, hp⟩, by simp⟩⟩
        · ext i; rfl
    rw [heq_equiv, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hTcard])), Fintype.card_fin]
  have hfib_sum : (∑ T ∈ S.powersetCard k, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * (k.factorial : ℝ) =
      ∑ u ∈ U_inj, (1 : ℝ) / ((∏ i : Fin k, u i : ℕ) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hconst : ∀ u ∈ U_inj.filter (fun u => Finset.univ.image u = T),
        (1 : ℝ) / ((∏ i : Fin k, u i : ℕ) : ℝ) = (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := fun u hu => by
      have ⟨hu_in, himg⟩ := Finset.mem_filter.mp hu
      have hinj := (Finset.mem_filter.mp hu_in).2
      rw [← himg, Finset.prod_image (fun i₁ _ i₂ _ h => hinj h)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib_card T hT, nsmul_eq_mul, mul_comm]
  rw [hfib_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- Helper: `C(omegaIcc P Q m, d) = ∑_{T ∈ P_set.powersetCard d} 1_{(∏ T) ∣ m}`. -/
lemma choose_omegaIcc_eq_sum_powersetCard (P Q d m : ℕ) :
    (Nat.choose (omegaIcc P Q m) d : ℝ) =
      ∑ T ∈ ((Finset.Icc P Q).filter Nat.Prime).powersetCard d,
        if (∏ p ∈ T, p) ∣ m then (1 : ℝ) else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hsub_eq : (((Finset.Icc P Q).filter Nat.Prime).powersetCard d).filter (fun T => (∏ p ∈ T, p) ∣ m) =
      ((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ∣ m)).powersetCard d := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hTP, hTc⟩, hdvd⟩
      refine ⟨fun p hp => ?_, hTc⟩
      have hpP := hTP hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpP).1, (Finset.mem_filter.mp hpP).2,
        dvd_trans (Finset.dvd_prod_of_mem id hp) hdvd⟩
    · rintro ⟨hTsub, hTc⟩
      refine ⟨⟨fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hTsub hp)).1,
        (Finset.mem_filter.mp (hTsub hp)).2.1⟩, hTc⟩, ?_⟩
      have hprod_dvd : ∀ (A : Finset ℕ), (∀ p ∈ A, p.Prime ∧ p ∣ m) → (∏ p ∈ A, p) ∣ m := by
        intro A; induction A using Finset.induction_on with
        | empty => intro _; simp
        | @insert p A' hp ih =>
            intro hA; rw [Finset.prod_insert hp]
            have ⟨hpr, hpm⟩ := hA p (Finset.mem_insert_self p A')
            have hA' := ih (fun q hq => hA q (Finset.mem_insert_of_mem hq))
            have hcop : Nat.Coprime p (∏ q ∈ A', q) := Nat.Coprime.prod_right fun q hq =>
              hpr.coprime_iff_not_dvd.mpr fun hd =>
                hp (((Nat.prime_dvd_prime_iff_eq hpr (hA q (Finset.mem_insert_of_mem hq)).1).mp hd) ▸ hq)
            exact hcop.mul_dvd_of_dvd_of_dvd hpm hA'
      exact hprod_dvd T (fun p hp => (Finset.mem_filter.mp (hTsub hp)).2)
  rw [hsub_eq, Finset.card_powersetCard]; rfl

/-- Helper: count of multiples of `k ≥ 1` in `Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊` is at most `2 * M / k`. -/
lemma card_Ioc_multiples_le {M : ℝ} (hM : 0 ≤ M) {k : ℕ} (hk : 0 < k) :
    (((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun m => k ∣ m)).card : ℝ) ≤ 2 * M / (k : ℝ) := by
  set I_M := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  have hcard : (I_M.filter (fun m => k ∣ m)).card ≤ ⌊2 * M⌋₊ / k := by
    have hinj : Set.InjOn (fun m => m / k) ((I_M.filter (fun m => k ∣ m) : Finset ℕ) : Set ℕ) := by
      intro m₁ h1 m₂ h2 hdiv; dsimp only at hdiv
      rw [← Nat.div_mul_cancel (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2,
        ← Nat.div_mul_cancel (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2, hdiv]
    have hsub : (I_M.filter (fun m => k ∣ m)).image (fun m => m / k) ⊆ Finset.Icc 1 (⌊2 * M⌋₊ / k) := fun j hj => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
      have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Finset.mem_filter.mp hm).2) hk,
        Nat.div_le_div_right hmI.2⟩
    calc _ = ((I_M.filter (fun m => k ∣ m)).image (fun m => m / k)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (⌊2 * M⌋₊ / k)).card := Finset.card_le_card hsub
      _ = ⌊2 * M⌋₊ / k := by simp
  calc ((I_M.filter (fun m => k ∣ m)).card : ℝ) ≤ ((⌊2 * M⌋₊ / k : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ (⌊2 * M⌋₊ : ℝ) / (k : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr (by exact_mod_cast Nat.div_mul_le_self _ _)
    _ ≤ (2 * M) / (k : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)


/-- Non-vacuity witness for `T3D_MR_Prop1Part4a`. -/
example : |(∑ d ∈ Finset.range 1, ((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * (Nat.choose 1 d : ℝ))| ≤
    (1 : ℝ) * (4 : ℝ) ^ 1 * (Nat.choose 1 1 : ℝ) :=
  abs_alt_choose_sum_le le_rfl le_rfl

end HardGapBarrier1.ShellLowerBound
