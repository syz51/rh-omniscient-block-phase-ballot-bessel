/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs
import HardGapBarrier1.T1_EulerLattice
import FormalMath.Zeta23.Statement.SeamClosed

/-!
# Track 2A — Euler Lattice Majorization & Hard-Gap Zero Extraction (`T2A_LatticeHelpers`)

Pure-Mathlib combinatorial and Euler-product helpers for `T2A_HadamardShift`:
1. `eulerShiftedProd_mono` & `eulerShiftedProd_le_limit`: finite-product ceiling for `eulerShiftedProd`.
2. `prod_one_add_sq_div_le_sinh`: `∏_{j=0}^{N-1} (1 + d² / (j + 1)²) ≤ sinh(π d) / (π d)`.
3. `separated_finset_hadamard_le`: bounds the Hadamard sum over any `h`-separated finite set
   with distance `≥ d_min * h` from `t` by `(1/2) log (eulerRatio (α/h) ((α+δ)/h) (sin(π d_min)²))`.
4. `separated_erase_zero_hadamard_le`: bounds the simple-zero sum over `S.erase γ₀` by
   `log (sinh(π δ / h) / (π δ / h))`.
5. `hardgap_near_zeros_finset` & `tsum_split_near_far`: extracts the finite set `S` of near
   critical-line zero ordinates in `[T₀ / 2, 3 * T₀]` with multiplicity `1` and uniform spacing.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Filter Topology

namespace HardGapBarrier1.HadamardBFH

noncomputable section

/-! ## 1. Finite-Product Euler Bounds & Separated-Lattice Majorization -/

lemma eulerShiftedProd_mono {θ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : Real.sin (Real.pi * θ) ≠ 0 ∨ a ≠ 0) :
    Monotone (eulerShiftedProd θ a b) := by
  apply monotone_nat_of_le_succ
  intro N
  rw [eulerShiftedProd_succ]
  have hfac : ∀ n : ℤ, (1 : ℝ) ≤ (b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2) := by
    intro n
    rw [one_le_div (add_sq_pos_of_sin_or_ne h n)]
    have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    linarith
  have hp_nn : 0 ≤ eulerShiftedProd θ a b N := by
    unfold eulerShiftedProd
    exact Finset.prod_nonneg fun n _ => le_trans zero_le_one (hfac n)
  have hf1 : (1 : ℝ) ≤ (b ^ 2 + ((((N : ℕ) + 1 : ℕ) : ℝ) + θ) ^ 2) /
      (a ^ 2 + ((((N : ℕ) + 1 : ℕ) : ℝ) + θ) ^ 2) := by
    simpa using hfac ((N + 1 : ℕ) : ℤ)
  have hf2 : (1 : ℝ) ≤ (b ^ 2 + (-((((N : ℕ) + 1 : ℕ) : ℝ)) + θ) ^ 2) /
      (a ^ 2 + (-((((N : ℕ) + 1 : ℕ) : ℝ)) + θ) ^ 2) := by
    simpa using hfac (-((N + 1 : ℕ) : ℤ))
  exact le_mul_of_one_le_right hp_nn (one_le_mul_of_one_le_of_one_le hf1 hf2)

lemma eulerShiftedProd_le_limit {θ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : Real.sin (Real.pi * θ) ≠ 0 ∨ a ≠ 0) (N : ℕ) :
    eulerShiftedProd θ a b N ≤ eulerRatio a b (Real.sin (Real.pi * θ) ^ 2) :=
  ge_of_tendsto (tendsto_euler_shifted_prod h)
    (eventually_atTop.mpr ⟨N, fun _ hNM => eulerShiftedProd_mono ha hab h hNM⟩)

/-- Exact finite-product upper bound: `∏_{j=0}^{N-1} (1 + d² / (j + 1)²) ≤ sinh(π d) / (π d)`. -/
theorem prod_one_add_sq_div_le_sinh {d : ℝ} (hd : 0 < d) (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + d ^ 2 / (((j : ℝ) + 1) ^ 2)) ≤
      Real.sinh (Real.pi * d) / (Real.pi * d) := by
  have hpi_d : 0 < Real.pi * d := mul_pos Real.pi_pos hd
  have hfac_eq : ∀ j : ℕ,
      ‖(1 : ℂ) - ((d : ℂ) * Complex.I) ^ 2 / (((j : ℂ) + 1) ^ 2)‖ =
        1 + d ^ 2 / (((j : ℝ) + 1) ^ 2) := by
    intro j
    have h1 : (1 : ℂ) - ((d : ℂ) * Complex.I) ^ 2 / (((j : ℂ) + 1) ^ 2) =
        ((1 + d ^ 2 / (((j : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [mul_pow, Complex.I_sq]; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsin_norm : ‖Complex.sin ((Real.pi : ℂ) * ((d : ℂ) * Complex.I))‖ =
      Real.sinh (Real.pi * d) := by
    have hsq := norm_sq_sin_pi_add_mul_I 0 d
    simp only [Complex.ofReal_zero, zero_add, mul_zero, Real.sin_zero, zero_pow two_ne_zero,
      zero_add] at hsq
    have hsh : 0 ≤ Real.sinh (Real.pi * d) := by
      rw [Real.sinh_eq]
      have := Real.exp_le_exp.mpr (show -(Real.pi * d) ≤ Real.pi * d by linarith)
      linarith
    nlinarith [norm_nonneg (Complex.sin ((Real.pi : ℂ) * ((d : ℂ) * Complex.I)))]
  have htend : Tendsto (fun M : ℕ =>
      (Real.pi * d) * ∏ j ∈ Finset.range M, (1 + d ^ 2 / (((j : ℝ) + 1) ^ 2)))
      atTop (𝓝 (Real.sinh (Real.pi * d))) := by
    have h0 := (continuous_norm.tendsto _).comp (Complex.tendsto_euler_sin_prod ((d : ℂ) * Complex.I))
    rw [hsin_norm] at h0
    refine h0.congr fun M => ?_
    simp only [Function.comp_apply, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, abs_of_pos hd, hfac_eq]
  have hmono : Monotone (fun M : ℕ =>
      (Real.pi * d) * ∏ j ∈ Finset.range M, (1 + d ^ 2 / (((j : ℝ) + 1) ^ 2))) := by
    apply monotone_nat_of_le_succ
    intro M
    rw [Finset.prod_range_succ]
    have hp_nn : 0 ≤ (Real.pi * d) * ∏ j ∈ Finset.range M, (1 + d ^ 2 / (((j : ℝ) + 1) ^ 2)) :=
      mul_nonneg hpi_d.le (Finset.prod_nonneg fun _ _ => by positivity)
    have hge1 : 1 ≤ 1 + d ^ 2 / (((M : ℝ) + 1) ^ 2) := by
      linarith [div_nonneg (sq_nonneg d) (sq_nonneg ((M : ℝ) + 1))]
    rw [← mul_assoc]
    exact le_mul_of_one_le_right hp_nn hge1
  have hle : (Real.pi * d) * ∏ j ∈ Finset.range N, (1 + d ^ 2 / (((j : ℝ) + 1) ^ 2)) ≤
      Real.sinh (Real.pi * d) :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨N, fun _ hNM => hmono hNM⟩)
  exact (le_div_iff₀' hpi_d).mpr hle

lemma log_ratio_anti_sq {a b x y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hx_pos : 0 < a ^ 2 + x ^ 2) (hxy : x ^ 2 ≤ y ^ 2) :
    Real.log ((b ^ 2 + y ^ 2) / (a ^ 2 + y ^ 2)) ≤ Real.log ((b ^ 2 + x ^ 2) / (a ^ 2 + x ^ 2)) := by
  have hab2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  have hy_pos : 0 < a ^ 2 + y ^ 2 := by linarith
  have hby_pos : 0 < b ^ 2 + y ^ 2 := by linarith
  apply Real.log_le_log (div_pos hby_pos hy_pos)
  rw [div_le_div_iff₀ hy_pos hx_pos]
  nlinarith

lemma orderEmb_sub_ge_mul {S : Finset ℝ} {h : ℝ} (_hh : 0 ≤ h)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → h ≤ y - x) (i j : Fin S.card) (hij : i ≤ j) :
    (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * h ≤ S.orderEmbOfFin rfl j - S.orderEmbOfFin rfl i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ (j : ℕ) from hij)
  have hcast : ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) = (k : ℝ) := by
    have : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) + (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [hcast]
  clear hcast
  induction k generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq; simp
  | succ k ih =>
    have hj_prev : (i : ℕ) + k < S.card := by omega
    let j' : Fin S.card := ⟨(i : ℕ) + k, hj_prev⟩
    have hstep := ih j' (show i ≤ j' from Nat.le_add_right _ _) rfl
    have hlt : S.orderEmbOfFin rfl j' < S.orderEmbOfFin rfl j :=
      (S.orderEmbOfFin rfl).strictMono (show j' < j by change (i : ℕ) + k < (j : ℕ); omega)
    have hgap := hsep _ (S.orderEmbOfFin_mem rfl j') _ (S.orderEmbOfFin_mem rfl j) hlt
    have hsucc : (((k + 1 : ℕ) : ℝ)) * h = (k : ℝ) * h + h := by push_cast; ring
    linarith

lemma sum_orderEmb_eq (S : Finset ℝ) (f : ℝ → ℝ) :
    ∑ x ∈ S, f x = ∑ i : Fin S.card, f (S.orderEmbOfFin rfl i) := by
  symm
  refine Finset.sum_bij (fun i _ => S.orderEmbOfFin rfl i)
    (fun i _ => S.orderEmbOfFin_mem rfl i)
    (fun _ _ _ _ h => (S.orderEmbOfFin rfl).injective h)
    (fun x hx => ?_) (fun _ _ => rfl)
  have hr : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, hi⟩ := hr; exact ⟨i, Finset.mem_univ i, hi⟩

lemma sum_orderEmb_rev_eq (S : Finset ℝ) (f : ℝ → ℝ) :
    ∑ x ∈ S, f x = ∑ j : Fin S.card, f (S.orderEmbOfFin rfl j.rev) := by
  rw [sum_orderEmb_eq]
  symm
  refine Finset.sum_bij (fun j _ => j.rev) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.rev_injective h)
    (fun i _ => ⟨i.rev, Finset.mem_univ _, Fin.rev_rev i⟩) (fun _ _ => rfl)

/-- **Lattice Majorization Lemma:** Any `h`-separated finite set `S ⊆ ℝ` with minimum distance
`d_min * h` (`0 ≤ d_min ≤ 1/2`) from `t` has Hadamard sum bounded by the Euler lattice ratio at `d_min`. -/
theorem separated_finset_hadamard_le {S : Finset ℝ} {t h α δ d_min : ℝ}
    (hh : 0 < h) (hα : 0 ≤ α) (hδ : 0 < δ) (hd0 : 0 ≤ d_min) (hd_half : d_min ≤ 1 / 2)
    (hpos_cond : 0 < d_min ∨ 0 < α)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → h ≤ y - x)
    (hdist : ∀ x ∈ S, d_min * h ≤ |t - x|) :
    (∑ x ∈ S, (1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - x) ^ 2) / (α ^ 2 + (t - x) ^ 2))) ≤
      (1 / 2 : ℝ) * Real.log (eulerRatio (α / h) ((α + δ) / h) (Real.sin (Real.pi * d_min) ^ 2)) := by
  classical
  let SR : Finset ℝ := S.filter (fun x => t ≤ x)
  let SL : Finset ℝ := S.filter (fun x => x < t)
  have hθ_ex : ∃ θ : ℝ, d_min ≤ θ ∧ θ ≤ 1 - d_min ∧
      (∀ x ∈ SR, θ * h ≤ x - t) ∧ (∀ x ∈ SL, (1 - θ) * h ≤ t - x) := by
    by_cases hR : ∃ x ∈ SR, x - t < h / 2
    · have hSR_ne : SR.Nonempty := by obtain ⟨x, hx, _⟩ := hR; exact ⟨x, hx⟩
      let x₀ := SR.min' hSR_ne
      have hx₀_mem : x₀ ∈ SR := SR.min'_mem hSR_ne
      have hx₀_S : x₀ ∈ S := (Finset.mem_filter.mp hx₀_mem).1
      have hx₀_ge : t ≤ x₀ := (Finset.mem_filter.mp hx₀_mem).2
      have hx₀_lt : x₀ - t < h / 2 := by obtain ⟨x, hx, hlt⟩ := hR; linarith [SR.min'_le x hx]
      refine ⟨(x₀ - t) / h, ?_, ?_, ?_, ?_⟩
      · rw [le_div_iff₀ hh]
        have hd := hdist x₀ hx₀_S; rwa [abs_of_nonpos (by linarith), neg_sub] at hd
      · rw [div_le_iff₀ hh]; nlinarith
      · intro x hx; rw [div_mul_cancel₀ _ hh.ne']; linarith [SR.min'_le x hx]
      · intro x hx
        have hgap := hsep x (Finset.mem_filter.mp hx).1 x₀ hx₀_S (by linarith [(Finset.mem_filter.mp hx).2])
        have : (1 - (x₀ - t) / h) * h = h - (x₀ - t) := by field_simp [hh.ne']
        linarith
    · by_cases hL : ∃ x ∈ SL, t - x < h / 2
      · have hSL_ne : SL.Nonempty := by obtain ⟨x, hx, _⟩ := hL; exact ⟨x, hx⟩
        let y₀ := SL.max' hSL_ne
        have hy₀_mem : y₀ ∈ SL := SL.max'_mem hSL_ne
        have hy₀_S : y₀ ∈ S := (Finset.mem_filter.mp hy₀_mem).1
        have hy₀_lt : y₀ < t := (Finset.mem_filter.mp hy₀_mem).2
        have hy₀_close : t - y₀ < h / 2 := by obtain ⟨x, hx, hlt⟩ := hL; linarith [SL.le_max' x hx]
        refine ⟨1 - (t - y₀) / h, ?_, ?_, ?_, ?_⟩
        · have : (t - y₀) / h < 1 / 2 := (div_lt_iff₀ hh).mpr (by linarith); linarith
        · have hd := hdist y₀ hy₀_S; rw [abs_of_pos (by linarith)] at hd
          have : d_min ≤ (t - y₀) / h := (le_div_iff₀ hh).mpr hd; linarith
        · intro x hx
          have hgap := hsep y₀ hy₀_S x (Finset.mem_filter.mp hx).1 (by linarith [(Finset.mem_filter.mp hx).2])
          have : (1 - (t - y₀) / h) * h = h - (t - y₀) := by field_simp [hh.ne']
          linarith
        · intro x hx
          have : (1 - (1 - (t - y₀) / h)) * h = t - y₀ := by field_simp [hh.ne']; ring
          linarith [SL.le_max' x hx]
      · push Not at hR hL
        exact ⟨1 / 2, hd_half, by linarith, fun x hx => by linarith [hR x hx],
          fun x hx => by linarith [hL x hx]⟩
  obtain ⟨θ, hθ_lo, hθ_hi, hR_bd, hL_bd⟩ := hθ_ex
  have hsin_ge : Real.sin (Real.pi * d_min) ^ 2 ≤ Real.sin (Real.pi * θ) ^ 2 := by
    have hsin_d_nn : 0 ≤ Real.sin (Real.pi * d_min) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hd0) (by nlinarith [Real.pi_pos])
    rcases le_or_gt θ (1 / 2) with hle | hgt
    · exact pow_le_pow_left₀ hsin_d_nn (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        (mul_le_mul_of_nonneg_left hθ_lo Real.pi_pos.le)) 2
    · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        (mul_le_mul_of_nonneg_left (show d_min ≤ 1 - θ by linarith) Real.pi_pos.le)
      rw [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.sin_pi_sub] at h1
      exact pow_le_pow_left₀ hsin_d_nn h1 2
  have hcond_θ : Real.sin (Real.pi * θ) ≠ 0 ∨ α / h ≠ 0 := by
    rcases hpos_cond with hdpos | hαpos
    · left
      have hsd_pos : 0 < Real.sin (Real.pi * d_min) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hdpos) (by nlinarith [Real.pi_pos])
      intro h0; rw [h0, zero_pow two_ne_zero] at hsin_ge; nlinarith
    · right; exact (div_pos hαpos hh).ne'
  set a : ℝ := α / h
  set b : ℝ := (α + δ) / h
  set N : ℕ := max SR.card SL.card
  have ha0 : 0 ≤ a := div_nonneg hα hh.le
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hh
  have hscale : ∀ x : ℝ,
      ((α + δ) ^ 2 + (t - x) ^ 2) / (α ^ 2 + (t - x) ^ 2) =
        (b ^ 2 + ((t - x) / h) ^ 2) / (a ^ 2 + ((t - x) / h) ^ 2) := by
    intro x; simp only [a, b]; field_simp [hh.ne']
  have hlog_nn : ∀ n : ℤ, 0 ≤ Real.log ((b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2)) := by
    intro n; apply Real.log_nonneg; rw [one_le_div (add_sq_pos_of_sin_or_ne hcond_θ n)]
    linarith [pow_le_pow_left₀ ha0 hab.le 2]
  have hSR_sum : (∑ x ∈ SR, Real.log (((α + δ) ^ 2 + (t - x) ^ 2) / (α ^ 2 + (t - x) ^ 2))) ≤
      ∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        Real.log ((b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2)) := by
    rw [sum_orderEmb_eq]
    have hterm : ∀ i : Fin SR.card,
        Real.log (((α + δ) ^ 2 + (t - SR.orderEmbOfFin rfl i) ^ 2) /
          (α ^ 2 + (t - SR.orderEmbOfFin rfl i) ^ 2)) ≤
        Real.log ((b ^ 2 + (((i : ℕ) : ℝ) + θ) ^ 2) / (a ^ 2 + (((i : ℕ) : ℝ) + θ) ^ 2)) := by
      intro i; rw [hscale]
      let i0 : Fin SR.card := ⟨0, Nat.zero_lt_of_lt i.2⟩
      have hsepR : ∀ x ∈ SR, ∀ y ∈ SR, x < y → h ≤ y - x :=
        fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
      have hdiff := orderEmb_sub_ge_mul hh.le hsepR i0 i (Nat.zero_le (i : ℕ))
      have hbase := hR_bd _ (SR.orderEmbOfFin_mem rfl i0)
      have hi0_val : ((i0 : ℕ) : ℝ) = 0 := rfl
      rw [hi0_val, sub_zero] at hdiff
      have hdiv_ge : ((i : ℕ) : ℝ) + θ ≤ (SR.orderEmbOfFin rfl i - t) / h := (le_div_iff₀ hh).mpr (by linarith)
      have hsq : (((i : ℕ) : ℝ) + θ) ^ 2 ≤ ((t - SR.orderEmbOfFin rfl i) / h) ^ 2 := by
        rw [show ((t - SR.orderEmbOfFin rfl i) / h) ^ 2 = ((SR.orderEmbOfFin rfl i - t) / h) ^ 2 by ring]
        exact pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]) hdiv_ge 2
      exact log_ratio_anti_sq ha0 hab.le (by simpa using add_sq_pos_of_sin_or_ne hcond_θ ((i : ℕ) : ℤ)) hsq
    calc ∑ i : Fin SR.card, Real.log (((α + δ) ^ 2 + (t - SR.orderEmbOfFin rfl i) ^ 2) /
            (α ^ 2 + (t - SR.orderEmbOfFin rfl i) ^ 2))
        ≤ ∑ i : Fin SR.card, Real.log ((b ^ 2 + (((i : ℕ) : ℝ) + θ) ^ 2) /
            (a ^ 2 + (((i : ℕ) : ℝ) + θ) ^ 2)) := Finset.sum_le_sum fun i _ => hterm i
      _ = ∑ m ∈ Finset.range SR.card,
            Real.log ((b ^ 2 + ((m : ℝ) + θ) ^ 2) / (a ^ 2 + ((m : ℝ) + θ) ^ 2)) :=
          Fin.sum_univ_eq_sum_range (fun m : ℕ =>
            Real.log ((b ^ 2 + ((m : ℝ) + θ) ^ 2) / (a ^ 2 + ((m : ℝ) + θ) ^ 2))) SR.card
      _ = ∑ n ∈ (Finset.range SR.card).image (fun m : ℕ => (m : ℤ)),
            Real.log ((b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2)) := by
          rw [Finset.sum_image (g := fun m : ℕ => (m : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h)]; simp only [Int.cast_natCast]
      _ ≤ ∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ),
            Real.log ((b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => hlog_nn n)
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
          rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
  have hSL_sum : (∑ x ∈ SL, Real.log (((α + δ) ^ 2 + (t - x) ^ 2) / (α ^ 2 + (t - x) ^ 2))) ≤
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (-1 : ℤ),
        Real.log ((b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2)) := by
    rw [sum_orderEmb_rev_eq]
    have hterm : ∀ j : Fin SL.card,
        Real.log (((α + δ) ^ 2 + (t - SL.orderEmbOfFin rfl j.rev) ^ 2) /
          (α ^ 2 + (t - SL.orderEmbOfFin rfl j.rev) ^ 2)) ≤
        Real.log ((b ^ 2 + (((-((j : ℕ) + 1 : ℤ) : ℝ) + θ)) ^ 2) /
          (a ^ 2 + (((-((j : ℕ) + 1 : ℤ) : ℝ) + θ)) ^ 2)) := by
      intro j; rw [hscale]
      let topIdx : Fin SL.card := (⟨0, Nat.zero_lt_of_lt j.2⟩ : Fin SL.card).rev
      have hsepL : ∀ x ∈ SL, ∀ y ∈ SL, x < y → h ≤ y - x :=
        fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
      have hj_le_top : j.rev ≤ topIdx := by
        show (j.rev : ℕ) ≤ (topIdx : ℕ); simp [topIdx, Fin.val_rev]; omega
      have hdiff := orderEmb_sub_ge_mul hh.le hsepL j.rev topIdx hj_le_top
      have hbase := hL_bd _ (SL.orderEmbOfFin_mem rfl topIdx)
      have hsub_eq : ((topIdx : ℕ) : ℝ) - ((j.rev : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
        have h1 : (j.rev : ℕ) + (j : ℕ) = (topIdx : ℕ) := by
          simp [topIdx, Fin.val_rev]; omega
        have h2 : ((j.rev : ℕ) : ℝ) + ((j : ℕ) : ℝ) = ((topIdx : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      rw [hsub_eq] at hdiff
      have hdiv_ge : ((j : ℕ) : ℝ) + (1 - θ) ≤ (t - SL.orderEmbOfFin rfl j.rev) / h :=
        (le_div_iff₀ hh).mpr (by linarith)
      have hsq : (((-((j : ℕ) + 1 : ℤ) : ℝ) + θ)) ^ 2 ≤ ((t - SL.orderEmbOfFin rfl j.rev) / h) ^ 2 := by
        rw [show ((-((j : ℕ) + 1 : ℤ) : ℝ) + θ) ^ 2 = (((j : ℕ) : ℝ) + (1 - θ)) ^ 2 by push_cast; ring]
        exact pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]) hdiv_ge 2
      exact log_ratio_anti_sq ha0 hab.le
        (by simpa using add_sq_pos_of_sin_or_ne hcond_θ (-((j : ℕ) + 1 : ℤ))) hsq
    calc ∑ j : Fin SL.card, Real.log (((α + δ) ^ 2 + (t - SL.orderEmbOfFin rfl j.rev) ^ 2) /
            (α ^ 2 + (t - SL.orderEmbOfFin rfl j.rev) ^ 2))
        ≤ ∑ j : Fin SL.card, Real.log ((b ^ 2 + (((-((j : ℕ) + 1 : ℤ) : ℝ) + θ)) ^ 2) /
            (a ^ 2 + (((-((j : ℕ) + 1 : ℤ) : ℝ) + θ)) ^ 2)) := Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ m ∈ Finset.range SL.card,
            Real.log ((b ^ 2 + (((-((m : ℕ) + 1 : ℤ) : ℝ) + θ)) ^ 2) /
              (a ^ 2 + (((-((m : ℕ) + 1 : ℤ) : ℝ) + θ)) ^ 2)) :=
          Fin.sum_univ_eq_sum_range (fun m : ℕ =>
            Real.log ((b ^ 2 + (((-((m : ℕ) + 1 : ℤ) : ℝ) + θ)) ^ 2) /
              (a ^ 2 + (((-((m : ℕ) + 1 : ℤ) : ℝ) + θ)) ^ 2))) SL.card
      _ = ∑ n ∈ (Finset.range SL.card).image (fun m : ℕ => -((m : ℤ) + 1)),
            Real.log ((b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2)) := by
          rw [Finset.sum_image (g := fun m : ℕ => -((m : ℤ) + 1)) (fun _ _ _ _ h => by dsimp only at h; omega)]
          refine Finset.sum_congr rfl fun m _ => by push_cast; rfl
      _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (-1 : ℤ),
            Real.log ((b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => hlog_nn n)
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
          rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
  have hIcc_union : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      Finset.Icc (-(N : ℤ)) (-1 : ℤ) ∪ Finset.Icc (0 : ℤ) (N : ℤ) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc_disj : Disjoint (Finset.Icc (-(N : ℤ)) (-1 : ℤ)) (Finset.Icc (0 : ℤ) (N : ℤ)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hSL_eq : SL = S.filter (fun x => ¬ t ≤ x) := by ext x; simp only [SL, Finset.mem_filter, not_le]
  have hsplit_S : (∑ x ∈ S, Real.log (((α + δ) ^ 2 + (t - x) ^ 2) / (α ^ 2 + (t - x) ^ 2))) =
      (∑ x ∈ SR, Real.log (((α + δ) ^ 2 + (t - x) ^ 2) / (α ^ 2 + (t - x) ^ 2))) +
      (∑ x ∈ SL, Real.log (((α + δ) ^ 2 + (t - x) ^ 2) / (α ^ 2 + (t - x) ^ 2))) := by
    rw [hSL_eq]; exact (Finset.sum_filter_add_sum_filter_not S (fun x => t ≤ x) _).symm
  have hlog_prod : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Real.log ((b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2))) =
      Real.log (eulerShiftedProd θ a b N) := by
    unfold eulerShiftedProd; rw [Real.log_prod]
    intro n _
    exact (div_pos (by linarith [add_sq_pos_of_sin_or_ne hcond_θ n, pow_le_pow_left₀ ha0 hab.le 2])
      (add_sq_pos_of_sin_or_ne hcond_θ n)).ne'
  have hprod_pos : 0 < eulerShiftedProd θ a b N := by
    unfold eulerShiftedProd
    exact Finset.prod_pos fun n _ =>
      div_pos (by linarith [add_sq_pos_of_sin_or_ne hcond_θ n, pow_le_pow_left₀ ha0 hab.le 2])
        (add_sq_pos_of_sin_or_ne hcond_θ n)
  have hden_d : 0 < Real.sin (Real.pi * d_min) ^ 2 + Real.sinh (Real.pi * a) ^ 2 := by
    rcases hpos_cond with hdpos | hαpos
    · have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hdpos) (by nlinarith [Real.pi_pos])
      positivity
    · have hsh : 0 < Real.sinh (Real.pi * a) := by
        rw [Real.sinh_eq]
        have := Real.exp_lt_exp.mpr (show -(Real.pi * a) < Real.pi * a by linarith [mul_pos Real.pi_pos (div_pos hαpos hh)])
        linarith
      positivity
  have hratio_le : eulerRatio a b (Real.sin (Real.pi * θ) ^ 2) ≤
      eulerRatio a b (Real.sin (Real.pi * d_min) ^ 2) := by
    rcases eq_or_lt_of_le hsin_ge with heq | hlt
    · rw [heq]
    · exact (eulerRatio_strictAnti ha0 hab hden_d hlt).le
  have hlog_tot : (∑ x ∈ S, Real.log (((α + δ) ^ 2 + (t - x) ^ 2) / (α ^ 2 + (t - x) ^ 2))) ≤
      Real.log (eulerRatio a b (Real.sin (Real.pi * d_min) ^ 2)) := by
    calc ∑ x ∈ S, Real.log (((α + δ) ^ 2 + (t - x) ^ 2) / (α ^ 2 + (t - x) ^ 2))
        ≤ (∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ),
            Real.log ((b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2))) +
          (∑ n ∈ Finset.Icc (-(N : ℤ)) (-1 : ℤ),
            Real.log ((b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2))) := by
          rw [hsplit_S]; exact add_le_add hSR_sum hSL_sum
      _ = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Real.log ((b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2)) := by
          rw [hIcc_union, Finset.sum_union hIcc_disj]; ring
      _ = Real.log (eulerShiftedProd θ a b N) := hlog_prod
      _ ≤ Real.log (eulerRatio a b (Real.sin (Real.pi * d_min) ^ 2)) :=
          Real.log_le_log hprod_pos (le_trans (eulerShiftedProd_le_limit ha0 hab.le hcond_θ N) hratio_le)
  rw [← Finset.mul_sum]; linarith

/-- **Simple-Zero Erased-Lattice Bound:** For `γ₀ ∈ S` in an `h`-separated finite set `S`,
`∑_{γ ∈ S.erase γ₀} (1/2) log(1 + δ²/(γ₀ - γ)²) ≤ log (sinh(π δ / h) / (π δ / h))`. -/
theorem separated_erase_zero_hadamard_le {S : Finset ℝ} {γ₀ h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hγ₀ : γ₀ ∈ S)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → h ≤ y - x) :
    (∑ γ ∈ S.erase γ₀, (1 / 2 : ℝ) * Real.log (1 + δ ^ 2 / (γ₀ - γ) ^ 2)) ≤
      Real.log (Real.sinh (Real.pi * (δ / h)) / (Real.pi * (δ / h))) := by
  classical
  set d : ℝ := δ / h
  have hd_pos : 0 < d := div_pos hδ hh
  let SR := (S.erase γ₀).filter (fun γ => γ₀ < γ)
  let SL := (S.erase γ₀).filter (fun γ => γ < γ₀)
  have hSL_eq : SL = (S.erase γ₀).filter (fun γ => ¬ γ₀ < γ) := by
    ext γ; simp only [SL, Finset.mem_filter, Finset.mem_erase, not_lt]
    exact ⟨fun ⟨⟨hne, hS⟩, hlt⟩ => ⟨⟨hne, hS⟩, hlt.le⟩,
      fun ⟨⟨hne, hS⟩, hle⟩ => ⟨⟨hne, hS⟩, lt_of_le_of_ne hle hne⟩⟩
  have hSR_SL : (∑ γ ∈ S.erase γ₀, Real.log (1 + δ ^ 2 / (γ₀ - γ) ^ 2)) =
      (∑ γ ∈ SR, Real.log (1 + δ ^ 2 / (γ₀ - γ) ^ 2)) +
      (∑ γ ∈ SL, Real.log (1 + δ ^ 2 / (γ₀ - γ) ^ 2)) := by
    rw [hSL_eq]; exact (Finset.sum_filter_add_sum_filter_not (S.erase γ₀) (fun γ => γ₀ < γ) _).symm
  have hSR_le : (∑ γ ∈ SR, Real.log (1 + δ ^ 2 / (γ₀ - γ) ^ 2)) ≤
      Real.log (Real.sinh (Real.pi * d) / (Real.pi * d)) := by
    rw [sum_orderEmb_eq]
    have hterm : ∀ j : Fin SR.card,
        Real.log (1 + δ ^ 2 / (γ₀ - SR.orderEmbOfFin rfl j) ^ 2) ≤
          Real.log (1 + d ^ 2 / (((j : ℕ) : ℝ) + 1) ^ 2) := by
      intro j
      let j0 : Fin SR.card := ⟨0, Nat.zero_lt_of_lt j.2⟩
      have hsepR : ∀ x ∈ SR, ∀ y ∈ SR, x < y → h ≤ y - x := fun x hx y hy hxy =>
        hsep x (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
          y (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2 hxy
      have hdiff := orderEmb_sub_ge_mul hh.le hsepR j0 j (Nat.zero_le (j : ℕ))
      have hj0_mem := Finset.mem_filter.mp (SR.orderEmbOfFin_mem rfl j0)
      have hgap0 := hsep γ₀ hγ₀ _ (Finset.mem_erase.mp hj0_mem.1).2 hj0_mem.2
      have hj0_val : ((j0 : ℕ) : ℝ) = 0 := rfl
      rw [hj0_val, sub_zero] at hdiff
      have hsq : ((((j : ℕ) : ℝ) + 1) * h) ^ 2 ≤ (γ₀ - SR.orderEmbOfFin rfl j) ^ 2 := by
        rw [show (γ₀ - SR.orderEmbOfFin rfl j) ^ 2 = (SR.orderEmbOfFin rfl j - γ₀) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      apply Real.log_le_log (by positivity)
      have hdiv : δ ^ 2 / (γ₀ - SR.orderEmbOfFin rfl j) ^ 2 ≤ d ^ 2 / (((j : ℕ) : ℝ) + 1) ^ 2 := by
        simp only [d]; rw [div_pow, div_div, mul_comm (h ^ 2), ← mul_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hsq
      linarith
    calc ∑ j : Fin SR.card, Real.log (1 + δ ^ 2 / (γ₀ - SR.orderEmbOfFin rfl j) ^ 2)
        ≤ ∑ j : Fin SR.card, Real.log (1 + d ^ 2 / (((j : ℕ) : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ k ∈ Finset.range SR.card, Real.log (1 + d ^ 2 / (((k : ℝ) + 1) ^ 2)) :=
          Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.log (1 + d ^ 2 / (((k : ℝ) + 1) ^ 2))) SR.card
      _ = Real.log (∏ k ∈ Finset.range SR.card, (1 + d ^ 2 / (((k : ℝ) + 1) ^ 2))) :=
          (Real.log_prod fun k _ => by positivity).symm
      _ ≤ Real.log (Real.sinh (Real.pi * d) / (Real.pi * d)) :=
          Real.log_le_log (Finset.prod_pos fun _ _ => by positivity) (prod_one_add_sq_div_le_sinh hd_pos SR.card)
  have hSL_le : (∑ γ ∈ SL, Real.log (1 + δ ^ 2 / (γ₀ - γ) ^ 2)) ≤
      Real.log (Real.sinh (Real.pi * d) / (Real.pi * d)) := by
    rw [sum_orderEmb_rev_eq]
    have hterm : ∀ j : Fin SL.card,
        Real.log (1 + δ ^ 2 / (γ₀ - SL.orderEmbOfFin rfl j.rev) ^ 2) ≤
          Real.log (1 + d ^ 2 / (((j : ℕ) : ℝ) + 1) ^ 2) := by
      intro j
      let topIdx : Fin SL.card := (⟨0, Nat.zero_lt_of_lt j.2⟩ : Fin SL.card).rev
      have hsepL : ∀ x ∈ SL, ∀ y ∈ SL, x < y → h ≤ y - x := fun x hx y hy hxy =>
        hsep x (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
          y (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2 hxy
      have hj_le_top : j.rev ≤ topIdx := by
        show (j.rev : ℕ) ≤ (topIdx : ℕ); simp [topIdx, Fin.val_rev]; omega
      have hdiff := orderEmb_sub_ge_mul hh.le hsepL j.rev topIdx hj_le_top
      have htop_mem := Finset.mem_filter.mp (SL.orderEmbOfFin_mem rfl topIdx)
      have hgap0 := hsep _ (Finset.mem_erase.mp htop_mem.1).2 γ₀ hγ₀ htop_mem.2
      have hsub_eq : ((topIdx : ℕ) : ℝ) - ((j.rev : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
        have h1 : (j.rev : ℕ) + (j : ℕ) = (topIdx : ℕ) := by simp [topIdx, Fin.val_rev]; omega
        have h2 : ((j.rev : ℕ) : ℝ) + ((j : ℕ) : ℝ) = ((topIdx : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      rw [hsub_eq] at hdiff
      have hsq : ((((j : ℕ) : ℝ) + 1) * h) ^ 2 ≤ (γ₀ - SL.orderEmbOfFin rfl j.rev) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      apply Real.log_le_log (by positivity)
      have hdiv : δ ^ 2 / (γ₀ - SL.orderEmbOfFin rfl j.rev) ^ 2 ≤ d ^ 2 / (((j : ℕ) : ℝ) + 1) ^ 2 := by
        simp only [d]; rw [div_pow, div_div, mul_comm (h ^ 2), ← mul_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hsq
      linarith
    calc ∑ j : Fin SL.card, Real.log (1 + δ ^ 2 / (γ₀ - SL.orderEmbOfFin rfl j.rev) ^ 2)
        ≤ ∑ j : Fin SL.card, Real.log (1 + d ^ 2 / (((j : ℕ) : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ k ∈ Finset.range SL.card, Real.log (1 + d ^ 2 / (((k : ℝ) + 1) ^ 2)) :=
          Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.log (1 + d ^ 2 / (((k : ℝ) + 1) ^ 2))) SL.card
      _ = Real.log (∏ k ∈ Finset.range SL.card, (1 + d ^ 2 / (((k : ℝ) + 1) ^ 2))) :=
          (Real.log_prod fun k _ => by positivity).symm
      _ ≤ Real.log (Real.sinh (Real.pi * d) / (Real.pi * d)) :=
          Real.log_le_log (Finset.prod_pos fun _ _ => by positivity) (prod_one_add_sq_div_le_sinh hd_pos SL.card)
  rw [← Finset.mul_sum, hSR_SL]; linarith

/-! ## 2. Hard-Gap Near-Zero Extraction & Splitting -/

/-- Extract the finite set of critical-line zero ordinates in `[T₀ / 2, 3 * T₀]` under RH + HardGap,
together with uniform minimum spacing `2π δ_gap / log(3 T₀ / (2π))` and multiplicity `1`. -/
theorem hardgap_near_zeros_finset (hRH : RiemannHypothesis) {δ_gap T₀ : ℝ} (hHG : HardGap δ_gap T₀) :
    ∃ (S : Finset ℝ),
      (∀ γ ∈ S, T₀ / 2 ≤ γ ∧ γ ≤ 3 * T₀ ∧
        riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0) ∧
      (∀ ρ : Zeta23.zetaZeroConfig.carrier,
        (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) → (ρ : ℂ).im ∈ S) ∧
      (∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ < γ₂ →
        2 * Real.pi * δ_gap / Real.log (3 * T₀ / (2 * Real.pi)) ≤ γ₂ - γ₁) ∧
      (∀ ρ : Zeta23.zetaZeroConfig.carrier,
        (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) → Zeta23.zeroMult (ρ : ℂ) = 1) := by
  classical
  have ⟨hδ0, _, hT₀, hsimp, hsep⟩ := hHG
  have hfin := Zeta23.zetaZeroConfig.window_finite (T₀ / 2 - 1) (3 * T₀)
  let Z : Finset ℂ := hfin.toFinset.filter (fun ρ => T₀ / 2 ≤ ρ.im)
  let S : Finset ℝ := Z.image Complex.im
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨ρ, hρZ, rfl⟩ := Finset.mem_image.mp hγ
    have hmem := Finset.mem_filter.mp hρZ
    have hwin := hfin.mem_toFinset.mp hmem.1
    have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hwin.1
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
    exact ⟨hmem.2, hwin.2.2, by rw [← hρ_eq]; exact hwin.1.1⟩
  · intro ρ hρ
    refine Finset.mem_image.mpr ⟨(ρ : ℂ), ?_, rfl⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨ρ.2, by linarith [hρ.1], hρ.2⟩, hρ.1⟩
  · intro γ₁ hγ₁ γ₂ hγ₂ hlt
    obtain ⟨ρ₁, hρ₁, rfl⟩ := Finset.mem_image.mp hγ₁
    obtain ⟨ρ₂, hρ₂, rfl⟩ := Finset.mem_image.mp hγ₂
    have hm1 := Finset.mem_filter.mp hρ₁; have hw1 := hfin.mem_toFinset.mp hm1.1
    have hm2 := Finset.mem_filter.mp hρ₂; have hw2 := hfin.mem_toFinset.mp hm2.1
    have hz1 : riemannZeta ((1 / 2 : ℂ) + (ρ₁.im : ℂ) * Complex.I) = 0 := by
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ₁ hw1.1
      have hρ_eq : ρ₁ = (1 / 2 : ℂ) + (ρ₁.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
      rw [← hρ_eq]; exact hw1.1.1
    have hz2 : riemannZeta ((1 / 2 : ℂ) + (ρ₂.im : ℂ) * Complex.I) = 0 := by
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ₂ hw2.1
      have hρ_eq : ρ₂ = (1 / 2 : ℂ) + (ρ₂.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
      rw [← hρ_eq]; exact hw2.1.1
    have h1 := hsep ρ₁.im ρ₂.im hm1.2 hlt hw2.2.2 hz1 hz2
    have hρ₂_pos : 0 < ρ₂.im := by linarith [hm1.2, hlt, hT₀, Real.pi_pos]
    have hlog_pos : 0 < Real.log (ρ₂.im / (2 * Real.pi)) := by
      apply Real.log_pos; rw [one_lt_div (by positivity)]; linarith [hm1.2, hlt]
    have hlog_le : Real.log (ρ₂.im / (2 * Real.pi)) ≤ Real.log (3 * T₀ / (2 * Real.pi)) :=
      Real.log_le_log (div_pos hρ₂_pos (by positivity))
        (div_le_div_of_nonneg_right hw2.2.2 (by positivity))
    exact le_trans (div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le) h1
  · intro ρ hρ
    have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH (ρ : ℂ) ρ.2
    have hρ_eq : (ρ : ℂ) = (1 / 2 : ℂ) + ((ρ : ℂ).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [hρ_eq]
    exact (hsimp (ρ : ℂ).im hρ.1 hρ.2 (by rw [← hρ_eq]; exact ρ.2.1)).1

/-- Split a summable nonnegative zero sum into the finite near sum on `S` (where `zeroMult = 1`)
plus the far-zero `tsum`. -/
theorem tsum_split_near_far (hRH : RiemannHypothesis) {T₀ : ℝ} {S : Finset ℝ}
    {g : ℝ → ℝ} (hg_nn : ∀ y, 0 ≤ g y)
    (hS_cov : ∀ ρ : Zeta23.zetaZeroConfig.carrier, (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) → (ρ : ℂ).im ∈ S)
    (hS_mult : ∀ ρ : Zeta23.zetaZeroConfig.carrier, (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) → Zeta23.zeroMult (ρ : ℂ) = 1)
    (hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im))
    (hsumm_far : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then (0 : ℝ) else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im)) :
    (∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im) ≤
      (∑ γ ∈ S, g γ) +
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then (0 : ℝ) else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im) := by
  classical
  let nearF : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im else 0
  let farF : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then 0 else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im
  have hnear_summ : Summable nearF :=
    Summable.of_nonneg_of_le
      (fun ρ => by dsimp only [nearF]; split_ifs; exact mul_nonneg (Nat.cast_nonneg _) (hg_nn _); exact le_rfl)
      (fun ρ => by dsimp only [nearF]; split_ifs; exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) (hg_nn _))
      hsumm
  have hsplit : (∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im) =
      (∑' ρ, nearF ρ) + (∑' ρ, farF ρ) := by
    rw [← hnear_summ.tsum_add hsumm_far]
    exact tsum_congr fun ρ => by dsimp only [nearF, farF]; split_ifs <;> ring
  rw [hsplit]
  have hnear_le : ∑' ρ, nearF ρ ≤ ∑ γ ∈ S, g γ := by
    refine hnear_summ.tsum_le_of_sum_le fun F => ?_
    let F1 := F.filter (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀))
    have hF_eq : ∑ ρ ∈ F, nearF ρ = ∑ ρ ∈ F1, g (ρ : ℂ).im := by
      dsimp only [F1]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      dsimp only [nearF]
      split_ifs with hmem
      · rw [hS_mult ρ hmem]; simp
      · rfl
    rw [hF_eq]
    have hinj : Set.InjOn (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im) F1 := by
      intro a _ b _ hab
      apply Subtype.ext; apply Complex.ext
      · rw [riemannHypothesis_imp_nontrivialZero_re_half hRH a a.2,
            riemannHypothesis_imp_nontrivialZero_re_half hRH b b.2]
      · exact hab
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun γ hγ => by
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hγ
        exact hS_cov ρ (Finset.mem_filter.mp hρ).2)
      (fun γ _ _ => hg_nn γ)
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `prod_one_add_sq_div_le_sinh` at `d = 1, N = 2`. -/
example :
    ∏ j ∈ Finset.range 2, (1 + (1 : ℝ) ^ 2 / (((j : ℝ) + 1) ^ 2)) ≤
      Real.sinh Real.pi / Real.pi := by
  simpa using prod_one_add_sq_div_le_sinh (d := 1) one_pos 2

end HardGapBarrier1.HadamardBFH
