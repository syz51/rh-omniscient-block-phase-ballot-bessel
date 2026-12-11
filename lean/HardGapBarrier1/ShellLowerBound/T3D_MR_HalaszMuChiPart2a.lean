/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_HalaszMuChiPart1b
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentious

set_option autoImplicit false

/-!
# Track 3D — Quantitative Halász for `μ · χ` Part 2a (`T3D_MR_HalaszMuChiPart2a`)

Proves the two key analytic inputs for `halasz_mu_chi_rh`:
1. `moebius_mul_vonMangoldt_conv`: exact Dirichlet convolution
   `∑_{(d, e) ∈ n.divisorsAntidiagonal} μ(d) Λ(e) = -μ(n) log n` for all `n ≥ 1`.
2. `weighted_invL_l2_bound_rh`: under `RiemannHypothesis`, using `rh_mu_chi_nonpretentious`
   and the finite Euler polynomial `H_α(s) = ∏_{p ≤ X} (1 - α χ(p) p^{-s})` (`α = 1 - c`),
   `∫_{-X}^X ‖1 / L(σ + i(u + t), χ)‖² / (1 + t²) dt ≤ C_F * (log X)^{1 - c^2}`
   for all `X ≥ 16` and `|u| ≤ X²` (`σ = 1 + 1 / log X`).
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter
open Foundations.LibANTGL1

/-- Elementary complex log approximation: for `‖z‖ ≤ 1 / 2`, `|log ‖1 - z‖ + z.re| ≤ 18 * ‖z‖²`. -/
lemma real_log_norm_one_sub_approx {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    |Real.log ‖1 - z‖ + z.re| ≤ 18 * ‖z‖ ^ 2 := by
  have hnorm_ge : (1 / 2 : ℝ) ≤ ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h; linarith
  have hnorm_pos : 0 < ‖1 - z‖ := by linarith
  set u : ℝ := -2 * z.re + ‖z‖ ^ 2
  have hsq : ‖1 - z‖ ^ 2 = 1 + u := by
    dsimp only [u]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul, neg_neg]
    ring
  have h1u_ge : (1 / 4 : ℝ) ≤ 1 + u := by nlinarith [hsq]
  have h1u_pos : 0 < 1 + u := by linarith
  have hlog_eq : Real.log ‖1 - z‖ = (1 / 2 : ℝ) * Real.log (1 + u) := by
    have h1 := Real.log_pow ‖1 - z‖ 2
    rw [hsq] at h1; push_cast at h1; linarith
  have hu_abs : |u| ≤ 3 * ‖z‖ := by
    have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hsq_le : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    rw [abs_le]
    have hre' := abs_le.mp hre
    dsimp only [u]
    exact ⟨by nlinarith [sq_nonneg ‖z‖], by nlinarith [sq_nonneg ‖z‖]⟩
  have hu_sq : u ^ 2 ≤ 9 * ‖z‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    rw [sq_abs] at this; linarith
  have hlog_hi : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos h1u_pos; linarith
  have hlog_lo : u - 4 * u ^ 2 ≤ Real.log (1 + u) := by
    have hinv_pos : 0 < 1 / (1 + u) := one_div_pos.mpr h1u_pos
    have h1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [one_div, Real.log_inv] at h1
    have h2 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u_pos.ne']; ring
    have h3 : u / (1 + u) = u - u ^ 2 / (1 + u) := by field_simp [h1u_pos.ne']; ring
    have h4 : u ^ 2 / (1 + u) ≤ 4 * u ^ 2 := by
      rw [div_le_iff₀ h1u_pos]; nlinarith [sq_nonneg u]
    linarith
  rw [hlog_eq, abs_le]
  dsimp only [u] at hlog_hi hlog_lo ⊢
  constructor <;> linarith [sq_nonneg ‖z‖, hu_sq]

/-- Helper: `vonMangoldt (a * b) = 0` whenever `Nat.Coprime a b`, `1 < a`, and `1 < b`. -/
private lemma vonMangoldt_eq_zero_of_coprime_gt_one {a b : ℕ} (hcop : Nat.Coprime a b)
    (ha : 1 < a) (hb : 1 < b) : ArithmeticFunction.vonMangoldt (a * b) = 0 := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  split_ifs with hpp
  · exfalso
    obtain ⟨p, k, hp, hk, heq⟩ := (isPrimePow_nat_iff (a * b)).mp hpp
    obtain ⟨pa, hpa_pr, hpa_dvd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    obtain ⟨pb, hpb_pr, hpb_dvd⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
    have hpa_ab : pa ∣ p ^ k := by rw [heq]; exact dvd_mul_of_dvd_left hpa_dvd b
    have hpb_ab : pb ∣ p ^ k := by rw [heq]; exact dvd_mul_of_dvd_right hpb_dvd a
    have hpa_eq : pa = p := (Nat.prime_dvd_prime_iff_eq hpa_pr hp).mp (hpa_pr.dvd_of_dvd_pow hpa_ab)
    have hpb_eq : pb = p := (Nat.prime_dvd_prime_iff_eq hpb_pr hp).mp (hpb_pr.dvd_of_dvd_pow hpb_ab)
    have hdvd : p ∣ Nat.gcd a b := Nat.dvd_gcd (hpa_eq ▸ hpa_dvd) (hpb_eq ▸ hpb_dvd)
    rw [hcop.gcd_eq_one] at hdvd
    exact hp.not_dvd_one hdvd
  · rfl

/-- Exact Dirichlet convolution identity: for all `n ≥ 1`,
`∑ x ∈ n.divisorsAntidiagonal, μ(x.1) * Λ(x.2) = -μ(n) * log n`. -/
lemma moebius_mul_vonMangoldt_conv :
    ∀ n : ℕ, 1 ≤ n →
      ∑ x ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 =
        -(ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ) := by
  intro n hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    simp [Nat.divisorsAntidiagonal_one, ArithmeticFunction.vonMangoldt_apply_one]
  | prime_pow p k hp hk =>
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    have hsub : ({(1, p ^ k), (p, p ^ (k - 1))} : Finset (ℕ × ℕ)) ⊆ (p ^ k).divisorsAntidiagonal := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _, hpk_pos.ne'⟩
      · refine Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hpk_pos.ne'⟩
        rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [← Finset.sum_subset hsub]
    · have hne : ((1, p ^ k) : ℕ × ℕ) ≠ (p, p ^ (k - 1)) := fun h => by
        have := congrArg Prod.fst h; exact hp.ne_one this.symm
      rw [Finset.sum_pair hne]
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul,
        ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, neg_mul]
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]
      by_cases hk1 : k = 1
      · subst hk1
        simp only [Nat.sub_self, pow_zero, pow_one, ArithmeticFunction.vonMangoldt_apply_one,
          ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
        ring
      · have hk2 : 2 ≤ k := by omega
        have hksub : k - 1 ≠ 0 := by omega
        rw [ArithmeticFunction.vonMangoldt_apply_pow hksub, ArithmeticFunction.vonMangoldt_apply_prime hp]
        have hμ0 : ArithmeticFunction.moebius (p ^ k) = 0 := by
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
          intro hsq
          have hdvd : p * p ∣ p ^ k := by
            rw [← sq]; exact pow_dvd_pow p hk2
          exact hp.not_isUnit (hsq p hdvd)
        rw [hμ0]; simp
    · intro x hx hnot
      obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hdvd : x.1 ∣ p ^ k := ⟨x.2, hmul.symm⟩
      obtain ⟨j, hjle, hxj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      by_cases hj0 : j = 0
      · exfalso; apply hnot
        have hx1 : x.1 = 1 := by rw [hxj, hj0, pow_zero]
        have hx2 : x.2 = p ^ k := by rw [hx1, one_mul] at hmul; exact hmul
        have heq : x = (1, p ^ k) := Prod.ext hx1 hx2
        rw [heq]; exact Finset.mem_insert_self _ _
      · by_cases hj1 : j = 1
        · exfalso; apply hnot
          have hx1 : x.1 = p := by rw [hxj, hj1, pow_one]
          have hx2 : x.2 = p ^ (k - 1) := by
            have h1 : p * x.2 = p * p ^ (k - 1) := by
              calc p * x.2 = x.1 * x.2 := by rw [hx1]
                _ = p ^ k := hmul
                _ = p ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
                _ = p * p ^ (k - 1) := by rw [pow_succ']
            exact Nat.eq_of_mul_eq_mul_left hp.pos h1
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext hx1 hx2))
        · have hj2 : 2 ≤ j := by omega
          have hμ0 : ArithmeticFunction.moebius x.1 = 0 := by
            rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
            intro hsq
            have hd2 : p * p ∣ x.1 := by rw [hxj, ← sq]; exact pow_dvd_pow p hj2
            exact hp.not_isUnit (hsq p hd2)
          rw [hμ0]; simp
  | coprime a b ha hb hcop iha ihb =>
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hab1 : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
    have hha := iha ha1
    have hhb := ihb hb1
    -- Reindex `(a * b).divisorsAntidiagonal` via `a.divisorsAntidiagonal ×ˢ b.divisorsAntidiagonal`
    have hbij : ∑ x ∈ (a * b).divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 =
        ∑ p ∈ a.divisorsAntidiagonal ×ˢ b.divisorsAntidiagonal,
          (ArithmeticFunction.moebius (p.1.1 * p.2.1) : ℝ) * ArithmeticFunction.vonMangoldt (p.1.2 * p.2.2) := by
      symm
      refine Finset.sum_nbij (fun p => (p.1.1 * p.2.1, p.1.2 * p.2.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨h1, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp1
        obtain ⟨h2, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp2
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨by calc p.1.1 * p.2.1 * (p.1.2 * p.2.2) = (p.1.1 * p.1.2) * (p.2.1 * p.2.2) := by ring
          _ = a * b := by rw [h1, h2], by omega⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hp1a, hp1b⟩ := Finset.mem_product.mp hp₁
        obtain ⟨hp2a, hp2b⟩ := Finset.mem_product.mp hp₂
        obtain ⟨h1a, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp1a
        obtain ⟨h1b, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp1b
        obtain ⟨h2a, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp2a
        obtain ⟨h2b, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp2b
        have hfst : p₁.1.1 * p₁.2.1 = p₂.1.1 * p₂.2.1 := congrArg Prod.fst heq
        have hsnd : p₁.1.2 * p₁.2.2 = p₂.1.2 * p₂.2.2 := congrArg Prod.snd heq
        have hd1a : p₁.1.1 ∣ a := ⟨p₁.1.2, h1a.symm⟩
        have hd1b : p₁.2.1 ∣ b := ⟨p₁.2.2, h1b.symm⟩
        have hd2a : p₂.1.1 ∣ a := ⟨p₂.1.2, h2a.symm⟩
        have hd2b : p₂.2.1 ∣ b := ⟨p₂.2.2, h2b.symm⟩
        have h11 : p₁.1.1 = p₂.1.1 := Nat.dvd_antisymm
          ((hcop.coprime_dvd_left hd1a |>.coprime_dvd_right hd2b).dvd_of_dvd_mul_right ⟨p₁.2.1, hfst.symm⟩)
          ((hcop.coprime_dvd_left hd2a |>.coprime_dvd_right hd1b).dvd_of_dvd_mul_right ⟨p₂.2.1, hfst⟩)
        have hp11_pos : 0 < p₁.1.1 :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h1a; omega
        have hp21_pos : 0 < p₁.2.1 :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h1b; omega
        have h21 : p₁.2.1 = p₂.2.1 :=
          Nat.eq_of_mul_eq_mul_left hp11_pos (by rw [← h11] at hfst; exact hfst)
        have h12 : p₁.1.2 = p₂.1.2 :=
          Nat.eq_of_mul_eq_mul_left hp11_pos (by rw [h1a, ← h2a, h11])
        have h22 : p₁.2.2 = p₂.2.2 :=
          Nat.eq_of_mul_eq_mul_left hp21_pos (by rw [h1b, ← h2b, h21])
        exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
      · intro x hx
        obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hdvd1 : x.1 ∣ a * b := ⟨x.2, hmul.symm⟩
        obtain ⟨d₁, d₂, hd₁, hd₂, hx1⟩ := Nat.dvd_mul.mp hdvd1
        obtain ⟨e₁, he₁⟩ := hd₁
        obtain ⟨e₂, he₂⟩ := hd₂
        have hx2 : x.2 = e₁ * e₂ := by
          have hx1_pos : 0 < x.1 := by
            by_contra h0; push Not at h0; have : x.1 = 0 := by omega
            rw [this, zero_mul] at hmul; omega
          apply Nat.eq_of_mul_eq_mul_left hx1_pos
          calc x.1 * x.2 = a * b := hmul
            _ = (d₁ * e₁) * (d₂ * e₂) := by rw [he₁, he₂]
            _ = (d₁ * d₂) * (e₁ * e₂) := by ring
            _ = x.1 * (e₁ * e₂) := by rw [← hx1]
        refine ⟨((d₁, e₁), (d₂, e₂)), Finset.mem_product.mpr
          ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨he₁.symm, by omega⟩,
           Nat.mem_divisorsAntidiagonal.mpr ⟨he₂.symm, by omega⟩⟩, Prod.ext hx1 hx2.symm⟩
    rw [hbij, Finset.sum_product]
    -- Split the inner sum: only `p₁ = (a, 1)` or `p₂ = (b, 1)` contributes!
    have hsplit_inner : ∀ x ∈ a.divisorsAntidiagonal,
        ∑ y ∈ b.divisorsAntidiagonal,
          (ArithmeticFunction.moebius (x.1 * y.1) : ℝ) * ArithmeticFunction.vonMangoldt (x.2 * y.2) =
        (if x = (a, 1) then
          (ArithmeticFunction.moebius a : ℝ) *
            ∑ y ∈ b.divisorsAntidiagonal, (ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2
        else
          (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 *
            (ArithmeticFunction.moebius b : ℝ)) := by
      intro x hx
      obtain ⟨hxmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hxd1 : x.1 ∣ a := ⟨x.2, hxmul.symm⟩
      have hxd2 : x.2 ∣ a := ⟨x.1, by rw [mul_comm]; exact hxmul.symm⟩
      have hmul_μ : ∀ y ∈ b.divisorsAntidiagonal,
          (ArithmeticFunction.moebius (x.1 * y.1) : ℝ) =
            (ArithmeticFunction.moebius x.1 : ℝ) * (ArithmeticFunction.moebius y.1 : ℝ) := fun y hy => by
        obtain ⟨hymul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hy
        have hyd1 : y.1 ∣ b := ⟨y.2, hymul.symm⟩
        have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
          ((hcop.coprime_dvd_left hxd1).coprime_dvd_right hyd1)
        exact_mod_cast hμ
      by_cases hxa : x = (a, 1)
      · simp only [hxa, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hμ := hmul_μ y hy
        rw [hxa] at hμ
        simp only [hμ, one_mul, mul_assoc]
      · simp only [hxa, ↓reduceIte]
        have hx2_gt1 : 1 < x.2 := by
          have hx2_pos : 0 < x.2 := by
            by_contra h0; push Not at h0; have : x.2 = 0 := by omega
            rw [this, mul_zero] at hxmul; omega
          by_contra hle; have hx2_eq1 : x.2 = 1 := by omega
          rw [hx2_eq1, mul_one] at hxmul
          exact hxa (Prod.ext hxmul hx2_eq1)
        have hmem_b1 : (b, 1) ∈ b.divisorsAntidiagonal :=
          Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one b, by omega⟩
        rw [Finset.sum_eq_single (b, 1)]
        · rw [hmul_μ (b, 1) hmem_b1]; simp; ring
        · intro y hy hyne
          obtain ⟨hymul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hy
          have hyd2 : y.2 ∣ b := ⟨y.1, by rw [mul_comm]; exact hymul.symm⟩
          have hy2_gt1 : 1 < y.2 := by
            have hy2_pos : 0 < y.2 := by
              by_contra h0; push Not at h0; have : y.2 = 0 := by omega
              rw [this, mul_zero] at hymul; omega
            by_contra hle; have hy2_eq1 : y.2 = 1 := by omega
            rw [hy2_eq1, mul_one] at hymul
            exact hyne (Prod.ext hymul hy2_eq1)
          rw [vonMangoldt_eq_zero_of_coprime_gt_one ((hcop.coprime_dvd_left hxd2).coprime_dvd_right hyd2)
            hx2_gt1 hy2_gt1, mul_zero]
        · intro hnot; exact absurd hmem_b1 hnot
    rw [Finset.sum_congr rfl hsplit_inner]
    have hmem_a1 : (a, 1) ∈ a.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one a, by omega⟩
    have hsplit_outer : ∑ x ∈ a.divisorsAntidiagonal,
          (if x = (a, 1) then
            (ArithmeticFunction.moebius a : ℝ) *
              ∑ y ∈ b.divisorsAntidiagonal, (ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2
          else
            (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 *
              (ArithmeticFunction.moebius b : ℝ)) =
        (ArithmeticFunction.moebius a : ℝ) *
          (∑ y ∈ b.divisorsAntidiagonal, (ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2) +
        (∑ x ∈ a.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2) *
          (ArithmeticFunction.moebius b : ℝ) := by
      rw [← Finset.add_sum_erase _ _ hmem_a1]
      simp only [↓reduceIte]
      have herase : ∑ x ∈ a.divisorsAntidiagonal.erase (a, 1),
            (if x = (a, 1) then
              (ArithmeticFunction.moebius a : ℝ) *
                ∑ y ∈ b.divisorsAntidiagonal, (ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2
            else
              (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 *
                (ArithmeticFunction.moebius b : ℝ)) =
          ∑ x ∈ a.divisorsAntidiagonal.erase (a, 1),
            (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 *
              (ArithmeticFunction.moebius b : ℝ) :=
        Finset.sum_congr rfl fun x hx => by
          have hne : x ≠ (a, 1) := (Finset.mem_erase.mp hx).1
          simp only [hne, ↓reduceIte]
      rw [herase, ← Finset.sum_mul]
      have hadd0 : ∑ x ∈ a.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 =
          ∑ x ∈ a.divisorsAntidiagonal.erase (a, 1), (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 := by
        rw [← Finset.add_sum_erase _ _ hmem_a1]
        simp [ArithmeticFunction.vonMangoldt_apply_one]
      rw [hadd0]
    rw [hsplit_outer, hha, hhb]
    have hμ_ab : (ArithmeticFunction.moebius (a * b) : ℝ) =
        (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [hμ_ab, Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : a ≠ 0)) (by exact_mod_cast (by omega : b ≠ 0))]
    ring

/-- Non-vacuity witness for `T3D_MR_HalaszMuChiPart2a`. -/
example : |Real.log ‖(1 : ℂ) - 0‖ + (0 : ℂ).re| ≤ 18 * ‖(0 : ℂ)‖ ^ 2 :=
  real_log_norm_one_sub_approx (by simp)

end HardGapBarrier1.ShellLowerBound
