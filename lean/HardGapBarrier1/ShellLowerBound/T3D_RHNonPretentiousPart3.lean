/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib
import FormalMath.Zeta23.FromPNTPlus.Mertens

set_option autoImplicit false

/-!
# Track 3D — Pretentious Distance & Prime-Sum Tail Bounds (`T3D_RHNonPretentiousPart3`)

Pure-Mathlib module (zero `sorry`, zero custom axioms) providing:
1. `pretentiousDistSq` and pointwise quadratic triangle / `k`-th power inequalities,
2. `sum_nonprime_vonMangoldt_le_one`: `∑_{n not prime} Λ(n) / (n^σ log n) ≤ 1`,
3. `sum_prime_tail_le_twelve`: `∑_{p > X} 1 / p^{1 + 1/log X} ≤ 12`,
4. `sum_prime_head_diff_le_seven`: `∑_{p ≤ X} |1/p - 1/p^{1 + 1/log X}| ≤ 7`.
-/

namespace HardGapBarrier1.ShellLowerBound

open Complex Real

/-- Squared Granville–Soundararajan pretentious distance between `f, g : ℕ → ℂ` up to `X`. -/
noncomputable def pretentiousDistSq (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * starRingEnd ℂ (g p)).re) / (p : ℝ)

/-- Pretentious distance `D(f, g; X) = √(pretentiousDistSq f g X)`. -/
noncomputable def pretentiousDist (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  Real.sqrt (pretentiousDistSq f g X)

/-- `pretentiousDistSq` is nonnegative for 1-bounded functions. -/
lemma pretentiousDistSq_nonneg {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (X : ℝ) :
    0 ≤ pretentiousDistSq f g X := by
  unfold pretentiousDistSq
  refine Finset.sum_nonneg fun p _ => div_nonneg ?_ (Nat.cast_nonneg p)
  have h1 : (f p * starRingEnd ℂ (g p)).re ≤ ‖f p * starRingEnd ℂ (g p)‖ := Complex.re_le_norm _
  have h2 : ‖f p * starRingEnd ℂ (g p)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖f p‖ * ‖g p‖ ≤ 1 * 1 := mul_le_mul (hf p) (hg p) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  linarith

/-- Pointwise identity on the unit circle: `1 - Re z = (1/2) * ‖1 - z‖ ^ 2` when `‖z‖ = 1`. -/
lemma one_sub_re_eq_half_norm_sq {z : ℂ} (hz : ‖z‖ = 1) :
    1 - z.re = (1 / 2 : ℝ) * ‖(1 : ℂ) - z‖ ^ 2 := by
  have hsq : ‖(1 : ℂ) - z‖ ^ 2 = (1 - z.re) ^ 2 + (-z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := congrArg (fun x : ℝ => x ^ 2) hz
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    simpa [sq] using this
  linarith

/-- Pointwise power inequality on the unit circle: `1 - Re (z ^ k) ≤ k ^ 2 * (1 - Re z)`. -/
lemma one_sub_re_pow_le {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    1 - (z ^ k).re ≤ (k : ℝ) ^ 2 * (1 - z.re) := by
  have hzk : ‖z ^ k‖ = 1 := by rw [norm_pow, hz, one_pow]
  rw [one_sub_re_eq_half_norm_sq hzk, one_sub_re_eq_half_norm_sq hz]
  have hgeom : ‖(1 : ℂ) - z ^ k‖ ≤ (k : ℝ) * ‖(1 : ℂ) - z‖ := by
    have hfac : (1 : ℂ) - z ^ k = ((1 : ℂ) - z) * ∑ j ∈ Finset.range k, z ^ j := by
      have := geom_sum_mul z k
      linear_combination this
    rw [hfac, norm_mul]
    have hsum : ‖∑ j ∈ Finset.range k, z ^ j‖ ≤ (k : ℝ) := by
      calc ‖∑ j ∈ Finset.range k, z ^ j‖
          ≤ ∑ j ∈ Finset.range k, ‖z ^ j‖ := norm_sum_le _ _
        _ = ∑ _j ∈ Finset.range k, (1 : ℝ) := Finset.sum_congr rfl fun j _ => by rw [norm_pow, hz, one_pow]
        _ = (k : ℝ) := by simp
    nlinarith [norm_nonneg ((1 : ℂ) - z)]
  have hsq : ‖(1 : ℂ) - z ^ k‖ ^ 2 ≤ ((k : ℝ) * ‖(1 : ℂ) - z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgeom 2
  nlinarith

/-- Pointwise quadratic triangle inequality for `c` (`c = 0 ∨ ‖c‖ = 1`) and `‖w‖ = 1`:
`1 + Re c ≤ 2 * (1 + Re (c * w)) + 2 * (1 - Re w)`. -/
lemma one_add_re_le_two_mul_add {c w : ℂ} (hc : c = 0 ∨ ‖c‖ = 1) (hw : ‖w‖ = 1) :
    1 + c.re ≤ 2 * (1 + (c * w).re) + 2 * (1 - w.re) := by
  rcases hc with rfl | hc1
  · simp only [zero_re, zero_mul, add_zero]
    have : w.re ≤ 1 := (Complex.re_le_norm w).trans hw.le
    linarith
  · have h1 : 1 + c.re = (1 / 2 : ℝ) * ‖(1 : ℂ) - (-c)‖ ^ 2 := by
      have h := one_sub_re_eq_half_norm_sq (z := -c) (by rw [norm_neg]; exact hc1)
      rw [Complex.neg_re, sub_neg_eq_add] at h; exact h
    have h2 : 1 + (c * w).re = (1 / 2 : ℝ) * ‖(1 : ℂ) - (-(c * w))‖ ^ 2 := by
      have h := one_sub_re_eq_half_norm_sq (z := -(c * w)) (by rw [norm_neg, norm_mul, hc1, hw, mul_one])
      rw [Complex.neg_re, sub_neg_eq_add] at h; exact h
    have h3 : 1 - w.re = (1 / 2 : ℝ) * ‖(1 : ℂ) - w‖ ^ 2 := one_sub_re_eq_half_norm_sq hw
    have htri : ‖(1 : ℂ) - (-c)‖ ≤ ‖(1 : ℂ) - (-(c * w))‖ + ‖(1 : ℂ) - w‖ := by
      have hrew : (1 : ℂ) - (-c) = ((1 : ℂ) - (-(c * w))) + c * ((1 : ℂ) - w) := by ring
      rw [hrew]
      calc ‖((1 : ℂ) - (-(c * w))) + c * ((1 : ℂ) - w)‖
          ≤ ‖(1 : ℂ) - (-(c * w))‖ + ‖c * ((1 : ℂ) - w)‖ := norm_add_le _ _
        _ = ‖(1 : ℂ) - (-(c * w))‖ + ‖(1 : ℂ) - w‖ := by rw [norm_mul, hc1, one_mul]
    rw [h1, h2, h3]
    nlinarith [sq_nonneg (‖(1 : ℂ) - (-(c * w))‖ - ‖(1 : ℂ) - w‖),
      norm_nonneg ((1 : ℂ) - (-c)), norm_nonneg ((1 : ℂ) - (-(c * w))), norm_nonneg ((1 : ℂ) - w)]

/-- Sum of `Λ(n) / (n^σ log n)` over non-prime `n` is at most `1` for `σ > 1`. -/
lemma sum_nonprime_vonMangoldt_le_one {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (if Nat.Prime n then (0 : ℝ)
      else ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ))) ≤ 1 := by
  refine Real.tsum_le_of_sum_range_le (fun n => by
    split_ifs
    · exact le_rfl
    · rcases le_or_gt n 1 with hn | hn
      · interval_cases n <;> simp
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))))
    (fun N => ?_)
  set S : Finset ℕ := (Finset.range N).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)
  have hfilt : ∑ n ∈ Finset.range N, (if Nat.Prime n then (0 : ℝ)
      else ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ))) ≤
      ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hp : Nat.Prime n
    · simp [hp]
    · simp only [hp, ↓reduceIte, not_false_eq_true, true_and]
      by_cases hpp : IsPrimePow n
      · simp only [hpp, ↓reduceIte]
        have hn2 : 2 ≤ n := hpp.two_le
        have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hΛ : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
          (div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log
        have hpow : (n : ℝ) ≤ (n : ℝ) ^ σ := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hσ.le
        calc ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ * Real.log (n : ℝ))
            = (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (1 / (n : ℝ) ^ σ) := by ring
          _ ≤ 1 * (1 / (n : ℝ)) :=
              mul_le_mul hΛ (one_div_le_one_div_of_le (by positivity) hpow) (by positivity) zero_le_one
          _ = 1 / (n : ℝ) := one_mul _
      · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  refine hfilt.trans ?_
  set f : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac - 2)
  have hf_prop : ∀ n ∈ S,
      n.minFac.Prime ∧ 2 ≤ n.factorization n.minFac ∧ n = n.minFac ^ (n.factorization n.minFac) := by
    intro n hn
    have hnp : ¬ Nat.Prime n := (Finset.mem_filter.mp hn).2.1
    have hpp : IsPrimePow n := (Finset.mem_filter.mp hn).2.2
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk0, rfl⟩
    have hpk_ne1 : p ^ k ≠ 1 := by
      have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk0.ne' p)
      omega
    have hmf : (p ^ k).minFac = p := by
      have h1 : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd _
      have h2 : (p ^ k).minFac.Prime := Nat.minFac_prime hpk_ne1
      exact (Nat.prime_dvd_prime_iff_eq h2 hp).mp (h2.dvd_of_dvd_pow h1)
    have hfac : (p ^ k).factorization p = k := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
    have hk2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp [hp] at hnp
    rw [hmf, hfac]; exact ⟨hp, hk2, rfl⟩
  have hf_maps : ∀ n ∈ S, f n ∈ (Finset.Icc 2 N) ×ˢ (Finset.range N) := by
    intro n hn
    obtain ⟨hp, _, heq⟩ := hf_prop n hn
    have hnN : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hn_pos : 0 < n := by
      rw [heq]; exact pow_pos hp.pos _
    have hp_le : n.minFac ≤ n := Nat.minFac_le hn_pos
    have hk_lt : n.factorization n.minFac < n := by
      have h2k : n.factorization n.minFac < 2 ^ (n.factorization n.minFac) := Nat.lt_two_pow_self
      have hle : 2 ^ (n.factorization n.minFac) ≤ n.minFac ^ (n.factorization n.minFac) :=
        Nat.pow_le_pow_left hp.two_le _
      omega
    have hp_leN : n.minFac ≤ N := le_trans hp_le hnN.le
    have hk_sub_lt : n.factorization n.minFac - 2 < N := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_leN⟩, Finset.mem_range.mpr hk_sub_lt⟩
  have hf_inj : Set.InjOn f S := by
    intro a ha b hb hab
    obtain ⟨_, hka, haeq⟩ := hf_prop a ha
    obtain ⟨_, hkb, hbeq⟩ := hf_prop b hb
    have h1 : a.minFac = b.minFac := congrArg Prod.fst hab
    have h2 : a.factorization a.minFac - 2 = b.factorization b.minFac - 2 := congrArg Prod.snd hab
    have h3 : a.factorization a.minFac = b.factorization b.minFac := by omega
    calc a = a.minFac ^ (a.factorization a.minFac) := haeq
      _ = b.minFac ^ (b.factorization b.minFac) := by rw [h3, h1]
      _ = b := hbeq.symm
  have hsum_le : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤
      ∑ pk ∈ (Finset.Icc 2 N) ×ˢ (Finset.range N), (1 : ℝ) / ((pk.1 : ℝ) ^ (pk.2 + 2)) := by
    have hterm : ∀ n ∈ S, (1 : ℝ) / (n : ℝ) = (1 : ℝ) / (((f n).1 : ℝ) ^ ((f n).2 + 2)) := by
      intro n hn
      obtain ⟨_, hk2, heq⟩ := hf_prop n hn
      dsimp only [f]
      have hadd : n.factorization n.minFac - 2 + 2 = n.factorization n.minFac := by omega
      rw [hadd]; congr 1
      have hcast : (n : ℝ) = ((n.minFac ^ (n.factorization n.minFac) : ℕ) : ℝ) := by exact_mod_cast heq
      simpa [Nat.cast_pow] using hcast
    have himg : ∑ pk ∈ S.image f, (1 : ℝ) / ((pk.1 : ℝ) ^ (pk.2 + 2)) =
        ∑ n ∈ S, (1 : ℝ) / (((f n).1 : ℝ) ^ ((f n).2 + 2)) :=
      Finset.sum_image (fun a ha b hb h => hf_inj ha hb h)
    rw [Finset.sum_congr rfl hterm, ← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_maps) fun _ _ _ => by positivity
  refine hsum_le.trans ?_
  rw [Finset.sum_product]
  have hinner : ∀ p ∈ Finset.Icc 2 N,
      ∑ k ∈ Finset.range N, (1 : ℝ) / ((p : ℝ) ^ (k + 2)) ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hinv_lt1 : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hp_gt1
    have hrew : ∑ k ∈ Finset.range N, (1 : ℝ) / ((p : ℝ) ^ (k + 2)) =
        (1 / (p : ℝ) ^ 2) * ∑ k ∈ Finset.range N, ((1 : ℝ) / (p : ℝ)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add, one_div_pow]; ring
    rw [hrew]
    have hgeom : ∑ k ∈ Finset.range N, ((1 : ℝ) / (p : ℝ)) ^ k ≤ 1 / (1 - 1 / (p : ℝ)) := by
      rw [geom_sum_eq hinv_lt1.ne]
      have hneg : (((1 : ℝ) / (p : ℝ)) ^ N - 1) / (1 / (p : ℝ) - 1) =
          (1 - ((1 : ℝ) / (p : ℝ)) ^ N) / (1 - 1 / (p : ℝ)) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hneg]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : 0 ≤ (1 : ℝ) / (p : ℝ)) N]) (by linarith)
    calc (1 / (p : ℝ) ^ 2) * ∑ k ∈ Finset.range N, ((1 : ℝ) / (p : ℝ)) ^ k
        ≤ (1 / (p : ℝ) ^ 2) * (1 / (1 - 1 / (p : ℝ))) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by field_simp [hp_pos.ne', (sub_pos.mpr hp_gt1).ne']; ring
  refine (Finset.sum_le_sum hinner).trans ?_
  by_cases hN2 : N < 2
  · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num
  · push Not at hN2
    have htele : ∀ M : ℕ, 2 ≤ M → ∑ p ∈ Finset.Icc 2 M, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) = 1 - 1 / (M : ℝ) := by
      intro M hM2
      induction M, hM2 using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast; ring
    rw [htele N hN2]; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

/-- Tail bound `∑_{p > X} 1 / p^{1 + 1/log X} ≤ 12` via geometric blocks `y_k = X^(k+1)` + Mertens. -/
lemma sum_prime_tail_le_twelve {X : ℝ} (hX : 4 ≤ X) :
    let σ : ℝ := 1 + 1 / Real.log X
    ∑' n : ℕ, (if Nat.Prime n ∧ ⌊X⌋₊ < n then (1 : ℝ) / (n : ℝ) ^ σ else 0) ≤ 12 := by
  intro σ
  have hlogX_gt1 : 1 < Real.log X := by
    have : Real.exp 1 < X := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  have hlogX_pos : 0 < Real.log X := by linarith
  refine Real.tsum_le_of_sum_range_le (fun n => by split_ifs <;> positivity) (fun N => ?_)
  set K : ℕ := N
  have hK : (N : ℝ) < X ^ K :=
    lt_of_lt_of_le (show (N : ℝ) < (2 : ℝ) ^ N by exact_mod_cast Nat.lt_two_pow_self)
      (pow_le_pow_left₀ (by norm_num) (by linarith) N)
  have hcov : (Finset.range N).filter (fun n => Nat.Prime n ∧ ⌊X⌋₊ < n) ⊆
      (Finset.range K).biUnion (fun k => (Finset.Ioc ⌊X ^ (k + 1)⌋₊ ⌊X ^ (k + 2)⌋₊).filter Nat.Prime) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hlt_pow : (n : ℝ) < X ^ (K + 1) :=
      lt_trans (by exact_mod_cast hn.1) (lt_trans hK (by
        rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < X) K]))
    have hgt_X : X < (n : ℝ) := (Nat.floor_lt (by linarith)).mp hn.2.2
    have hex : ∃ k, (n : ℝ) ≤ X ^ (k + 2) := ⟨K, hlt_pow.le.trans (pow_le_pow_right₀ (by linarith) (by omega : K + 1 ≤ K + 2))⟩
    set k := Nat.find hex with hk_def
    have hk_le : (n : ℝ) ≤ X ^ (k + 2) := Nat.find_spec hex
    have hk_gt : X ^ (k + 1) < (n : ℝ) := by
      cases hk_eq : k with
      | zero => simpa using hgt_X
      | succ k' =>
        have hlt : k' < Nat.find hex := by rw [← hk_def, hk_eq]; exact Nat.lt_succ_self k'
        exact not_le.mp (Nat.find_min hex hlt)
    have hk_ltK : k < K := by
      by_contra hge; push Not at hge
      have hpow_ge : X ^ (K + 1) ≤ X ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    rw [Finset.mem_biUnion]
    exact ⟨k, Finset.mem_range.mpr hk_ltK, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hk_gt, Nat.le_floor hk_le⟩, hn.2.1⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun k => (Finset.Ioc ⌊X ^ (k + 1)⌋₊ ⌊X ^ (k + 2)⌋₊).filter Nat.Prime) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have ha := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpa).1
    have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpb).1
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hfl : ⌊X ^ (a + 2)⌋₊ ≤ ⌊X ^ (b + 1)⌋₊ :=
        Nat.floor_mono (pow_le_pow_right₀ (by linarith) (by omega : a + 2 ≤ b + 1))
      omega
    · have hfl : ⌊X ^ (b + 2)⌋₊ ≤ ⌊X ^ (a + 1)⌋₊ :=
        Nat.floor_mono (pow_le_pow_right₀ (by linarith) (by omega : b + 2 ≤ a + 1))
      omega
  have hstep1 : ∑ n ∈ Finset.range N, (if Nat.Prime n ∧ ⌊X⌋₊ < n then (1 : ℝ) / (n : ℝ) ^ σ else 0) ≤
      ∑ k ∈ Finset.range K, ∑ p ∈ (Finset.Ioc ⌊X ^ (k + 1)⌋₊ ⌊X ^ (k + 2)⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ^ σ := by
    rw [← Finset.sum_filter, ← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
  have hblock : ∀ k : ℕ,
      ∑ p ∈ (Finset.Ioc ⌊X ^ (k + 1)⌋₊ ⌊X ^ (k + 2)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ σ ≤
      12 * (Real.exp (-1)) ^ (k + 1) := by
    intro k
    have ha_ge1 : 1 ≤ X ^ (k + 1) := one_le_pow₀ (by linarith)
    have hb_ge1 : 1 ≤ X ^ (k + 2) := one_le_pow₀ (by linarith)
    have hpt : ∀ p ∈ (Finset.Ioc ⌊X ^ (k + 1)⌋₊ ⌊X ^ (k + 2)⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ^ σ ≤ (Real.exp (-1) ^ (k + 1) / Real.log X) * (ArithmeticFunction.vonMangoldt p / (p : ℝ)) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_gt : X ^ (k + 1) < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hp.1.1
      have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans (by positivity) hp_gt
      have hlogp_gt : ((k + 1 : ℕ) : ℝ) * Real.log X < Real.log (p : ℝ) := by
        have := Real.log_lt_log (by positivity) hp_gt
        rwa [Real.log_pow] at this
      have hlogp_geX : Real.log X ≤ Real.log (p : ℝ) := by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      have hpow_fac : (1 : ℝ) / (p : ℝ) ^ σ = (1 / (p : ℝ)) * Real.exp (-(Real.log (p : ℝ) / Real.log X)) := by
        dsimp only [σ]
        rw [Real.rpow_add hp_pos, Real.rpow_one, Real.rpow_def_of_pos hp_pos, Real.exp_neg,
          show Real.log (p : ℝ) * (1 / Real.log X) = Real.log (p : ℝ) / Real.log X by ring]
        field_simp [hp_pos.ne', (Real.exp_pos _).ne']
      have hexp_le : Real.exp (-(Real.log (p : ℝ) / Real.log X)) ≤ Real.exp (-1) ^ (k + 1) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        rw [mul_neg_one, neg_le_neg_iff, le_div_iff₀ hlogX_pos]
        exact hlogp_gt.le
      have hΛp : ArithmeticFunction.vonMangoldt p = Real.log (p : ℝ) :=
        ArithmeticFunction.vonMangoldt_apply_prime hp.2
      rw [hpow_fac, hΛp]
      have h1 : 1 / (p : ℝ) ≤ (1 / Real.log X) * (Real.log (p : ℝ) / (p : ℝ)) := by
        rw [show (1 / Real.log X) * (Real.log (p : ℝ) / (p : ℝ)) = (Real.log (p : ℝ) / Real.log X) * (1 / (p : ℝ)) by ring]
        exact le_mul_of_one_le_left (by positivity) ((one_le_div hlogX_pos).mpr hlogp_geX)
      calc (1 / (p : ℝ)) * Real.exp (-(Real.log (p : ℝ) / Real.log X))
          ≤ ((1 / Real.log X) * (Real.log (p : ℝ) / (p : ℝ))) * Real.exp (-1) ^ (k + 1) :=
            mul_le_mul h1 hexp_le (by positivity) (by positivity)
        _ = (Real.exp (-1) ^ (k + 1) / Real.log X) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
    have hsum_mert : ∑ d ∈ Finset.Ioc ⌊X ^ (k + 1)⌋₊ ⌊X ^ (k + 2)⌋₊,
        ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ 12 * Real.log X := by
      have hle_fl : ⌊X ^ (k + 1)⌋₊ ≤ ⌊X ^ (k + 2)⌋₊ :=
        Nat.floor_mono (pow_le_pow_right₀ (by linarith) (by omega))
      have hsplit : ∑ d ∈ Finset.Ioc 0 ⌊X ^ (k + 2)⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) =
          (∑ d ∈ Finset.Ioc 0 ⌊X ^ (k + 1)⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ)) +
          ∑ d ∈ Finset.Ioc ⌊X ^ (k + 1)⌋₊ ⌊X ^ (k + 2)⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
          rw [Finset.mem_Ioc] at hx1 hx2; omega)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hma := Mertens.sum_mangoldt_div_eq_log ha_ge1
      have hmb := Mertens.sum_mangoldt_div_eq_log hb_ge1
      have hlog_diff : Real.log (X ^ (k + 2)) - Real.log (X ^ (k + 1)) = Real.log X := by
        rw [Real.log_pow, Real.log_pow]; push_cast; ring
      have hlog4 : Real.log 4 ≤ 1.5 := by
        have h4 : (4 : ℝ) ≤ Real.exp 1.5 := by
          have h3 : (16 : ℝ) ≤ Real.exp 3 := by
            rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
            nlinarith [Real.exp_one_gt_d9]
          nlinarith [Real.exp_pos 1.5, show Real.exp 1.5 * Real.exp 1.5 = Real.exp 3 by rw [← Real.exp_add]; norm_num]
        exact (Real.log_le_log (by norm_num) h4).trans_eq (Real.log_exp _)
      have habs_a := (abs_le.mp hma).1
      have habs_b := (abs_le.mp hmb).2
      nlinarith
    calc ∑ p ∈ (Finset.Ioc ⌊X ^ (k + 1)⌋₊ ⌊X ^ (k + 2)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ σ
        ≤ ∑ p ∈ (Finset.Ioc ⌊X ^ (k + 1)⌋₊ ⌊X ^ (k + 2)⌋₊).filter Nat.Prime,
            (Real.exp (-1) ^ (k + 1) / Real.log X) * (ArithmeticFunction.vonMangoldt p / (p : ℝ)) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ d ∈ Finset.Ioc ⌊X ^ (k + 1)⌋₊ ⌊X ^ (k + 2)⌋₊,
            (Real.exp (-1) ^ (k + 1) / Real.log X) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
      _ = (Real.exp (-1) ^ (k + 1) / Real.log X) *
            ∑ d ∈ Finset.Ioc ⌊X ^ (k + 1)⌋₊ ⌊X ^ (k + 2)⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (Real.exp (-1) ^ (k + 1) / Real.log X) * (12 * Real.log X) :=
          mul_le_mul_of_nonneg_left hsum_mert (by positivity)
      _ = 12 * Real.exp (-1) ^ (k + 1) := by field_simp [hlogX_pos.ne']
  refine hstep1.trans ((Finset.sum_le_sum fun k _ => hblock k).trans ?_)
  have he_inv : Real.exp (-1) < 1 := by
    rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_one_gt_d9])
  have hgeom : ∑ k ∈ Finset.range K, Real.exp (-1) ^ (k + 1) ≤ 1 := by
    simp_rw [pow_succ, ← Finset.sum_mul]
    rw [geom_sum_eq he_inv.ne]
    have hrew : (Real.exp (-1) ^ K - 1) / (Real.exp (-1) - 1) = (1 - Real.exp (-1) ^ K) / (1 - Real.exp (-1)) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hrew]
    have hle1 : (1 - Real.exp (-1) ^ K) / (1 - Real.exp (-1)) * Real.exp (-1) ≤
        1 / (1 - Real.exp (-1)) * Real.exp (-1) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-1)).le K]) (by linarith))
        (Real.exp_pos _).le
    have hle2 : 1 / (1 - Real.exp (-1)) * Real.exp (-1) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (by linarith)]
      have h2 : 2 * Real.exp (-1) ≤ 1 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
      linarith
    exact hle1.trans hle2
  rw [← Finset.mul_sum]; linarith

/-- Head difference bound `∑_{p ≤ X} |1/p - 1/p^{1 + 1/log X}| ≤ 7` via Mertens. -/
lemma sum_prime_head_diff_le_seven {X : ℝ} (hX : 4 ≤ X) :
    let σ : ℝ := 1 + 1 / Real.log X
    ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, |(1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ| ≤ 7 := by
  intro σ
  have hlogX_gt1 : 1 < Real.log X := by
    have : Real.exp 1 < X := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  have hlogX_pos : 0 < Real.log X := by linarith
  have hpt : ∀ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      |(1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ| ≤ (1 / Real.log X) * (ArithmeticFunction.vonMangoldt p / (p : ℝ)) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    have hpow : (1 : ℝ) / (p : ℝ) ^ σ = (1 / (p : ℝ)) * Real.exp (-(Real.log (p : ℝ) / Real.log X)) := by
      dsimp only [σ]
      rw [Real.rpow_add hp_pos, Real.rpow_one, Real.rpow_def_of_pos hp_pos, Real.exp_neg,
        show Real.log (p : ℝ) * (1 / Real.log X) = Real.log (p : ℝ) / Real.log X by ring]
      field_simp [hp_pos.ne', (Real.exp_pos _).ne']
    rw [hpow, show (1 : ℝ) / (p : ℝ) - (1 / (p : ℝ)) * Real.exp (-(Real.log (p : ℝ) / Real.log X)) =
      (1 / (p : ℝ)) * (1 - Real.exp (-(Real.log (p : ℝ) / Real.log X))) by ring]
    have h1sub_nn : 0 ≤ 1 - Real.exp (-(Real.log (p : ℝ) / Real.log X)) := by
      have hneg : -(Real.log (p : ℝ) / Real.log X) ≤ 0 := neg_nonpos.mpr (div_nonneg hlogp_nn hlogX_pos.le)
      linarith [Real.exp_le_one_iff.mpr hneg]
    have h1sub_le : 1 - Real.exp (-(Real.log (p : ℝ) / Real.log X)) ≤ Real.log (p : ℝ) / Real.log X := by
      linarith [Real.add_one_le_exp (-(Real.log (p : ℝ) / Real.log X))]
    rw [abs_of_nonneg (mul_nonneg (by positivity) h1sub_nn), ArithmeticFunction.vonMangoldt_apply_prime hpr]
    calc (1 / (p : ℝ)) * (1 - Real.exp (-(Real.log (p : ℝ) / Real.log X)))
        ≤ (1 / (p : ℝ)) * (Real.log (p : ℝ) / Real.log X) := mul_le_mul_of_nonneg_left h1sub_le (by positivity)
      _ = (1 / Real.log X) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  have hsub : (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime ⊆ Finset.Ioc 0 ⌊X⌋₊ := fun p hp => by
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Ioc.mpr ⟨by omega, h1.2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))).trans ?_
  rw [← Finset.mul_sum]
  have hm := (abs_le.mp (Mertens.sum_mangoldt_div_eq_log (by linarith : 1 ≤ X))).2
  have hlog4 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp _)
  rw [one_div_mul_eq_div, div_le_iff₀ hlogX_pos]; linarith

/-- Non-vacuity witness for `T3D_RHNonPretentiousPart3`. -/
example : 0 ≤ pretentiousDistSq (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) 10 :=
  pretentiousDistSq_nonneg (fun _ => by simp) (fun _ => by simp) 10

end HardGapBarrier1.ShellLowerBound
