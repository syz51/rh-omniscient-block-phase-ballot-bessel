/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part2a
import HardGapBarrier1.ShellLowerBound.T3D_MR_SmallFreqPart1

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Part 2b: Ramaré Pointwise Error Bound)

Proves `ramare_err_pointwise`: for every `n ∈ Icc (⌊X⌋₊ + 1) ⌊6 * X⌋₊`, the Ramaré splitting
error coefficient `ramareErrCoeff χ P Q D Δ X n` vanishes in the interior (except for prime-square
divisors `p² ∣ n`) and is bounded by `(2 * 1_{n ∈ Bdry} + #{p ∈ [P, Q] : p² ∣ n}) / n`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real

private lemma abs_moebius_le_one' (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

/-- Boundary strip `Ioc ⌊X⌋₊ ⌊exp(1/Δ) * X⌋₊ ∪ Ioc ⌊2*X⌋₊ ⌊2 * exp(1/Δ) * X⌋₊` of the Ramaré split. -/
noncomputable def ramareBdry (Δ : ℕ) (X : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊X⌋₊ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊ ∪
    Finset.Ioc ⌊2 * X⌋₊ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊

/-- Pointwise bound on `ramareErrCoeff χ P Q D Δ X n` for `n ∈ Icc (⌊X⌋₊ + 1) ⌊6 * X⌋₊`. -/
lemma ramare_err_pointwise {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {P Q D Δ : ℕ} {X : ℝ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hΔ : 1 ≤ Δ) (hX : 16 ≤ X)
    {n : ℕ} (hn : n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊6 * X⌋₊) :
    ‖ramareErrCoeff χ P Q D Δ X n‖ ≤
      ((if n ∈ ramareBdry Δ X then (2 : ℝ) else 0) +
        (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ)) / (n : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hX_pos : 0 < X := by linarith
  have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set R := bucketCount P Q Δ
  set S := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun k => 1 ≤ omegaIcc P Q k ∧ omegaIcc P Q k ≤ D)
  have hpart := primeBucket_partition hP hPQ hΔ
  unfold ramareErrCoeff
  rw [norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ hn_real.le
  let actPred : ℕ → Prop := fun p =>
    p ∣ n ∧ ∃ r ∈ Finset.range R, p ∈ primeBucket P Q Δ r ∧
      n / p ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter
        (fun m => omegaIcc P Q m < D)
  let termP : ℕ → ℂ := fun p =>
    if actPred p then ((ArithmeticFunction.moebius p : ℂ) * χ p) *
      ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
        (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))
    else 0
  have hcoeff_single : ramareProdCoeff χ P Q D Δ X n =
      ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, termP p := by
    unfold ramareProdCoeff
    rw [← hpart.1, Finset.sum_biUnion hpart.2]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun p hp => ?_
    have huniq : ∀ r' ∈ Finset.range R, p ∈ primeBucket P Q Δ r' → r' = r := fun r' hr' hp' => by
      by_contra hne
      exact Finset.disjoint_left.mp (hpart.2 hr' hr hne) hp' hp
    have hiff : (p ∣ n ∧ n / p ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter
          (fun m => omegaIcc P Q m < D)) ↔ actPred p := by
      constructor
      · intro h; exact ⟨h.1, r, hr, hp, h.2⟩
      · rintro ⟨hd, r', hr', hp', hm⟩; rw [huniq r' hr' hp'] at hm; exact ⟨hd, hm⟩
    dsimp only [termP]
    by_cases hcond : p ∣ n ∧ n / p ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter
        (fun m => omegaIcc P Q m < D)
    · have hact : actPred p := hiff.mp hcond
      simp only [hcond, and_self, hact, ↓reduceIte]
    · have hnact : ¬ actPred p := mt hiff.mpr hcond
      simp only [hcond, hnact, ↓reduceIte]
  let goodP : Finset ℕ := ((Finset.Icc P Q).filter Nat.Prime).filter (fun p => p ∣ n ∧ ¬ p ^ 2 ∣ n)
  let sqP : Finset ℕ := (Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)
  have hterm_norm1 : ∀ p : ℕ, ‖((ArithmeticFunction.moebius p : ℂ) * χ p) *
      ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
        (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))‖ ≤ 1 := fun p => by
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hμ1 : |(ArithmeticFunction.moebius p : ℝ)| ≤ 1 := abs_moebius_le_one' p
    have hμ2 : |(ArithmeticFunction.moebius (n / p) : ℝ)| ≤ 1 := abs_moebius_le_one' (n / p)
    have hden1 : (1 : ℝ) ≤ ((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + omegaIcc P Q (n / p))
    have hleft : |(ArithmeticFunction.moebius p : ℝ)| * ‖χ p‖ ≤ 1 :=
      (mul_le_mul hμ1 (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans (by norm_num)
    have hright : |(ArithmeticFunction.moebius (n / p) : ℝ)| * ‖χ (n / p)‖ /
        ((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr
        (((mul_le_mul hμ2 (norm_dirichletChar_le_one χ (n / p)) (norm_nonneg _) zero_le_one).trans (by norm_num)).trans hden1)
    exact (mul_le_mul hleft hright (by positivity) zero_le_one).trans (by norm_num)
  have hω_step : ∀ p ∈ goodP, 1 + omegaIcc P Q (n / p) = omegaIcc P Q n := fun p hp => by
    have hm := Finset.mem_filter.mp hp
    have hpr : p.Prime := (Finset.mem_filter.mp hm.1).2
    have hpIcc : p ∈ Finset.Icc P Q := (Finset.mem_filter.mp hm.1).1
    have hdvd : p ∣ n := hm.2.1
    have hnsq : ¬ p ^ 2 ∣ n := hm.2.2
    have hcop : Nat.Coprime p (n / p) := hpr.coprime_iff_not_dvd.mpr fun h =>
      hnsq (by rw [sq]; exact mul_dvd_mul_left p h |> fun h1 => by rwa [Nat.mul_div_cancel' hdvd] at h1)
    have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    unfold omegaIcc
    have hset : (Finset.Icc P Q).filter (fun q => q.Prime ∧ q ∣ n) =
        insert p ((Finset.Icc P Q).filter (fun q => q.Prime ∧ q ∣ n / p)) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hqI, hqpr, hqdvd⟩
        by_cases hqp : q = p
        · left; exact hqp
        · right; exact ⟨hqI, hqpr, ((Nat.coprime_primes hqpr hpr).mpr hqp).dvd_of_dvd_mul_left (hmul_eq.symm ▸ hqdvd)⟩
      · rintro (rfl | ⟨hqI, hqpr, hqdvd⟩)
        · exact ⟨hpIcc, hpr, hdvd⟩
        · exact ⟨hqI, hqpr, dvd_trans hqdvd (Nat.div_dvd_of_dvd hdvd)⟩
    have hnot : p ∉ (Finset.Icc P Q).filter (fun q => q.Prime ∧ q ∣ n / p) := by
      simp only [Finset.mem_filter, not_and]
      intro _ _ h; exact hpr.not_dvd_one (by
        have := Nat.dvd_gcd (dvd_refl p) h; rwa [hcop.gcd_eq_one] at this)
    rw [hset, Finset.card_insert_of_notMem hnot]; omega
  have hgood_term : ∀ p ∈ goodP,
      ((ArithmeticFunction.moebius p : ℂ) * χ p) *
        ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
          (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ)) =
      (ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ) := fun p hp => by
    have hm := Finset.mem_filter.mp hp
    have hpr : p.Prime := (Finset.mem_filter.mp hm.1).2
    have hdvd : p ∣ n := hm.2.1
    have hnsq : ¬ p ^ 2 ∣ n := hm.2.2
    have hcop : Nat.Coprime p (n / p) := hpr.coprime_iff_not_dvd.mpr fun h =>
      hnsq (by rw [sq]; exact mul_dvd_mul_left p h |> fun h1 => by rwa [Nat.mul_div_cancel' hdvd] at h1)
    have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    have hμ : (ArithmeticFunction.moebius p : ℂ) * (ArithmeticFunction.moebius (n / p) : ℂ) =
        (ArithmeticFunction.moebius n : ℂ) := by
      have := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      rw [hmul_eq] at this; exact_mod_cast this.symm
    have hχ : χ p * χ (n / p) = χ n := by rw [← map_mul, ← Nat.cast_mul, hmul_eq]
    rw [hω_step p hp]
    calc ((ArithmeticFunction.moebius p : ℂ) * χ p) *
          ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) / ((omegaIcc P Q n : ℝ) : ℂ))
        = ((ArithmeticFunction.moebius p : ℂ) * (ArithmeticFunction.moebius (n / p) : ℂ)) *
            (χ p * χ (n / p)) / ((omegaIcc P Q n : ℝ) : ℂ) := by ring
      _ = (ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ) := by rw [hμ, hχ]
  have hsplit_prod : ramareProdCoeff χ P Q D Δ X n = (∑ p ∈ goodP, termP p) + ∑ p ∈ sqP, termP p := by
    rw [hcoeff_single]
    have hdisj : Disjoint goodP sqP := Finset.disjoint_left.mpr fun p h1 h2 =>
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hsub : goodP ∪ sqP ⊆ (Finset.Icc P Q).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2.1⟩
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset hsub fun p hp hnot => ?_
    have hndvd : ¬ p ∣ n := by
      intro hdvd
      by_cases hsq : p ^ 2 ∣ n
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
          (Finset.mem_filter.mp hp).2, hsq⟩))
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hdvd, hsq⟩))
    simp [termP, actPred, hndvd]
  have hsq_bd : ‖∑ p ∈ sqP, termP p‖ ≤ (sqP.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ sqP, ‖termP p‖ ≤ ∑ _p ∈ sqP, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
          dsimp only [termP]; split_ifs
          · exact hterm_norm1 p
          · simp
      _ = (sqP.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsplit_prod]
  have htri : ‖(if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) -
        ((∑ p ∈ goodP, termP p) + ∑ p ∈ sqP, termP p)‖ ≤
      ‖(if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) - ∑ p ∈ goodP, termP p‖ +
        (sqP.card : ℝ) := by
    have hrew : (if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) -
          ((∑ p ∈ goodP, termP p) + ∑ p ∈ sqP, termP p) =
        ((if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) - ∑ p ∈ goodP, termP p) -
          ∑ p ∈ sqP, termP p := by ring
    rw [hrew]; exact (norm_sub_le _ _).trans (by linarith)
  refine htri.trans (add_le_add ?_ le_rfl)
  by_cases hbd : n ∈ ramareBdry Δ X
  · simp only [hbd, ↓reduceIte]
    have h1 : ‖if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0‖ ≤ 1 := by
      split_ifs
      · rw [norm_mul, Complex.norm_intCast]
        have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := abs_moebius_le_one' n
        exact (mul_le_mul hμ (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
      · simp
    have h2 : ‖∑ p ∈ goodP, termP p‖ ≤ 1 := by
      by_cases hω0 : omegaIcc P Q n = 0
      · have hemp : goodP = ∅ := by
          ext p; simp only [goodP, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro ⟨hI, hpr⟩ hdvd _
          have : 0 < omegaIcc P Q n := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hI, hpr, hdvd⟩⟩
          omega
        rw [hemp, Finset.sum_empty, norm_zero]; exact zero_le_one
      · refine (norm_sum_le _ _).trans ?_
        have hle_good : goodP.card ≤ omegaIcc P Q n := by
          refine Finset.card_le_card fun p hp => ?_
          have hm := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm.1).1, (Finset.mem_filter.mp hm.1).2, hm.2.1⟩
        calc ∑ p ∈ goodP, ‖termP p‖ ≤ ∑ _p ∈ goodP, (1 / (omegaIcc P Q n : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              dsimp only [termP]; split_ifs
              · rw [hgood_term p hp, norm_div, norm_mul, Complex.norm_intCast, Complex.norm_real,
                  Real.norm_of_nonneg (Nat.cast_nonneg _)]
                have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := abs_moebius_le_one' n
                exact div_le_div_of_nonneg_right
                  ((mul_le_mul hμ (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num))
                  (Nat.cast_nonneg _)
              · simp
          _ = (goodP.card : ℝ) / (omegaIcc P Q n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ 1 := (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hω0))).mpr (by exact_mod_cast hle_good)
    exact (norm_sub_le _ _).trans (by linarith)
  · simp only [hbd, ↓reduceIte]
    have hnot_b1 : n ∉ Finset.Ioc ⌊X⌋₊ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊ :=
      fun h => hbd (Finset.mem_union_left _ h)
    have hnot_b2 : n ∉ Finset.Ioc ⌊2 * X⌋₊ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊ :=
      fun h => hbd (Finset.mem_union_right _ h)
    by_cases hn_gt2X : ⌊2 * X⌋₊ < n
    · have hn_notS : n ∉ S := fun h => by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2; omega
      have hn_gt_hi : ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊ < n := by
        simp only [Finset.mem_Ioc, not_and, not_le] at hnot_b2; exact hnot_b2 hn_gt2X
      have hsum0 : ∑ p ∈ goodP, termP p = 0 := Finset.sum_eq_zero fun p _ => by
        dsimp only [termP]; split_ifs with hact
        · exfalso
          obtain ⟨hdvd, r, _, hp_b, hm_in⟩ := hact
          have hp_lt : (p : ℝ) < bucketLeft P Δ (r + 1) := (Finset.mem_filter.mp hp_b).2.2.2
          have hv_pos : 0 < bucketLeft P Δ r := by unfold bucketLeft; positivity
          have hv_ratio : bucketLeft P Δ (r + 1) = bucketLeft P Δ r * Real.exp (1 / (Δ : ℝ)) := by
            unfold bucketLeft; rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]; ring
          have hm_le : ((n / p : ℕ) : ℝ) ≤ 2 * X / bucketLeft P Δ r :=
            (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm_in).1).2
          have hn_le : (n : ℝ) ≤ 2 * Real.exp (1 / (Δ : ℝ)) * X := by
            have h1 : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
            rw [h1]
            calc (p : ℝ) * ((n / p : ℕ) : ℝ)
                ≤ (bucketLeft P Δ r * Real.exp (1 / (Δ : ℝ))) * (2 * X / bucketLeft P Δ r) :=
                  mul_le_mul (by linarith [hp_lt, hv_ratio]) hm_le (Nat.cast_nonneg _) (by positivity)
              _ = 2 * Real.exp (1 / (Δ : ℝ)) * X := by field_simp [hv_pos.ne']
          have := Nat.le_floor hn_le; omega
        · rfl
      simp [hn_notS, hsum0]
    · have hn_gt_lo : ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊ < n := by
        have h1 : ⌊X⌋₊ < n := by have := (Finset.mem_Icc.mp hn).1; omega
        simp only [Finset.mem_Ioc, not_and, not_le] at hnot_b1; exact hnot_b1 h1
      have hn_real_gt : Real.exp (1 / (Δ : ℝ)) * X < (n : ℝ) := by
        have h1 := Nat.lt_floor_add_one (Real.exp (1 / (Δ : ℝ)) * X)
        have h2 : (⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt_lo
        linarith
      have hn_real_le : (n : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by linarith)).mp (by omega)
      by_cases hsq_ne : sqP.Nonempty
      · obtain ⟨q₀, hq₀⟩ := hsq_ne
        have hqpr : q₀.Prime := (Finset.mem_filter.mp hq₀).2.1
        have hqsq : q₀ ^ 2 ∣ n := (Finset.mem_filter.mp hq₀).2.2
        have hμ0 : ArithmeticFunction.moebius n = 0 := by
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
          intro hsf; exact hqpr.not_isUnit (hsf q₀ (by rwa [← sq]))
        have hsum0 : ∑ p ∈ goodP, termP p = 0 := Finset.sum_eq_zero fun p hp => by
          dsimp only [termP]; split_ifs
          · rw [hgood_term p hp, hμ0]; simp
          · rfl
        simp [hμ0, hsum0]
      · have hgood_eq : goodP = (Finset.Icc P Q).filter (fun p => p.Prime ∧ p ∣ n) := by
          ext p; simp only [goodP, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hI, hpr⟩, hd, _⟩; exact ⟨hI, hpr, hd⟩
          · rintro ⟨hI, hpr, hd⟩
            refine ⟨⟨hI, hpr⟩, hd, fun hsq => hsq_ne ⟨p, Finset.mem_filter.mpr ⟨hI, hpr, hsq⟩⟩⟩
        have hgood_card : goodP.card = omegaIcc P Q n := by rw [hgood_eq]; rfl
        have hact_iff : ∀ p ∈ goodP, actPred p ↔ omegaIcc P Q n ≤ D := fun p hp => by
          have hm := Finset.mem_filter.mp hp
          have hpr : p.Prime := (Finset.mem_filter.mp hm.1).2
          have hdvd : p ∣ n := hm.2.1
          have hω_sub := hω_step p hp
          obtain ⟨r, hr, hp_b⟩ : ∃ r ∈ Finset.range R, p ∈ primeBucket P Q Δ r := by
            have hp_in : p ∈ (Finset.Icc P Q).filter Nat.Prime := hm.1
            rw [← hpart.1] at hp_in
            exact Finset.mem_biUnion.mp hp_in
          have hp_rng := (Finset.mem_filter.mp hp_b).2.2
          have hv_pos : 0 < bucketLeft P Δ r := by unfold bucketLeft; positivity
          have hv_ratio : bucketLeft P Δ (r + 1) = bucketLeft P Δ r * Real.exp (1 / (Δ : ℝ)) := by
            unfold bucketLeft; rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]; ring
          have hnp_gt : X / bucketLeft P Δ r < ((n / p : ℕ) : ℝ) := by
            have h1 : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
            rw [div_lt_iff₀ hv_pos]
            have h2 : Real.exp (1 / (Δ : ℝ)) * X < (bucketLeft P Δ r * Real.exp (1 / (Δ : ℝ))) * ((n / p : ℕ) : ℝ) := by
              have h3 : (p : ℝ) * ((n / p : ℕ) : ℝ) < (bucketLeft P Δ r * Real.exp (1 / (Δ : ℝ))) * ((n / p : ℕ) : ℝ) := by
                have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hpr.pos
                exact mul_lt_mul_of_pos_right (by linarith [hp_rng.2, hv_ratio]) (by exact_mod_cast hnp_pos)
              linarith [hn_real_gt, h1, h3]
            nlinarith [Real.exp_pos (1 / (Δ : ℝ))]
          have hnp_le : ((n / p : ℕ) : ℝ) ≤ 2 * X / bucketLeft P Δ r := by
            have h1 : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
            rw [le_div_iff₀ hv_pos]
            have h2 : bucketLeft P Δ r * ((n / p : ℕ) : ℝ) ≤ (p : ℝ) * ((n / p : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hp_rng.1 (Nat.cast_nonneg _)
            linarith
          have hnp_Ioc : n / p ∈ Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊ :=
            Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hnp_gt, Nat.le_floor hnp_le⟩
          constructor
          · rintro ⟨_, _, _, _, hm_in⟩; have := (Finset.mem_filter.mp hm_in).2; omega
          · intro hle; exact ⟨hdvd, r, hr, hp_b, Finset.mem_filter.mpr ⟨hnp_Ioc, by omega⟩⟩
        by_cases hS : n ∈ S
        · have hω_pos : 1 ≤ omegaIcc P Q n := (Finset.mem_filter.mp hS).2.1
          have hω_le : omegaIcc P Q n ≤ D := (Finset.mem_filter.mp hS).2.2
          have hsum_eq : ∑ p ∈ goodP, termP p = (ArithmeticFunction.moebius n : ℂ) * χ n := by
            have h1 : ∑ p ∈ goodP, termP p =
                ∑ _p ∈ goodP, ((ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ)) :=
              Finset.sum_congr rfl fun p hp => by
                dsimp only [termP]
                have hact := (hact_iff p hp).mpr hω_le
                simp only [hact, ↓reduceIte, hgood_term p hp]
            rw [h1, Finset.sum_const, nsmul_eq_mul, hgood_card, Complex.ofReal_natCast]
            have hne : (omegaIcc P Q n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [← mul_div_assoc, mul_div_cancel_left₀ _ hne]
          simp [hS, hsum_eq]
        · have hn_Ioc : n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ :=
            Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega, by omega⟩
          have hω_out : omegaIcc P Q n = 0 ∨ D < omegaIcc P Q n := by
            by_contra h; push Not at h
            exact hS (Finset.mem_filter.mpr ⟨hn_Ioc, by omega, by omega⟩)
          have hsum0 : ∑ p ∈ goodP, termP p = 0 := by
            rcases hω_out with h0 | hgt
            · have hemp : goodP = ∅ := Finset.card_eq_zero.mp (hgood_card.trans h0)
              rw [hemp, Finset.sum_empty]
            · refine Finset.sum_eq_zero fun p hp => ?_
              dsimp only [termP]
              have hnot : ¬ actPred p := fun h => by have := (hact_iff p hp).mp h; omega
              simp only [hnot, ↓reduceIte]
          simp [hS, hsum0]

/-- Non-vacuity witness for `T3D_MR_Prop1Part2b`. -/
example : ‖ramareErrCoeff (1 : DirichletCharacter ℂ 1) 2 3 2 1 16 17‖ ≤
    ((if 17 ∈ ramareBdry 1 16 then (2 : ℝ) else 0) +
      (((Finset.Icc 2 3).filter (fun p => p.Prime ∧ p ^ 2 ∣ 17)).card : ℝ)) / (17 : ℝ) :=
  ramare_err_pointwise (1 : DirichletCharacter ℂ 1) (by omega) (by omega) (by omega) (by norm_num)
    (by norm_num [Nat.floor_ofNat])

end HardGapBarrier1.ShellLowerBound
