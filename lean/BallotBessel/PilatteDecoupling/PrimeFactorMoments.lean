/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteTrace.AsymptoticHelpers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Factor Moment & Tail Bounds on Arbitrary Intervals (`TT25` §3.1 p. 26)

Pure-Mathlib (`Bucket B = 0`) elementary combinatorics proving BOTH Norton/Poisson prime-factor
bounds on ANY discrete interval `I = Finset.Icc a b` of length `N ≥ exp((log H)^{201/100})`:
1. `sum_choose_omegaSet_le`: `∑_{n ∈ I} Nat.choose (ω_Q(n)) m ≤ (μ^m / m!) * N + H^m`.
2. `norton_omegaP_tail_bound` (`TT25` p. 26 / `Pilatte` Eq. (23)):
   `#{n ∈ I : ω_P(n) > 2 J' V₀} ≤ 5 * exp(-J' V₀ / 3) * N`.
3. `norton_omegaP_moment_bound` (`TT25` p. 26 / `Pilatte` §3.2):
   `∑_{n ∈ I} ((ω_P(n) / V₀ + J') / J') ^ (2 * J') ≤ exp(5 * J') * N`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical
open Finset Real BallotBessel.PilatteWalks BallotBessel.PilatteTrace

noncomputable section

/-- Number of distinct primes in `Q` dividing an integer `n`. -/
def omegaSet (Q : Finset ℕ) (n : ℤ) : ℕ :=
  (Q.filter fun p : ℕ => (p : ℤ) ∣ n).card

/-- Number of distinct primes in `primeUnion P` dividing an integer `n` (`ω_P(n)`). -/
def omegaP {J' : ℕ} (P : Fin J' → Finset ℕ) (n : ℤ) : ℕ :=
  omegaSet (primeUnion P) n

/-- Multiples of `d ≥ 1` in any integer interval `Finset.Icc a b` number at most `N / d + 1`. -/
lemma card_Icc_dvd_le (a b : ℤ) {d : ℕ} (hd : 0 < d) :
    (((Finset.Icc a b).filter fun n => (d : ℤ) ∣ n).card : ℝ) ≤
      ((Finset.Icc a b).card : ℝ) / (d : ℝ) + 1 := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set S := (Finset.Icc a b).filter fun n => (d : ℤ) ∣ n
  by_cases hne : S.Nonempty
  · set m₀ := S.min' hne
    set m₁ := S.max' hne
    have hmin_mem : m₀ ∈ S := Finset.min'_mem S hne
    have hmax_mem : m₁ ∈ S := Finset.max'_mem S hne
    have hm₀_a : a ≤ m₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmin_mem).1).1
    have hm₁_b : m₁ ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmax_mem).1).2
    have hsub : S.card ≤ ((m₁ - m₀) / (d : ℤ)).toNat + 1 := by
      have hcard_le := Finset.card_le_card_of_injOn (fun n : ℤ => ((n - m₀) / (d : ℤ)).toNat)
        (fun n hn => by
          rw [Finset.mem_coe, Finset.mem_range]
          have hq : (n - m₀) / (d : ℤ) ≤ (m₁ - m₀) / (d : ℤ) :=
            Int.ediv_le_ediv hd_pos (by linarith [Finset.le_max' S n hn])
          have hq_nn : 0 ≤ (n - m₀) / (d : ℤ) :=
            Int.ediv_nonneg (by linarith [Finset.min'_le S n hn]) hd_pos.le
          have hq1_nn : 0 ≤ (m₁ - m₀) / (d : ℤ) :=
            Int.ediv_nonneg (by linarith [Finset.min'_le S m₁ hmax_mem]) hd_pos.le
          have hle_nat : ((n - m₀) / (d : ℤ)).toNat ≤ ((m₁ - m₀) / (d : ℤ)).toNat :=
            Int.toNat_le_toNat hq
          exact Nat.lt_succ_of_le hle_nat)
        (fun x hx y hy hxy => by
          have hx_dvd : (d : ℤ) ∣ x - m₀ :=
            dvd_sub (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hmin_mem).2
          have hy_dvd : (d : ℤ) ∣ y - m₀ :=
            dvd_sub (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hmin_mem).2
          have hx_nn : 0 ≤ (x - m₀) / (d : ℤ) :=
            Int.ediv_nonneg (by linarith [Finset.min'_le S x hx]) hd_pos.le
          have hy_nn : 0 ≤ (y - m₀) / (d : ℤ) :=
            Int.ediv_nonneg (by linarith [Finset.min'_le S y hy]) hd_pos.le
          have hq_eq : (x - m₀) / (d : ℤ) = (y - m₀) / (d : ℤ) := by
            have := congrArg (fun k : ℕ => (k : ℤ)) hxy
            rwa [Int.toNat_of_nonneg hx_nn, Int.toNat_of_nonneg hy_nn] at this
          have hx_mul := Int.ediv_mul_cancel hx_dvd
          have hy_mul := Int.ediv_mul_cancel hy_dvd
          rw [hq_eq] at hx_mul; linarith)
      simpa [Finset.card_range] using hcard_le
    have hdiff_le : m₁ - m₀ ≤ (Finset.Icc a b).card := by
      have hab : a ≤ b := le_trans hm₀_a (le_trans (Finset.min'_le S m₁ hmax_mem) hm₁_b)
      rw [Int.card_Icc]; omega
    have hmul_le : (((m₁ - m₀) / (d : ℤ)).toNat : ℤ) * (d : ℤ) ≤ (Finset.Icc a b).card := by
      have hnn : 0 ≤ (m₁ - m₀) / (d : ℤ) :=
        Int.ediv_nonneg (by linarith [Finset.min'_le S m₁ hmax_mem]) hd_pos.le
      have h1 : ((m₁ - m₀) / (d : ℤ)) * (d : ℤ) ≤ m₁ - m₀ := by
        have hrem := Int.emod_nonneg (m₁ - m₀) hd_pos.ne'
        have hdiv := Int.mul_ediv_add_emod (m₁ - m₀) (d : ℤ)
        linarith
      rw [Int.toNat_of_nonneg hnn]; linarith
    have hcast : (((m₁ - m₀) / (d : ℤ)).toNat : ℝ) ≤ ((Finset.Icc a b).card : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_rpos]; exact_mod_cast hmul_le
    have hS_cast : (S.card : ℝ) ≤ (((m₁ - m₀) / (d : ℤ)).toNat : ℝ) + 1 := by exact_mod_cast hsub
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]; positivity

/-- For a finite set of primes `T`, `∏ p ∈ T, (p : ℤ) ∣ n ↔ ∀ p ∈ T, (p : ℤ) ∣ n`. -/
lemma prod_primes_dvd_iff {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (n : ℤ) :
    ((∏ p ∈ T, p : ℕ) : ℤ) ∣ n ↔ ∀ p ∈ T, (p : ℤ) ∣ n := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Nat.cast_mul]
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr (fun heq => hp (heq ▸ hq))
    have hcopZ : IsCoprime (p : ℤ) ((∏ q ∈ s, q : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    constructor
    · intro hdvd
      rw [Finset.forall_mem_insert]
      exact ⟨dvd_trans (dvd_mul_right _ _) hdvd,
        (ih hs_prime).mp (dvd_trans (dvd_mul_left _ _) hdvd)⟩
    · intro hall
      rw [Finset.forall_mem_insert] at hall
      exact hcopZ.mul_dvd hall.1 ((ih hs_prime).mpr hall.2)

/-- Elementary symmetric sum bound: `∑_{T ∈ Q.powersetCard m} 1 / (∏ p ∈ T, p) ≤ μ ^ m / m!`. -/
lemma sum_powersetCard_inv_prod_le {Q : Finset ℕ} (_hQ : ∀ p ∈ Q, 0 < p)
    {μ : ℝ} (hμ : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ≤ μ) (m : ℕ) :
    ∑ T ∈ Q.powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) ≤
      μ ^ m / (m.factorial : ℝ) := by
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [le_div_iff₀ hfact_pos]
  let injSet := (Fintype.piFinset (fun _ : Fin m => Q)).filter Function.Injective
  have hsum_inj : (∑ f ∈ injSet, ∏ i : Fin m, (1 : ℝ) / (f i : ℝ)) ≤ μ ^ m := by
    calc ∑ f ∈ injSet, ∏ i : Fin m, (1 : ℝ) / (f i : ℝ)
        ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin m => Q), ∏ i : Fin m, (1 : ℝ) / (f i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      _ = ∏ _ : Fin m, ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) :=
          (Finset.prod_univ_sum (fun (_ : Fin m) => Q) (fun _ p => (1 : ℝ) / (p : ℝ))).symm
      _ = (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ^ m := by simp
      _ ≤ μ ^ m := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hμ m
  have hfiber : (∑ T ∈ Q.powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * (m.factorial : ℝ) =
      ∑ f ∈ injSet, ∏ i : Fin m, (1 : ℝ) / (f i : ℝ) := by
    have hmap : ∀ f ∈ injSet, Finset.univ.image f ∈ Q.powersetCard m := fun f hf => by
      obtain ⟨hpi, hinj⟩ := Finset.mem_filter.mp hf
      rw [Finset.mem_powersetCard]
      refine ⟨fun p hp => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact Fintype.mem_piFinset.mp hpi i
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_mul,
      ← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin m → ℕ => Finset.univ.image f) hmap]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨hTQ, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hval : ∀ f ∈ injSet.filter (fun f => Finset.univ.image f = T),
        (∏ i : Fin m, (1 : ℝ) / (f i : ℝ)) = (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      intro f hf
      have hf_inj := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hf_img := (Finset.mem_filter.mp hf).2
      rw [← hf_img, Nat.cast_prod, Finset.prod_image (fun _ _ _ _ h => hf_inj h),
        Finset.prod_div_distrib, Finset.prod_const_one]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard_fiber : (injSet.filter (fun f => Finset.univ.image f = T)).card = m.factorial := by
      have hbij : (injSet.filter (fun f => Finset.univ.image f = T)).card =
          Fintype.card (Fin m ≃ {p // p ∈ T}) := by
        refine Finset.card_bij
          (fun f hf => Equiv.ofBijective
            (fun i => ⟨f i, (Finset.mem_filter.mp hf).2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
            ⟨fun a b hab => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 (congrArg Subtype.val hab),
             fun y => by
               have hy : y.1 ∈ Finset.univ.image f := (Finset.mem_filter.mp hf).2.symm ▸ y.2
               obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
               exact ⟨i, Subtype.ext hi⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun f₁ _ f₂ _ h => funext fun i => congrArg Subtype.val (Equiv.congr_fun h i))
          (fun e _ => ⟨fun i => (e i).1, ?_, ?_⟩)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun i => hTQ (e i).2,
             fun a b hab => e.injective (Subtype.ext hab)⟩, ?_⟩
          ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2,
            fun hp => ⟨e.symm ⟨p, hp⟩, congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)⟩⟩
        · ext i; rfl
      have heqvT : {p // p ∈ T} ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hTcard])
      rw [hbij, Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) heqvT),
        Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hcard_fiber.symm
  rw [hfiber]; exact hsum_inj

/-- **Master Subset Moment Bound on Arbitrary Intervals:**
`∑_{n ∈ I} Nat.choose (omegaSet Q n) m ≤ μ^m / m! * N + H^m`. -/
theorem sum_choose_omegaSet_le {Q : Finset ℕ} {H : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≤ H) {μ : ℝ} (hμ : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ≤ μ)
    (a b : ℤ) (m : ℕ) :
    ∑ n ∈ Finset.Icc a b, ((Nat.choose (omegaSet Q n) m : ℕ) : ℝ) ≤
      (μ ^ m / (m.factorial : ℝ)) * ((Finset.Icc a b).card : ℝ) + (H : ℝ) ^ m := by
  have hchoose_eq : ∀ n : ℤ,
      ((Nat.choose (omegaSet Q n) m : ℕ) : ℝ) =
        ∑ T ∈ Q.powersetCard m,
          if ((∏ p ∈ T, p : ℕ) : ℤ) ∣ n then (1 : ℝ) else 0 := by
    intro n
    have hsub : (Q.filter fun p : ℕ => (p : ℤ) ∣ n).powersetCard m =
        (Q.powersetCard m).filter fun T => ((∏ p ∈ T, p : ℕ) : ℤ) ∣ n := by
      ext T
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      constructor
      · rintro ⟨hTsub, hTcard⟩
        refine ⟨⟨fun p hp => (hTsub hp).1, hTcard⟩, ?_⟩
        rw [prod_primes_dvd_iff (fun p hp => (hQ p (hTsub hp).1).1)]
        exact fun p hp => (hTsub hp).2
      · rintro ⟨⟨hTQ, hTcard⟩, hdvd⟩
        rw [prod_primes_dvd_iff (fun p hp => (hQ p (hTQ hp)).1)] at hdvd
        exact ⟨fun p hp => ⟨hTQ hp, hdvd p hp⟩, hTcard⟩
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← hsub, Finset.card_powersetCard]
    rfl
  simp_rw [hchoose_eq]
  rw [Finset.sum_comm]
  have hterm : ∀ T ∈ Q.powersetCard m,
      (∑ n ∈ Finset.Icc a b, if ((∏ p ∈ T, p : ℕ) : ℤ) ∣ n then (1 : ℝ) else 0) ≤
        ((Finset.Icc a b).card : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) + 1 := fun T hT => by
    have hTQ := (Finset.mem_powersetCard.mp hT).1
    have hd_pos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hQ p (hTQ hp)).1.pos
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact card_Icc_dvd_le a b hd_pos
  have h1 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have hmain : (∑ T ∈ Q.powersetCard m, ((Finset.Icc a b).card : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) ≤
      (μ ^ m / (m.factorial : ℝ)) * ((Finset.Icc a b).card : ℝ) := by
    have hrew : (∑ T ∈ Q.powersetCard m, ((Finset.Icc a b).card : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) =
        (∑ T ∈ Q.powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * ((Finset.Icc a b).card : ℝ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun T _ => by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right
      (sum_powersetCard_inv_prod_le (fun p hp => (hQ p hp).1.pos) hμ m) (Nat.cast_nonneg _)
  have hrem : ((Q.powersetCard m).card : ℝ) ≤ (H : ℝ) ^ m := by
    have hQcard : Q.card ≤ H :=
      (Finset.card_le_card (fun p hp => Finset.mem_Icc.mpr ⟨(hQ p hp).1.one_le, (hQ p hp).2⟩)).trans (by simp)
    have hch : (Q.powersetCard m).card ≤ Q.card ^ m := by
      rw [Finset.card_powersetCard]
      calc Nat.choose Q.card m ≤ Nat.descFactorial Q.card m := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
        _ ≤ Q.card ^ m := Nat.descFactorial_le_pow Q.card m
    exact_mod_cast hch.trans (Nat.pow_le_pow_left hQcard m)
  linarith

/-! ## Part 2: Elementary Stirling-Free Central Falling-Factorial Decay -/

/-- For every `m ≥ 20`, `m^m * m! / (2m)! ≤ exp(-m / 3)`. -/
lemma central_falling_ratio_le_exp_neg_third :
    ∀ m : ℕ, 20 ≤ m →
      ((m : ℝ) ^ m * (m.factorial : ℝ)) / ((2 * m).factorial : ℝ) ≤ Real.exp (-(m : ℝ) / 3) := by
  intro m hm
  have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_step : (272 / 100 : ℝ) * (21 / 82) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    have h1 : Real.exp (1 / 3 : ℝ) ≤ 143 / 100 := by
      have h3 : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : Real.exp (1 / 3 : ℝ) ^ 3 < (143 / 100 : ℝ) ^ 3 := by
        rw [h3]; exact lt_trans he_lt (by norm_num)
      by_contra hgt; push Not at hgt
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 143 / 100) hgt.le 3; linarith
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]; nlinarith
  induction m, hm using Nat.le_induction with
  | base =>
    have hrat : ((20 : ℝ) ^ 20 * ((Nat.factorial 20 : ℕ) : ℝ)) /
        ((Nat.factorial (2 * 20) : ℕ) : ℝ) ≤ 1 / 1000 := by norm_num [Nat.factorial]
    have hexp20 : (1 / 1000 : ℝ) ≤ Real.exp (-(20 : ℝ) / 3) := by
      have h3 : Real.exp ((20 : ℝ) / 3) ^ 3 = Real.exp 20 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have he20 : Real.exp 20 < (1000 : ℝ) ^ 3 := by
        rw [show Real.exp 20 = Real.exp 1 ^ 20 by rw [← Real.exp_nat_mul]; norm_num]
        exact lt_trans (pow_lt_pow_left₀ he_lt (Real.exp_pos _).le (by norm_num)) (by norm_num)
      have hlt : Real.exp ((20 : ℝ) / 3) < 1000 := by
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hge 3; linarith
      rw [show -(20 : ℝ) / 3 = -((20 : ℝ) / 3) by ring, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) hlt.le
    exact hrat.trans hexp20
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h2k_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hratio_id :
        (((k + 1 : ℕ) : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)) / ((2 * (k + 1)).factorial : ℝ) =
        (((k : ℝ) ^ k * (k.factorial : ℝ)) / ((2 * k).factorial : ℝ)) *
          ((1 + 1 / (k : ℝ)) ^ k * (((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 1)))) := by
      have hfac1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac2 : ((2 * (k + 1)).factorial : ℝ) =
          (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hpow : ((k + 1 : ℕ) : ℝ) ^ (k + 1) =
          (k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k * ((k : ℝ) + 1) := by
        push_cast; rw [pow_succ, ← mul_pow]
        congr 1; field_simp
      rw [hfac1, hfac2, hpow]
      have hne1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have hne2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hne3 : ((2 * k).factorial : ℝ) ≠ 0 := h2k_pos.ne'
      field_simp [hne1, hne2, hne3]
    have hpow_le_e : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / (k : ℝ)) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp 1 := by congr 1; field_simp
    have hfrac_le : ((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 1)) ≤ 21 / 82 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hk20 : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hstep_le : (1 + 1 / (k : ℝ)) ^ k * (((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 1))) ≤
        Real.exp (-(1 / 3 : ℝ)) :=
      (mul_le_mul (hpow_le_e.trans he_lt.le) hfrac_le (by positivity) (by norm_num)).trans hexp_step
    rw [hratio_id]
    calc (((k : ℝ) ^ k * (k.factorial : ℝ)) / ((2 * k).factorial : ℝ)) *
          ((1 + 1 / (k : ℝ)) ^ k * (((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 1))))
        ≤ Real.exp (-(k : ℝ) / 3) * Real.exp (-(1 / 3 : ℝ)) :=
          mul_le_mul ih hstep_le (by positivity) (Real.exp_pos _).le
      _ = Real.exp (-((k + 1 : ℕ) : ℝ) / 3) := by rw [← Real.exp_add]; congr 1; push_cast; ring

/-! ## Part 3: Norton Tail & Moment Bounds in Pilatte's Regime (`TT25` §3.1 p. 26) -/

/-- Auxiliary lower bound `1 / (2 * ε₁) - 1 ≤ pilatteVMax ε₁ H J` in Pilatte's regime. -/
lemma pilatte_V_ge_inv_eps {ε₁ : ℝ} {H J : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) :
    1 / (2 * ε₁) - 1 ≤ pilatteVMax ε₁ H J := by
  have h23 := pilatte_lemma_2_3 hε (by linarith) (pilatte_H_ge_200 hε hε_le hH) hJ0 hJ
  have hH0_big : (1000 : ℝ) ≤ Real.log (pilatteH0 ε₁ H) := by
    rw [pilatteH0, Real.log_exp]
    exact le_trans (by norm_num : (1000 : ℝ) ≤ (10 : ℝ) ^ 20)
      (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith))
  have herr_le1 : 32 / Real.log (pilatteH0 ε₁ H) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 := (abs_le.mp (h23.2.2.2.1 0 (by omega))).1
  have hratio : 1 / (2 * ε₁) ≤ ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hv0 : 1 / (2 * ε₁) - 1 ≤ pilatteVj ε₁ H J 0 := by linarith
  unfold pilatteVMax; rw [dite_eq_left (by omega)]
  exact hv0.trans (Finset.le_sup' (pilatteVj ε₁ H J) (Finset.mem_range.mpr (by omega)))

lemma pilatte_V_ge_999 {ε₁ : ℝ} {H J : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) :
    (999 : ℝ) ≤ pilatteVMax ε₁ H J := by
  have h1 := pilatte_V_ge_inv_eps hε hε_le hH hJ0 hJ
  have h1000 : (1000 : ℝ) ≤ 1 / (2 * ε₁) := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

lemma sum_inv_primeUnion_le {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) :
    ∑ p ∈ primeUnion P, (1 : ℝ) / (p : ℝ) ≤ (J' : ℝ) * V := by
  unfold primeUnion
  rw [Finset.sum_biUnion (fun i _ j _ hne => hP.2.1 i j hne)]
  calc ∑ j : Fin J', ∑ p ∈ P j, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _j : Fin J', V := Finset.sum_le_sum fun j _ => hP.2.2 j
    _ = (J' : ℝ) * V := by simp

/-- **Norton Prime-Factor Tail Bound on Arbitrary Intervals (`TT25` p. 26 / `Pilatte` Eq. (23)):**
`#{n ∈ I : ω_P(n) > 2 J' V₀} ≤ 5 * exp(-J' V₀ / 3) * N`. -/
theorem norton_omegaP_tail_bound {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    let V₀ : ℝ := pilatteVMax ε₁ H J
    (((Finset.Icc a b).filter fun n => 2 * (J' : ℝ) * V₀ < (omegaP P n : ℝ)).card : ℝ) ≤
      5 * Real.exp (-((J' : ℝ) * V₀) / 3) * ((Finset.Icc a b).card : ℝ) := by
  dsimp only
  set P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
  set V₀ : ℝ := pilatteVMax ε₁ H J
  set μ : ℝ := (J' : ℝ) * V₀
  set m : ℕ := ⌊μ⌋₊
  have hV := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV999 := pilatte_V_ge_999 hε hε_le hH hJ0 hJ
  have hJ'1 : (1 : ℝ) ≤ (J' : ℝ) := by exact_mod_cast hJ'0
  have hμ999 : (999 : ℝ) ≤ μ := by nlinarith
  have hm20 : 20 ≤ m := Nat.le_floor (by linarith : (20 : ℝ) ≤ μ)
  have hm_le : (m : ℝ) ≤ μ := Nat.floor_le (by linarith)
  have hμ_lt : μ < (m : ℝ) + 1 := Nat.lt_floor_add_one μ
  have hP := pilatte_subselection_primeFamily hε (by linarith) (pilatte_H_ge_200 hε hε_le hH)
    hJ0 hJ idx hidx
  have hQ_pr : ∀ p ∈ primeUnion P, p.Prime ∧ p ≤ H := fun p hp => by
    obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp
    have h1 := hP.1 k p hpk
    exact ⟨h1.1, Nat.le_of_lt (by exact_mod_cast h1.2.2)⟩
  have hmom := sum_choose_omegaSet_le hQ_pr (sum_inv_primeUnion_le hP) a b m
  have hbinom_pos : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmarkov : (((Finset.Icc a b).filter fun n => 2 * μ < (omegaP P n : ℝ)).card : ℝ) *
      (Nat.choose (2 * m) m : ℝ) ≤
      ∑ n ∈ Finset.Icc a b, ((Nat.choose (omegaP P n) m : ℕ) : ℝ) := by
    calc _ = ∑ _n ∈ (Finset.Icc a b).filter fun n => 2 * μ < (omegaP P n : ℝ),
            (Nat.choose (2 * m) m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (Finset.Icc a b).filter fun n => 2 * μ < (omegaP P n : ℝ),
            ((Nat.choose (omegaP P n) m : ℕ) : ℝ) :=
          Finset.sum_le_sum fun n hn => by
            have h2m_le : 2 * m ≤ omegaP P n := by
              have : (2 * m : ℝ) < (omegaP P n : ℝ) := by
                linarith [(Finset.mem_filter.mp hn).2]
              exact_mod_cast this.le
            exact_mod_cast Nat.choose_le_choose m h2m_le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)
  have hdiv : (((Finset.Icc a b).filter fun n => 2 * μ < (omegaP P n : ℝ)).card : ℝ) ≤
      (μ ^ m / ((m.factorial : ℝ) * (Nat.choose (2 * m) m : ℝ))) * ((Finset.Icc a b).card : ℝ) +
      (H : ℝ) ^ m / (Nat.choose (2 * m) m : ℝ) := by
    have hcomb := hmarkov.trans hmom
    rw [← le_div_iff₀ hbinom_pos] at hcomb
    exact hcomb.trans_eq (by ring)
  have hfac_id : (m.factorial : ℝ) * (Nat.choose (2 * m) m : ℝ) =
      ((2 * m).factorial : ℝ) / (m.factorial : ℝ) := by
    have hnat : (2 * m).factorial = m.factorial * m.factorial * Nat.choose (2 * m) m := by
      have h1 := Nat.add_choose_mul_factorial_mul_factorial m m
      rw [show m + m = 2 * m by omega] at h1; linarith
    have hcast : ((2 * m).factorial : ℝ) =
        (m.factorial : ℝ) * (m.factorial : ℝ) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hnat
    have hne : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
    field_simp [hne]; linarith
  have hmain_coeff : μ ^ m / ((m.factorial : ℝ) * (Nat.choose (2 * m) m : ℝ)) ≤
      4 * Real.exp (-μ / 3) := by
    rw [hfac_id, div_div_eq_mul_div]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hμ_pow : μ ^ m ≤ Real.exp 1 * (m : ℝ) ^ m := by
      have h1 : μ ≤ (m : ℝ) * (1 + 1 / (m : ℝ)) := by
        have : (m : ℝ) * (1 + 1 / (m : ℝ)) = (m : ℝ) + 1 := by field_simp
        linarith
      calc μ ^ m ≤ ((m : ℝ) * (1 + 1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by linarith) h1 m
        _ = (m : ℝ) ^ m * (1 + 1 / (m : ℝ)) ^ m := mul_pow _ _ _
        _ ≤ (m : ℝ) ^ m * Real.exp 1 := mul_le_mul_of_nonneg_left
            (calc (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / (m : ℝ)) ^ m :=
                    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m
              _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
              _ = Real.exp 1 := by congr 1; field_simp) (by positivity)
        _ = Real.exp 1 * (m : ℝ) ^ m := mul_comm _ _
    have hexp_shift : Real.exp (-(m : ℝ) / 3) ≤ Real.exp (1 / 3) * Real.exp (-μ / 3) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h1 : Real.exp (1 + 1 / 3 : ℝ) ^ 3 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have he43 : Real.exp 1 * Real.exp (1 / 3 : ℝ) ≤ 4 := by
      rw [← Real.exp_add]
      have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he4 : Real.exp 4 < (4 : ℝ) ^ 3 := by
        rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
        exact lt_trans (pow_lt_pow_left₀ he_lt (Real.exp_pos _).le (by norm_num)) (by norm_num)
      by_contra hgt; push Not at hgt
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hgt.le 3; linarith
    have hnum : μ ^ m * (m.factorial : ℝ) ≤ (Real.exp 1 * (m : ℝ) ^ m) * (m.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right hμ_pow (Nat.cast_nonneg _)
    calc μ ^ m * (m.factorial : ℝ) / ((2 * m).factorial : ℝ)
        ≤ (Real.exp 1 * (m : ℝ) ^ m) * (m.factorial : ℝ) / ((2 * m).factorial : ℝ) :=
          div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      _ = Real.exp 1 * ((m : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m).factorial : ℝ)) := by ring
      _ ≤ Real.exp 1 * Real.exp (-(m : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left (central_falling_ratio_le_exp_neg_third m hm20) (Real.exp_pos _).le
      _ ≤ Real.exp 1 * (Real.exp (1 / 3) * Real.exp (-μ / 3)) :=
          mul_le_mul_of_nonneg_left hexp_shift (Real.exp_pos _).le
      _ = (Real.exp 1 * Real.exp (1 / 3)) * Real.exp (-μ / 3) := by ring
      _ ≤ 4 * Real.exp (-μ / 3) := mul_le_mul_of_nonneg_right he43 (Real.exp_pos _).le
  have hrem_le : (H : ℝ) ^ m / (Nat.choose (2 * m) m : ℝ) ≤
      Real.exp (-μ / 3) * ((Finset.Icc a b).card : ℝ) := by
    have hch1 : (1 : ℝ) ≤ (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
    have hX_pos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le (by positivity) (pilatte_X_pos hε hε_le hH)
    have hX1 : (1 : ℝ) ≤ Real.log (H : ℝ) := by linarith [pilatte_X_pos hε hε_le hH]
    have hμ_le_rpow : μ ≤ (Real.log (H : ℝ)) ^ ε₁ := by
      calc μ ≤ (Real.log (H : ℝ)) ^ (ε₁ / 2) * (Real.log (H : ℝ)) ^ (ε₁ / 2) :=
            mul_le_mul (pilatte_J'_le_rpow hε hε_le hH hJ (pilatte_J'_le_J hidx)) hV.2.2
              (by linarith [hV.1]) (by positivity)
        _ = (Real.log (H : ℝ)) ^ ε₁ := by rw [← Real.rpow_add hX_pos]; ring_nf
    have h2m1_le : ((2 * m + 1 : ℕ) : ℝ) ≤ (Real.log (H : ℝ)) ^ (101 / 100 : ℝ) := by
      have hrpow_le : (Real.log (H : ℝ)) ^ ε₁ ≤ (Real.log (H : ℝ)) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have h10 : (10 : ℝ) ≤ (Real.log (H : ℝ)) ^ (91 / 100 : ℝ) :=
        le_trans (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 20)
          (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num))
      have hprod : (3 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ) ≤ (Real.log (H : ℝ)) ^ (101 / 100 : ℝ) := by
        calc (3 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)
            ≤ (Real.log (H : ℝ)) ^ (91 / 100 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (Real.log (H : ℝ)) ^ (101 / 100 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      push_cast; linarith
    have hexp_le_H : Real.exp (μ / 3) ≤ (H : ℝ) ^ (m + 1) := by
      have hH_ge_e : Real.exp 1 ≤ (H : ℝ) := by
        have hH16 : (16 : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast pilatte_H_ge16 hε (by linarith) (pilatte_H_ge_200 hε hε_le hH)
        linarith [Real.exp_one_lt_d9]
      calc Real.exp (μ / 3) ≤ Real.exp ((m + 1 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by push_cast; linarith)
        _ = Real.exp 1 ^ (m + 1) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ (H : ℝ) ^ (m + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hH_ge_e (m + 1)
    have hprod_le_N : (H : ℝ) ^ m * Real.exp (μ / 3) ≤ ((Finset.Icc a b).card : ℝ) := by
      calc (H : ℝ) ^ m * Real.exp (μ / 3) ≤ (H : ℝ) ^ m * (H : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hexp_le_H (by positivity)
        _ = (H : ℝ) ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ ((Finset.Icc a b).card : ℝ) := pilatte_H_pow_le_N hε hε_le hH hN h2m1_le
    refine (div_le_self (by positivity) hch1).trans ?_
    rw [show -μ / 3 = -(μ / 3) by ring, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    exact hprod_le_N
  have h1 := mul_le_mul_of_nonneg_right hmain_coeff (Nat.cast_nonneg (Finset.Icc a b).card)
  have hfilt : ((Finset.Icc a b).filter fun n => 2 * (J' : ℝ) * V₀ < (omegaP P n : ℝ)) =
      ((Finset.Icc a b).filter fun n => 2 * μ < (omegaP P n : ℝ)) := by
    ext n; simp only [Finset.mem_filter, μ]; ring_nf
  rw [hfilt]
  linarith

/-- Elementary falling-factorial domination: `ω^r ≤ (2r)^r + 2^r * r! * Nat.choose ω r`. -/
lemma pow_le_two_mul_pow_add_falling (ω r : ℕ) :
    (ω : ℝ) ^ r ≤ ((2 * r : ℕ) : ℝ) ^ r + (2 : ℝ) ^ r * (r.factorial : ℝ) * (Nat.choose ω r : ℝ) := by
  by_cases h : ω ≤ 2 * r
  · have h1 : (ω : ℝ) ^ r ≤ ((2 * r : ℕ) : ℝ) ^ r := by exact_mod_cast Nat.pow_le_pow_left h r
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ r * (r.factorial : ℝ) * (Nat.choose ω r : ℝ) := by positivity
    linarith
  · push Not at h
    have hdesc : ω ^ r ≤ 2 ^ r * Nat.descFactorial ω r := by
      have haux : ∀ k : ℕ, k ≤ r → ω ^ k ≤ 2 ^ k * Nat.descFactorial ω k := fun k hk => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ, Nat.descFactorial_succ]
          calc ω ^ k * ω ≤ (2 ^ k * Nat.descFactorial ω k) * (2 * (ω - k)) :=
                Nat.mul_le_mul (ih (by omega)) (by omega)
            _ = 2 ^ k * 2 * ((ω - k) * Nat.descFactorial ω k) := by ring
      exact haux r le_rfl
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    have hcast : (ω : ℝ) ^ r ≤ (2 : ℝ) ^ r * ((r.factorial : ℝ) * (Nat.choose ω r : ℝ)) := by
      exact_mod_cast hdesc
    have hnn : (0 : ℝ) ≤ ((2 * r : ℕ) : ℝ) ^ r := by positivity
    linarith

/-- **Norton Prime-Factor Moment Bound on Arbitrary Intervals (`TT25` p. 26 / `Pilatte` §3.2):**
`∑_{n ∈ I} ((ω_P(n) / V₀ + J') / J') ^ (2 * J') ≤ exp(5 * J') * N`. -/
theorem norton_omegaP_moment_bound {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    let V₀ : ℝ := pilatteVMax ε₁ H J
    ∑ n ∈ Finset.Icc a b, (((omegaP P n : ℝ) / V₀ + (J' : ℝ)) / (J' : ℝ)) ^ (2 * J') ≤
      Real.exp (5 * (J' : ℝ)) * ((Finset.Icc a b).card : ℝ) := by
  dsimp only
  set P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
  set V₀ : ℝ := pilatteVMax ε₁ H J
  set r : ℕ := 2 * J'
  set μ : ℝ := (J' : ℝ) * V₀
  have hV := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV_pos : 0 < V₀ := by linarith [hV.1]
  have hJ'_pos : (0 : ℝ) < (J' : ℝ) := by positivity
  have hμ_pos : 0 < μ := by positivity
  have hP := pilatte_subselection_primeFamily hε (by linarith) (pilatte_H_ge_200 hε hε_le hH)
    hJ0 hJ idx hidx
  have hQ_pr : ∀ p ∈ primeUnion P, p.Prime ∧ p ≤ H := fun p hp => by
    obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp
    have h1 := hP.1 k p hpk
    exact ⟨h1.1, Nat.le_of_lt (by exact_mod_cast h1.2.2)⟩
  have hmom := sum_choose_omegaSet_le hQ_pr (sum_inv_primeUnion_le hP) a b r
  have hpt : ∀ n : ℤ,
      (((omegaP P n : ℝ) / V₀ + (J' : ℝ)) / (J' : ℝ)) ^ r ≤
        (2 : ℝ) ^ r * (1 + ((omegaP P n : ℝ) / μ) ^ r) := fun n => by
    have hrew : ((omegaP P n : ℝ) / V₀ + (J' : ℝ)) / (J' : ℝ) = (omegaP P n : ℝ) / μ + 1 := by
      dsimp only [μ]; field_simp
    rw [hrew]; set t := (omegaP P n : ℝ) / μ
    have ht : 0 ≤ t := by positivity
    have hmax : t + 1 ≤ 2 * max t 1 := by
      rcases le_total t 1 with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
    calc (t + 1) ^ r ≤ (2 * max t 1) ^ r := pow_le_pow_left₀ (by linarith) hmax r
      _ = (2 : ℝ) ^ r * (max t 1) ^ r := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ r * (1 + t ^ r) := mul_le_mul_of_nonneg_left (by
          rcases le_total t 1 with h | h
          · rw [max_eq_right h, one_pow]; linarith [pow_nonneg ht r]
          · rw [max_eq_left h]; linarith) (by positivity)
  have hsum_pow : ∑ n ∈ Finset.Icc a b, ((omegaP P n : ℝ) / μ) ^ r ≤
      (4 : ℝ) ^ r * ((Finset.Icc a b).card : ℝ) + (2 : ℝ) ^ r * ((Finset.Icc a b).card : ℝ) +
        (2 : ℝ) ^ r * (r.factorial : ℝ) * (H : ℝ) ^ r / μ ^ r := by
    rw [show (∑ n ∈ Finset.Icc a b, ((omegaP P n : ℝ) / μ) ^ r) =
        (∑ n ∈ Finset.Icc a b, (omegaP P n : ℝ) ^ r) / μ ^ r by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n _ => div_pow _ _ _]
    have h2 : ∑ n ∈ Finset.Icc a b, (omegaP P n : ℝ) ^ r ≤
        ((2 * r : ℕ) : ℝ) ^ r * ((Finset.Icc a b).card : ℝ) +
          (2 : ℝ) ^ r * (r.factorial : ℝ) *
            ((μ ^ r / (r.factorial : ℝ)) * ((Finset.Icc a b).card : ℝ) + (H : ℝ) ^ r) := by
      calc _ ≤ ∑ n ∈ Finset.Icc a b, (((2 * r : ℕ) : ℝ) ^ r +
              (2 : ℝ) ^ r * (r.factorial : ℝ) * (Nat.choose (omegaP P n) r : ℝ)) :=
            Finset.sum_le_sum fun n _ => pow_le_two_mul_pow_add_falling (omegaP P n) r
        _ = ((2 * r : ℕ) : ℝ) ^ r * ((Finset.Icc a b).card : ℝ) +
              (2 : ℝ) ^ r * (r.factorial : ℝ) *
                ∑ n ∈ Finset.Icc a b, (Nat.choose (omegaP P n) r : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              mul_comm ((Finset.Icc a b).card : ℝ), ← Finset.mul_sum]
        _ ≤ _ := by
            have hmom' : ∑ n ∈ Finset.Icc a b, ((Nat.choose (omegaP P n) r : ℕ) : ℝ) ≤
                μ ^ r / (r.factorial : ℝ) * ((Finset.Icc a b).card : ℝ) + (H : ℝ) ^ r := hmom
            gcongr
    have hdiv_le : (∑ n ∈ Finset.Icc a b, (omegaP P n : ℝ) ^ r) / μ ^ r ≤
        (((2 * r : ℕ) : ℝ) / μ) ^ r * ((Finset.Icc a b).card : ℝ) +
          (2 : ℝ) ^ r * ((Finset.Icc a b).card : ℝ) +
          (2 : ℝ) ^ r * (r.factorial : ℝ) * (H : ℝ) ^ r / μ ^ r := by
      refine (div_le_div_of_nonneg_right h2 (by positivity)).trans_eq ?_
      have hrf : (r.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos r)).ne'
      have hμr : μ ^ r ≠ 0 := (pow_pos hμ_pos r).ne'
      rw [div_pow]; field_simp [hrf, hμr]; ring
    have h4r : (((2 * r : ℕ) : ℝ) / μ) ^ r ≤ (4 : ℝ) ^ r := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ hμ_pos]; dsimp only [r, μ]; push_cast; nlinarith [hV.1]
    nlinarith [mul_le_mul_of_nonneg_right h4r (Nat.cast_nonneg (Finset.Icc a b).card)]
  have hrem_le_N : (2 : ℝ) ^ r * (r.factorial : ℝ) * (H : ℝ) ^ r / μ ^ r ≤
      ((Finset.Icc a b).card : ℝ) := by
    have hμ1 : (1 : ℝ) ≤ μ ^ r := one_le_pow₀ (by nlinarith [hV.1, show (1 : ℝ) ≤ (J' : ℝ) by exact_mod_cast hJ'0])
    have hfac_le : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    have hX_pos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le (by positivity) (pilatte_X_pos hε hε_le hH)
    have hX1 : (1 : ℝ) ≤ Real.log (H : ℝ) := by linarith [pilatte_X_pos hε hε_le hH]
    have hJ'_r := pilatte_J'_le_rpow hε hε_le hH hJ (pilatte_J'_le_J hidx)
    have h2r_le_H : (2 : ℝ) * (r : ℝ) ≤ (H : ℝ) := by
      have hJ'_le_X : (J' : ℝ) ≤ Real.log (H : ℝ) :=
        hJ'_r.trans (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : ε₁ / 2 ≤ 1))
      have hH_ge : (Real.log (H : ℝ)) ^ 2 ≤ (H : ℝ) := by
        have h1 := sq_le_exp_of_ge_nine (by linarith [pilatte_X_pos hε hε_le hH] : 9 ≤ Real.log (H : ℝ))
        rwa [Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hH)] at h1
      have hXbig := pilatte_X_pos hε hε_le hH
      dsimp only [r]; push_cast; nlinarith
    have h2r_H : (2 : ℝ) ^ r * (r.factorial : ℝ) * (H : ℝ) ^ r ≤ (H : ℝ) ^ (2 * r) := by
      calc (2 : ℝ) ^ r * (r.factorial : ℝ) * (H : ℝ) ^ r
          ≤ (2 : ℝ) ^ r * (r : ℝ) ^ r * (H : ℝ) ^ r := by gcongr
        _ = ((2 : ℝ) * (r : ℝ)) ^ r * (H : ℝ) ^ r := by rw [mul_pow]
        _ ≤ (H : ℝ) ^ r * (H : ℝ) ^ r := by gcongr
        _ = (H : ℝ) ^ (2 * r) := by rw [← pow_add]; congr 1; omega
    have h2r_exp : ((2 * r : ℕ) : ℝ) ≤ (Real.log (H : ℝ)) ^ (101 / 100 : ℝ) := by
      have h4 : (4 : ℝ) ≤ (Real.log (H : ℝ)) ^ (1 / 2 : ℝ) :=
        le_trans (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ 20)
          (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num))
      calc ((2 * r : ℕ) : ℝ) = 4 * (J' : ℝ) := by dsimp only [r]; push_cast; ring
        _ ≤ (Real.log (H : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (H : ℝ)) ^ (ε₁ / 2) :=
            mul_le_mul h4 hJ'_r (by positivity) (by positivity)
        _ = (Real.log (H : ℝ)) ^ (1 / 2 + ε₁ / 2) := (Real.rpow_add hX_pos _ _).symm
        _ ≤ (Real.log (H : ℝ)) ^ (101 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    exact (div_le_self (by positivity) hμ1).trans (h2r_H.trans (pilatte_H_pow_le_N hε hε_le hH hN h2r_exp))
  have hfinal_sum : ∑ n ∈ Finset.Icc a b, (((omegaP P n : ℝ) / V₀ + (J' : ℝ)) / (J' : ℝ)) ^ r ≤
      (2 : ℝ) ^ r * (1 + (4 : ℝ) ^ r + (2 : ℝ) ^ r + 1) * ((Finset.Icc a b).card : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.Icc a b, (2 : ℝ) ^ r * (1 + ((omegaP P n : ℝ) / μ) ^ r) :=
          Finset.sum_le_sum fun n _ => hpt n
      _ = (2 : ℝ) ^ r * (((Finset.Icc a b).card : ℝ) +
            ∑ n ∈ Finset.Icc a b, ((omegaP P n : ℝ) / μ) ^ r) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (2 : ℝ) ^ r * (((Finset.Icc a b).card : ℝ) +
            ((4 : ℝ) ^ r * ((Finset.Icc a b).card : ℝ) + (2 : ℝ) ^ r * ((Finset.Icc a b).card : ℝ) +
              ((Finset.Icc a b).card : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hcoeff_le : (2 : ℝ) ^ r * (1 + (4 : ℝ) ^ r + (2 : ℝ) ^ r + 1) ≤ Real.exp (5 * (J' : ℝ)) := by
    have h1 : (2 : ℝ) ^ r = (4 : ℝ) ^ J' := by dsimp only [r]; rw [pow_mul]; norm_num
    have h2 : (4 : ℝ) ^ r = (16 : ℝ) ^ J' := by dsimp only [r]; rw [pow_mul]; norm_num
    have h16_1 : (1 : ℝ) ≤ (16 : ℝ) ^ J' := one_le_pow₀ (by norm_num)
    have h4_16 : (4 : ℝ) ^ J' ≤ (16 : ℝ) ^ J' := pow_le_pow_left₀ (by norm_num) (by norm_num) J'
    have he5 : (128 : ℝ) ≤ Real.exp 5 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 271 / 100)
        (le_trans (by norm_num) Real.exp_one_gt_d9.le) 5
      rw [← Real.exp_nat_mul, mul_one] at hp
      linarith [show (128 : ℝ) ≤ (271 / 100 : ℝ) ^ 5 by norm_num]
    have hfinal : (128 : ℝ) ^ J' ≤ Real.exp (5 * (J' : ℝ)) := by
      rw [show Real.exp (5 * (J' : ℝ)) = Real.exp 5 ^ J' by rw [← Real.exp_nat_mul]; congr 1; ring]
      exact pow_le_pow_left₀ (by norm_num) he5 J'
    by_cases hJ1 : J' = 1
    · subst hJ1; rw [h1, h2]
      exact (show (4 : ℝ) ^ 1 * (1 + (16 : ℝ) ^ 1 + (4 : ℝ) ^ 1 + 1) ≤ (128 : ℝ) ^ 1 by norm_num).trans hfinal
    · have h42 : (4 : ℝ) ≤ (2 : ℝ) ^ J' := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ J' := pow_le_pow_right₀ (by norm_num) (by omega)
      have hbound : (2 : ℝ) ^ r * (1 + (4 : ℝ) ^ r + (2 : ℝ) ^ r + 1) ≤ (128 : ℝ) ^ J' := by
        rw [h1, h2]
        calc (4 : ℝ) ^ J' * (1 + (16 : ℝ) ^ J' + (4 : ℝ) ^ J' + 1)
            ≤ (4 : ℝ) ^ J' * (4 * (16 : ℝ) ^ J') := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) J']
          _ = 4 * ((4 : ℝ) ^ J' * (16 : ℝ) ^ J') := by ring
          _ = 4 * (64 : ℝ) ^ J' := by rw [← mul_pow]; norm_num
          _ ≤ (2 : ℝ) ^ J' * (64 : ℝ) ^ J' := mul_le_mul_of_nonneg_right h42 (by positivity)
          _ = (128 : ℝ) ^ J' := by rw [← mul_pow]; norm_num
      exact hbound.trans hfinal
  exact hfinal_sum.trans (mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg _))

/-- Concrete non-vacuity witness for `sum_choose_omegaSet_le` on `Q = {2, 3}`, `I = [1, 12]`, `m = 1`. -/
example :
    ∑ n ∈ Finset.Icc (1 : ℤ) 12, ((Nat.choose (omegaSet ({2, 3} : Finset ℕ) n) 1 : ℕ) : ℝ) ≤
      ((5 / 6 : ℝ) ^ 1 / ((Nat.factorial 1 : ℕ) : ℝ)) * ((Finset.Icc (1 : ℤ) 12).card : ℝ) +
        ((3 : ℕ) : ℝ) ^ 1 := by
  refine sum_choose_omegaSet_le (H := 3) ?_ ?_ 1 12 1
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · simp; norm_num

end

end BallotBessel.PilatteDecoupling
