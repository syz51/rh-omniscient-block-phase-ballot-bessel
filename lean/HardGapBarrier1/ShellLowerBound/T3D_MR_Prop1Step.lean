/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Chain

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Step Assembly Helpers)

Clean modular assembly helpers separating the partition, Ramaré split, and step-`j` decay
algebra from the top-level parameter orchestration in `T3D_MR_Prop1.lean`:
1. `norm_add_four_sq_le`: `‖a + b + c + d‖² ≤ 4 (‖a‖² + ‖b‖² + ‖c‖² + ‖d‖²)`.
2. `finset_partition_first`: disjoint partition of `𝒯` by first index `j < N` where `Good j t` holds.
3. `muChiPoly_ramare_split_le`: unified `S_good + S_bad + S_many + Ramaré` mean-square bound for
   any interval `[P, Q]`.
4. `step_decay_of_exp_dom`: turns the `small_next_interval_l2_bound` RHS into `≤ ε_j` under
   elementary exponential domination.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- Elementary Cauchy–Schwarz bound for a sum of four complex numbers. -/
lemma norm_add_four_sq_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- Disjoint partition of `𝒯` by the first index `j < N` satisfying `Good j t`, plus residual `𝒰`. -/
lemma finset_partition_first {α : Type*} (𝒯 : Finset α) (N : ℕ) (Good : ℕ → α → Prop) (f : α → ℝ) :
    ∑ t ∈ 𝒯, f t =
      (∑ j ∈ Finset.range N, ∑ t ∈ 𝒯.filter (fun t => Good j t ∧ ∀ i < j, ¬ Good i t), f t) +
        ∑ t ∈ 𝒯.filter (fun t => ∀ i < N, ¬ Good i t), f t := by
  induction N with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      congr 1; ext t; simp
  | succ k ih =>
      rw [ih, Finset.sum_range_succ, add_assoc]
      congr 1
      have hsplit := (Finset.sum_filter_add_sum_filter_not
        (𝒯.filter (fun t => ∀ i < k, ¬ Good i t)) (Good k) f).symm
      rw [hsplit]
      congr 1
      · congr 1; ext t; simp only [Finset.mem_filter]; tauto
      · congr 1; ext t; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨ht, hprev⟩, hnot⟩
          refine ⟨ht, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hprev i hlt
          · exact hnot
        · rintro ⟨ht, hall⟩
          exact ⟨⟨ht, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩, hall k (Nat.lt_succ_self k)⟩

/-- Unified Ramaré + `S_bad` + `S_many` mean-square split of `muChiPoly χ X` on any `1`-separated
subset `𝒯' ⊆ [-T, T]` and any interval `[P, Q]` with `4 ≤ P ≤ Q`, `Q^3 ≤ X`, `log(log Q / log P) ≥ 60`. -/
theorem muChiPoly_ramare_split_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {C_sub C₁₂ : ℝ} (hC_sub_pos : 0 < C_sub)
    (hsub_mv : ∀ (X T : ℝ), 16 ≤ X → 0 ≤ T → ∀ (A : Finset ℕ), A ⊆ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ →
      ∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) → (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ 𝒯, ‖muChiSubPoly χ A t‖ ^ 2 ≤ C_sub * ((T + 1) / X + 2) * ((A.card : ℝ) / X))
    (hram_mv : ∀ (P Q D Δ : ℕ) (X T : ℝ), 2 ≤ P → P ≤ Q → 1 ≤ D → 1 ≤ Δ → 16 ≤ X → (Q : ℝ) ≤ X / 4 → 0 ≤ T →
      ∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) → (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ 𝒯, ‖muChiSubPoly χ ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => 1 ≤ omegaIcc P Q n ∧ omegaIcc P Q n ≤ D)) t -
        ∑ r ∈ Finset.range (bucketCount P Q Δ), primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 ≤
        C₁₂ * ((T + 1) / X + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ)))
    {P Q D Δ : ℕ} {X T : ℝ}
    (hP : 4 ≤ P) (hPQ : P ≤ Q) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hX : 16 ≤ X)
    (hQ3 : (Q : ℝ) ^ 3 ≤ X) (hlog_ge : 60 ≤ Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)))
    (hT : 0 ≤ T) {𝒯' : Finset ℝ}
    (h𝒯'_bd : ∀ t ∈ 𝒯', |t| ≤ T) (h𝒯'_sep : ∀ t₁ ∈ 𝒯', ∀ t₂ ∈ 𝒯', t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    ∑ t ∈ 𝒯', ‖muChiPoly χ X t‖ ^ 2 ≤
      4 * (∑ t ∈ 𝒯', ‖∑ r ∈ Finset.range (bucketCount P Q Δ),
            primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2) +
      4 * (C₁₂ * ((T + 1) / X + 1) * (1 / (P : ℝ) + 1 / (Δ : ℝ))) +
      4 * (C_sub * ((T + 1) / X + 2) * (4 / (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45))) +
      4 * (C_sub * ((T + 1) / X + 2) *
        (2 * (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45) ^ D / (D.factorial : ℝ))) := by
  have hX_pos : 0 < X := by linarith
  have hQX : (Q : ℝ) ≤ X / 4 := by
    have hQ4 : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (le_trans hP hPQ)
    nlinarith [sq_nonneg ((Q : ℝ) - 4)]
  set I_X := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  set S_zero := I_X.filter (fun n => omegaIcc P Q n = 0)
  set S_good := I_X.filter (fun n => 1 ≤ omegaIcc P Q n ∧ omegaIcc P Q n ≤ D)
  set S_many := I_X.filter (fun n => D < omegaIcc P Q n)
  have hdecomp : ∀ t : ℝ, muChiPoly χ X t =
      (∑ r ∈ Finset.range (bucketCount P Q Δ), primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t) +
      (muChiSubPoly χ S_good t -
        ∑ r ∈ Finset.range (bucketCount P Q Δ), primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t) +
      muChiSubPoly χ S_zero t + muChiSubPoly χ S_many t := fun t => by
    have hpart : muChiPoly χ X t = muChiSubPoly χ S_good t + muChiSubPoly χ S_zero t + muChiSubPoly χ S_many t := by
      unfold muChiPoly muChiSubPoly
      have hd1 : Disjoint S_good S_zero := Finset.disjoint_left.mpr fun n h1 h2 => by
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
      have hd2 : Disjoint (S_good ∪ S_zero) S_many := Finset.disjoint_left.mpr fun n h1 h2 => by
        have h3 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with ha | hb
        · have := (Finset.mem_filter.mp ha).2.2; omega
        · have := (Finset.mem_filter.mp hb).2; omega
      have hun : S_good ∪ S_zero ∪ S_many = I_X := by
        ext n; simp only [S_good, S_zero, S_many, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases h0 : omegaIcc P Q n = 0
          · exact Or.inl (Or.inr ⟨h, h0⟩)
          · by_cases hle : omegaIcc P Q n ≤ D
            · exact Or.inl (Or.inl ⟨h, by omega, hle⟩)
            · exact Or.inr ⟨h, by omega⟩
      change ∑ n ∈ I_X, ((ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) = _
      rw [← hun, Finset.sum_union hd2, Finset.sum_union hd1]
    rw [hpart]; ring
  have hpt : ∀ t ∈ 𝒯', ‖muChiPoly χ X t‖ ^ 2 ≤
      4 * (‖∑ r ∈ Finset.range (bucketCount P Q Δ),
            primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 +
          ‖muChiSubPoly χ S_good t -
            ∑ r ∈ Finset.range (bucketCount P Q Δ),
              primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 +
          ‖muChiSubPoly χ S_zero t‖ ^ 2 + ‖muChiSubPoly χ S_many t‖ ^ 2) := fun t _ => by
    rw [hdecomp t]; exact norm_add_four_sq_le _ _ _ _
  have h1 := hram_mv P Q D Δ X T (by omega) hPQ hD hΔ hX hQX hT 𝒯' h𝒯'_bd h𝒯'_sep
  have h2_raw := hsub_mv X T hX hT S_zero (Finset.filter_subset _ _) 𝒯' h𝒯'_bd h𝒯'_sep
  have h2_card : (S_zero.card : ℝ) / X ≤ 4 / (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45) := by
    have hc := card_no_prime_in_Icc_le hP hPQ hX hQ3 hlog_ge
    rw [div_le_iff₀ hX_pos]; linarith [show 4 / (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45) * X =
      4 * X / (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45) by ring]
  have h2 : ∑ t ∈ 𝒯', ‖muChiSubPoly χ S_zero t‖ ^ 2 ≤
      C_sub * ((T + 1) / X + 2) * (4 / (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45)) :=
    h2_raw.trans (mul_le_mul_of_nonneg_left h2_card (by positivity))
  have h3_raw := hsub_mv X T hX hT S_many (Finset.filter_subset _ _) 𝒯' h𝒯'_bd h𝒯'_sep
  have h3_card : (S_many.card : ℝ) / X ≤
      2 * (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45) ^ D / (D.factorial : ℝ) := by
    have hc := card_many_primes_in_Icc_le (P := P) (Q := Q) (D := D) (X := X) (by omega) (by linarith) hD
    have hm := sum_primes_inv_Icc_le hP hPQ
    have hfac_pos : (0 : ℝ) < (D.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos D)
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hm D
    have h4 : (S_many.card : ℝ) * (D.factorial : ℝ) ≤
        2 * X * (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45) ^ D :=
      hc.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    rw [div_le_div_iff₀ hX_pos hfac_pos]; linarith
  have h3 : ∑ t ∈ 𝒯', ‖muChiSubPoly χ S_many t‖ ^ 2 ≤
      C_sub * ((T + 1) / X + 2) *
        (2 * (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45) ^ D / (D.factorial : ℝ)) :=
    h3_raw.trans (mul_le_mul_of_nonneg_left h3_card (by positivity))
  calc ∑ t ∈ 𝒯', ‖muChiPoly χ X t‖ ^ 2
      ≤ ∑ t ∈ 𝒯', 4 * (‖∑ r ∈ Finset.range (bucketCount P Q Δ),
            primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 +
          ‖muChiSubPoly χ S_good t -
            ∑ r ∈ Finset.range (bucketCount P Q Δ),
              primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2 +
          ‖muChiSubPoly χ S_zero t‖ ^ 2 + ‖muChiSubPoly χ S_many t‖ ^ 2) := Finset.sum_le_sum hpt
    _ = 4 * (∑ t ∈ 𝒯', ‖∑ r ∈ Finset.range (bucketCount P Q Δ),
            primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2) +
        4 * (∑ t ∈ 𝒯', ‖muChiSubPoly χ S_good t -
            ∑ r ∈ Finset.range (bucketCount P Q Δ),
              primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t‖ ^ 2) +
        4 * (∑ t ∈ 𝒯', ‖muChiSubPoly χ S_zero t‖ ^ 2) +
        4 * (∑ t ∈ 𝒯', ‖muChiSubPoly χ S_many t‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    _ ≤ _ := by linarith

private lemma step_decay_bucket_le {P Q Δ : ℕ} {v : ℝ}
    (hP1 : 1 ≤ (P : ℝ)) (hQpos : 0 < (Q : ℝ)) (hQv : (Q : ℝ) ≤ Real.exp v)
    (hΔ : 1 ≤ Δ) (hv : 10 ≤ v) :
    (bucketCount P Q Δ : ℝ) ≤ 2 * (Δ : ℝ) * v := by
  unfold bucketCount
  have hlogQ : Real.log ((Q : ℝ) / (P : ℝ)) ≤ v := by
    calc Real.log ((Q : ℝ) / (P : ℝ)) ≤ Real.log (Q : ℝ) :=
          Real.log_le_log (div_pos hQpos (by linarith)) (div_le_self hQpos.le hP1)
      _ ≤ Real.log (Real.exp v) := Real.log_le_log hQpos hQv
      _ = v := Real.log_exp v
  have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hceil : (⌈(Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ))⌉₊ : ℝ) ≤ (Δ : ℝ) * v + 1 := by
    by_cases hneg : (Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ)) ≤ 0
    · rw [Nat.ceil_eq_zero.mpr hneg]; simp; nlinarith
    · push Not at hneg
      linarith [(Nat.ceil_lt_add_one hneg.le).le, mul_le_mul_of_nonneg_left hlogQ (by linarith : 0 ≤ (Δ : ℝ))]
  push_cast; nlinarith

private lemma step_decay_pow5_le {u δ_α : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ_α) :
    u ^ 5 ≤ 120 * (4 / δ_α) ^ 5 * Real.exp ((δ_α / 4) * u) := by
  have h5 := pow_le_factorial_mul_exp (show 0 ≤ (δ_α / 4) * u by positivity) 5
  have hfac5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac5, mul_pow] at h5
  have hinv : (4 / δ_α) ^ 5 * (δ_α / 4) ^ 5 = 1 := by rw [← mul_pow]; field_simp [hδ.ne']
  have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (4 / δ_α) ^ 5 by positivity)
  linarith [show (4 / δ_α) ^ 5 * ((δ_α / 4) ^ 5 * u ^ 5) = u ^ 5 by rw [← mul_assoc, hinv, one_mul],
    show (4 / δ_α) ^ 5 * (120 * Real.exp ((δ_α / 4) * u)) = 120 * (4 / δ_α) ^ 5 * Real.exp ((δ_α / 4) * u) by ring]

private lemma step_decay_exp_L_le {Lmax : ℕ} {L_ub : ℝ} (hL2 : 2 ≤ L_ub) (hL : (Lmax : ℝ) ≤ L_ub) :
    Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax ≤ Real.exp (20 * L_ub ^ 2) := by
  have hbase : 6 * (Lmax : ℝ) + 9 ≤ Real.exp (6 * L_ub + 9) := by
    linarith [Real.add_one_le_exp (6 * L_ub + 9)]
  have hpow : (6 * (Lmax : ℝ) + 9) ^ Lmax ≤ Real.exp ((Lmax : ℝ) * (6 * L_ub + 9)) := by
    calc (6 * (Lmax : ℝ) + 9) ^ Lmax ≤ (Real.exp (6 * L_ub + 9)) ^ Lmax := pow_le_pow_left₀ (by positivity) hbase Lmax
      _ = Real.exp ((Lmax : ℝ) * (6 * L_ub + 9)) := (Real.exp_nat_mul _ _).symm
  calc Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax
      ≤ Real.exp (2 * (Lmax : ℝ)) * Real.exp ((Lmax : ℝ) * (6 * L_ub + 9)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (2 * (Lmax : ℝ) + (Lmax : ℝ) * (6 * L_ub + 9)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (20 * L_ub ^ 2) := Real.exp_le_exp.mpr (by nlinarith)

/-- **Step-`j` Exponential Decay Lemma (`step_decay_of_exp_dom`):**
Pure real inequality turning the RHS of `small_next_interval_l2_bound` into `≤ η` whenever
`P_i = ⌊exp u_i⌋₊`, `Q_i = ⌊exp v_i⌋₊`, `2 v₁ ≤ (δ_α / 4) u₂`, and `u₂` dominates the
polynomial/exponential prefactor `F_const + 20 L_ub² + 1 / η`. -/
lemma step_decay_of_exp_dom {P₁ Q₁ P₂ Q₂ Δ₁ Δ₂ : ℕ} {u₁ v₁ u₂ v₂ δ_α C_step η : ℝ}
    (hu₁ : 10 ≤ u₁) (hv₁ : u₁ ≤ v₁) (hu₂ : 10 ≤ u₂) (hv₂ : u₂ ≤ v₂) (huv : v₁ ≤ u₂)
    (hP₁_eq : P₁ = ⌊Real.exp u₁⌋₊) (hQ₁_eq : Q₁ = ⌊Real.exp v₁⌋₊)
    (hP₂_eq : P₂ = ⌊Real.exp u₂⌋₊) (hQ₂_eq : Q₂ = ⌊Real.exp v₂⌋₊)
    (hΔ₁ : 1 ≤ Δ₁) (hΔ₂ : 1 ≤ Δ₂) (hδ_α : 0 < δ_α) (hC : 0 < C_step) (hη : 0 < η)
    (hgap_v : 2 * v₁ ≤ (δ_α / 4) * u₂)
    (hdom : 9600 * C_step * ((Δ₂ : ℝ) ^ 2) * (Δ₁ : ℝ) * (4 * v₂ / u₁ + 2) ^ 2 *
        (v₂ / u₂) ^ 5 * (4 / δ_α) ^ 5 + 20 * (4 * v₂ / u₁ + 2) ^ 2 + 1 / η ≤ (δ_α / 2) * u₂) :
    let Lmax : ℕ := ⌈Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ)⌉₊ + 1
    C_step * ((bucketCount P₂ Q₂ Δ₂ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ₁ : ℝ) *
      ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
      (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) *
      (P₂ : ℝ) ^ (-2 * δ_α) ≤ η := by
  intro Lmax
  have hu₁_pos : 0 < u₁ := by linarith
  have hu₂_pos : 0 < u₂ := by linarith
  have hv₁_pos : 0 < v₁ := by linarith
  have hv₂_pos : 0 < v₂ := by linarith
  have hfloor_ge_half : ∀ u : ℝ, 4 ≤ u → (1 / 2 : ℝ) * Real.exp u ≤ (⌊Real.exp u⌋₊ : ℝ) := fun u hu => by
    have hexp : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hP₁_ge : (1 / 2 : ℝ) * Real.exp u₁ ≤ (P₁ : ℝ) := hP₁_eq ▸ hfloor_ge_half u₁ (by linarith)
  have hP₂_ge : (1 / 2 : ℝ) * Real.exp u₂ ≤ (P₂ : ℝ) := hP₂_eq ▸ hfloor_ge_half u₂ (by linarith)
  have hQ₁_le : (Q₁ : ℝ) ≤ Real.exp v₁ := hQ₁_eq ▸ Nat.floor_le (Real.exp_pos v₁).le
  have hQ₂_le : (Q₂ : ℝ) ≤ Real.exp v₂ := hQ₂_eq ▸ Nat.floor_le (Real.exp_pos v₂).le
  have hP₁_pos : (0 : ℝ) < (P₁ : ℝ) := lt_of_lt_of_le (by positivity) hP₁_ge
  have hP₂_pos : (0 : ℝ) < (P₂ : ℝ) := lt_of_lt_of_le (by positivity) hP₂_ge
  have hQ₁_pos : (0 : ℝ) < (Q₁ : ℝ) := lt_of_lt_of_le (by positivity) (hQ₁_eq ▸ hfloor_ge_half v₁ (by linarith))
  have hQ₂_pos : (0 : ℝ) < (Q₂ : ℝ) := lt_of_lt_of_le (by positivity) (hQ₂_eq ▸ hfloor_ge_half v₂ (by linarith))
  have hlog2 : Real.log (1 / 2 : ℝ) ≥ -1 := by
    rw [one_div, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogP₁ : u₁ / 2 ≤ Real.log (P₁ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hP₁_ge
    rw [Real.log_mul (by norm_num) (Real.exp_pos u₁).ne', Real.log_exp] at h1; linarith
  have hlogP₂ : (3 / 4 : ℝ) * u₂ ≤ Real.log (P₂ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hP₂_ge
    rw [Real.log_mul (by norm_num) (Real.exp_pos u₂).ne', Real.log_exp] at h1; linarith
  have hlog3Q₂ : Real.log (3 * (Q₂ : ℝ)) ≤ 2 * v₂ := by
    calc Real.log (3 * (Q₂ : ℝ)) ≤ Real.log (3 * Real.exp v₂) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 3 + v₂ := by rw [Real.log_mul (by norm_num) (Real.exp_pos v₂).ne', Real.log_exp]
      _ ≤ 2 * v₂ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlog6Q₁ : Real.log (6 * (Q₁ : ℝ)) ≤ 2 * v₂ := by
    calc Real.log (6 * (Q₁ : ℝ)) ≤ Real.log (6 * Real.exp v₁) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 6 + v₁ := by rw [Real.log_mul (by norm_num) (Real.exp_pos v₁).ne', Real.log_exp]
      _ ≤ 2 * v₂ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
  set L_ub : ℝ := 4 * v₂ / u₁ + 2
  have hL_ub_ge2 : 2 ≤ L_ub := by dsimp only [L_ub]; linarith [show 0 ≤ 4 * v₂ / u₁ by positivity]
  have hLmax_le : (Lmax : ℝ) ≤ L_ub := by
    have hrat : Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ) ≤ 4 * v₂ / u₁ := by
      have h1 : Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ) ≤ (2 * v₂) / (u₁ / 2) :=
        div_le_div₀ (by positivity) hlog3Q₂ (by linarith) hlogP₁
      linarith [show (2 * v₂) / (u₁ / 2) = 4 * v₂ / u₁ by ring]
    have hQ₂_ge1 : (1 : ℝ) ≤ (Q₂ : ℝ) := by linarith [hQ₂_eq ▸ hfloor_ge_half v₂ (by linarith), Real.add_one_le_exp v₂]
    have hnn : 0 ≤ Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ) :=
      div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have hceil : (⌈Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ)⌉₊ : ℝ) ≤ 4 * v₂ / u₁ + 1 := by
      linarith [(Nat.ceil_lt_add_one hnn).le]
    dsimp only [Lmax, L_ub]; push_cast; linarith
  have hR₂_le : (bucketCount P₂ Q₂ Δ₂ : ℝ) ≤ 2 * (Δ₂ : ℝ) * v₂ :=
    step_decay_bucket_le (by linarith [Real.add_one_le_exp u₂]) hQ₂_pos hQ₂_le hΔ₂ (by linarith)
  have hR₁_le : (bucketCount P₁ Q₁ Δ₁ : ℝ) ≤ 2 * (Δ₁ : ℝ) * v₂ :=
    (step_decay_bucket_le (by linarith [Real.add_one_le_exp u₁]) hQ₁_pos hQ₁_le hΔ₁ (by linarith)).trans (by
      have : (0 : ℝ) ≤ (Δ₁ : ℝ) := Nat.cast_nonneg _; nlinarith)
  have hsq_fac : 2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2 ≤ 10 * L_ub ^ 2 * v₂ ^ 2 := by
    have hQ₁_ge1 : (1 : ℝ) ≤ (Q₁ : ℝ) := by linarith only [hQ₁_eq ▸ hfloor_ge_half v₁ (by linarith only [hu₁, hv₁]), Real.add_one_le_exp v₁, hu₁, hv₁]
    have hlog_nn : 0 ≤ Real.log (6 * (Q₁ : ℝ)) := Real.log_nonneg (by linarith only [hQ₁_ge1])
    have h2 : ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2 ≤ (L_ub + 2 * v₂) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hLmax_le, hlog6Q₁]) 2
    nlinarith only [h2, hL_ub_ge2, hu₂, hv₂, sq_nonneg (L_ub - 2), sq_nonneg (v₂ - 10)]
  have hexp_L : Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax ≤ Real.exp (20 * L_ub ^ 2) :=
    step_decay_exp_L_le hL_ub_ge2 hLmax_le
  have hu2_pow5 : u₂ ^ 5 ≤ 120 * (4 / δ_α) ^ 5 * Real.exp ((δ_α / 4) * u₂) :=
    step_decay_pow5_le hu₂_pos.le hδ_α
  have hv2_pow5 : v₂ ^ 5 = (v₂ / u₂) ^ 5 * u₂ ^ 5 := by field_simp [hu₂_pos.ne']
  have hQ1_sq : (Q₁ : ℝ) ^ 2 ≤ Real.exp (2 * v₁) := by
    calc (Q₁ : ℝ) ^ 2 ≤ (Real.exp v₁) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₁_le 2
      _ = Real.exp (2 * v₁) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hP2_neg : (P₂ : ℝ) ^ (-2 * δ_α) ≤ Real.exp (-(3 / 2 : ℝ) * δ_α * u₂) := by
    rw [Real.rpow_def_of_pos hP₂_pos]; exact Real.exp_le_exp.mpr (by nlinarith only [hlogP₂, hδ_α])
  set F_const : ℝ := 9600 * C_step * ((Δ₂ : ℝ) ^ 2) * (Δ₁ : ℝ) * L_ub ^ 2 * (v₂ / u₂) ^ 5 * (4 / δ_α) ^ 5
  have hF_le_exp : F_const ≤ Real.exp F_const := by linarith [Real.add_one_le_exp F_const]
  have hpoly : C_step * ((bucketCount P₂ Q₂ Δ₂ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ₁ : ℝ) *
      (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) ≤ F_const * Real.exp ((δ_α / 4) * u₂) := by
    have hR2sq : (bucketCount P₂ Q₂ Δ₂ : ℝ) ^ 2 ≤ (2 * (Δ₂ : ℝ) * v₂) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hR₂_le 2
    have h1 : C_step * ((bucketCount P₂ Q₂ Δ₂ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ₁ : ℝ) *
          (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) ≤
        C_step * (2 * (Δ₂ : ℝ) * v₂) ^ 2 * (2 * (Δ₁ : ℝ) * v₂) * (10 * L_ub ^ 2 * v₂ ^ 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR2sq hC.le) hR₁_le (Nat.cast_nonneg _) (by positivity))
        hsq_fac (by linarith [sq_nonneg ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ)))]) (by positivity)
    have h2 : C_step * (2 * (Δ₂ : ℝ) * v₂) ^ 2 * (2 * (Δ₁ : ℝ) * v₂) * (10 * L_ub ^ 2 * v₂ ^ 2) =
        80 * C_step * ((Δ₂ : ℝ) ^ 2) * (Δ₁ : ℝ) * L_ub ^ 2 * (v₂ / u₂) ^ 5 * u₂ ^ 5 := by
      have hv5 : 80 * C_step * ((Δ₂ : ℝ) ^ 2) * (Δ₁ : ℝ) * L_ub ^ 2 * v₂ ^ 5 =
          80 * C_step * ((Δ₂ : ℝ) ^ 2) * (Δ₁ : ℝ) * L_ub ^ 2 * (v₂ / u₂) ^ 5 * u₂ ^ 5 := by rw [hv2_pow5]; ring
      linarith [show C_step * (2 * (Δ₂ : ℝ) * v₂) ^ 2 * (2 * (Δ₁ : ℝ) * v₂) * (10 * L_ub ^ 2 * v₂ ^ 2) =
        80 * C_step * ((Δ₂ : ℝ) ^ 2) * (Δ₁ : ℝ) * L_ub ^ 2 * v₂ ^ 5 by ring]
    have h3 : 80 * C_step * ((Δ₂ : ℝ) ^ 2) * (Δ₁ : ℝ) * L_ub ^ 2 * (v₂ / u₂) ^ 5 * u₂ ^ 5 ≤
        80 * C_step * ((Δ₂ : ℝ) ^ 2) * (Δ₁ : ℝ) * L_ub ^ 2 * (v₂ / u₂) ^ 5 *
          (120 * (4 / δ_α) ^ 5 * Real.exp ((δ_α / 4) * u₂)) :=
      mul_le_mul_of_nonneg_left hu2_pow5 (by positivity)
    have h4 : 80 * C_step * ((Δ₂ : ℝ) ^ 2) * (Δ₁ : ℝ) * L_ub ^ 2 * (v₂ / u₂) ^ 5 *
        (120 * (4 / δ_α) ^ 5 * Real.exp ((δ_α / 4) * u₂)) = F_const * Real.exp ((δ_α / 4) * u₂) := by
      dsimp only [F_const]; ring
    linarith only [h1, h2, h3, h4]
  have hsq_nn : 0 ≤ 2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2 := by linarith [sq_nonneg ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ)))]
  have hexp_nn : 0 ≤ Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) Lmax)
  have hP2_nn : 0 ≤ (P₂ : ℝ) ^ (-2 * δ_α) := Real.rpow_nonneg hP₂_pos.le _
  have hpoly_nn : 0 ≤ C_step * ((bucketCount P₂ Q₂ Δ₂ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ₁ : ℝ) *
      (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) (Nat.cast_nonneg _)) hsq_nn
  have hF_nn : 0 ≤ F_const := by dsimp only [F_const]; positivity
  have hdom' : F_const + 20 * L_ub ^ 2 + 1 / η ≤ (δ_α / 2) * u₂ := hdom
  calc C_step * ((bucketCount P₂ Q₂ Δ₂ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ₁ : ℝ) *
        ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
        (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) * (P₂ : ℝ) ^ (-2 * δ_α)
      = (C_step * ((bucketCount P₂ Q₂ Δ₂ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ₁ : ℝ) *
          (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2)) *
          ((Q₁ : ℝ) ^ 2) * (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) * (P₂ : ℝ) ^ (-2 * δ_α) := by ring
    _ ≤ (F_const * Real.exp ((δ_α / 4) * u₂)) * Real.exp (2 * v₁) *
          Real.exp (20 * L_ub ^ 2) * Real.exp (-(3 / 2 : ℝ) * δ_α * u₂) :=
        mul_le_mul (mul_le_mul (mul_le_mul hpoly hQ1_sq (sq_nonneg _) (mul_nonneg hF_nn (Real.exp_pos _).le))
          hexp_L hexp_nn (by positivity)) hP2_neg hP2_nn (by positivity)
    _ ≤ (Real.exp F_const * Real.exp ((δ_α / 4) * u₂)) * Real.exp (2 * v₁) *
          Real.exp (20 * L_ub ^ 2) * Real.exp (-(3 / 2 : ℝ) * δ_α * u₂) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hF_le_exp (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (F_const + (δ_α / 4) * u₂ + 2 * v₁ + 20 * L_ub ^ 2 + (-(3 / 2 : ℝ) * δ_α * u₂)) := by
        simp only [← Real.exp_add]
    _ ≤ Real.exp (-(1 / η)) := Real.exp_le_exp.mpr (by nlinarith only [hdom', hgap_v, hδ_α, hu₂_pos])
    _ ≤ η := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hη, ← one_div]
        linarith only [Real.add_one_le_exp (1 / η)]

/-- Non-vacuity witness for `T3D_MR_Prop1Step`. -/
example : ‖(1 : ℂ) + 0 + 0 + 0‖ ^ 2 ≤ 4 * (‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) :=
  norm_add_four_sq_le 1 0 0 0

end HardGapBarrier1.ShellLowerBound
