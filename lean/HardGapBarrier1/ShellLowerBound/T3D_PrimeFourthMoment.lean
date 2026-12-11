/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_LargeSieve2Class
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotientBounds

set_option autoImplicit false

/-!
# Track 3D — Prime Fourth Moment & Tao15 Lemma 3.7 (`T3D_PrimeFourthMoment`)

Proves Tao's 2015 prime-restriction fourth-moment estimate (arXiv:1509.05422, Lemma 3.7)
purely from our two-class additive large sieve (`T3D_LargeSieve2Class`) and PaperLib's
totient-ratio bounds:
1. `sum_Icc_inv_ge_log_succ`: `log(R + 1) ≤ ∑_{n=1}^R 1 / n`.
2. `lower_bound_L_two_class`: for even `m ≥ 2` and `Q ≥ 1`,
   `(1/4) * (φ(m)/m) * (log Q)² ≤ ∑_{d ≤ Q, sqfree} ∏_{p | d} |bad2 m p| / (p - |bad2 m p|)`.
3. `sum_div_totient_sq_le`: `∑_{m=1}^M (m / φ(m))² ≤ exp 16 * M`.
4. `goldbach_pair_count_le`: `r₂(m) ≤ 1024 * (m / φ(m)) * N / (log N)²` for even `m` and `N ≥ 64`.
5. `prime_fourth_moment_bound` & `card_large_prime_exp_sum_le` (Tao15 Lemma 3.7):
   `#{ξ < H : η / log H ≤ ‖S_H(-r ξ / H)‖} ≤ C₄ * r / (δ * η⁴)`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real
open OpenAI.PrimeGaps
open Foundations.LibANTGL1

private lemma nat_prime_dvd_finset_prod' {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; have := hp.two_le; have := Nat.le_of_dvd one_pos hdvd; omega
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha] at hdvd
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact ⟨a, Finset.mem_insert_self a t, h⟩
      · obtain ⟨i, hi, hpi⟩ := ih h
        exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- Forbidden residue classes `{0, m % p}` modulo prime `p` for Goldbach pairs `p₁ + p₂ = m`. -/
def bad2 (m p : ℕ) : Finset ℕ :=
  ({0, m % p} : Finset ℕ)

/-- Number of forbidden classes modulo prime `p`: `1` if `p ∣ m`, `2` otherwise. -/
def omega2 (m p : ℕ) : ℕ :=
  if p ∣ m then 1 else 2

/-- Completely multiplicative extension `∏_{p^e ∥ k} (omega2 m p)^e`. -/
def omega2Tot (m k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, (omega2 m p) ^ (k.factorization p)

/-- Elementary harmonic lower bound: `Real.log (R + 1) ≤ ∑ n ∈ Finset.Icc 1 R, 1 / n`. -/
lemma sum_Icc_inv_ge_log_succ (R : ℕ) :
    Real.log ((R + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ) := by
  induction R with
  | zero => simp
  | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div (by positivity) hk1_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ)) hk1_pos)
        have hrew : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      linarith

/-- For any even `m` and prime `p`, `bad2 m p ⊆ Finset.range p`, `(bad2 m p).card = omega2 m p`,
and `(bad2 m p).card < p`. -/
lemma bad2_props {m p : ℕ} (hm : Even m) (hp : p.Prime) :
    bad2 m p ⊆ Finset.range p ∧ (bad2 m p).card = omega2 m p ∧ (bad2 m p).card < p := by
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · unfold bad2 at hr
    rcases Finset.mem_insert.mp hr with rfl | h2
    · exact Finset.mem_range.mpr hp.pos
    · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_range.mpr (Nat.mod_lt m hp.pos)
  · unfold bad2 omega2
    by_cases hdvd : p ∣ m
    · have hm0 : m % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [hdvd, hm0]
    · have hm0 : m % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      rw [Finset.card_pair (Ne.symm hm0)]; simp only [hdvd, ↓reduceIte]
  · unfold bad2
    by_cases hdvd : p ∣ m
    · have hm0 : m % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp only [hm0, Finset.pair_eq_singleton, Finset.card_singleton]; exact hp.one_lt
    · have hm0 : m % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      rw [Finset.card_pair (Ne.symm hm0)]
      have hp2 : p ≠ 2 := by
        rintro rfl; exact hdvd (even_iff_two_dvd.mp hm)
      have := hp.two_le; omega

/-- Helper: partial geometric series `∑ e ∈ Icc 1 Q, r^e ≤ r / (1 - r)` for `0 ≤ r < 1`. -/
private lemma sum_Icc_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Q : ℕ) :
    ∑ e ∈ Finset.Icc 1 Q, r ^ e ≤ r / (1 - r) := by
  have h1 : ∀ n : ℕ, ∑ e ∈ Finset.Icc 1 n, r ^ e = r * ∑ k ∈ Finset.range n, r ^ k := fun n => by
    induction n with
    | zero => simp
    | succ k ih =>
      have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext e; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, mul_add, pow_succ']; ring
  rw [h1 Q]
  have hgeom := geom_sum_mul r Q
  have hsub_pos : 0 < 1 - r := by linarith
  have hsum_le : ∑ k ∈ Finset.range Q, r ^ k ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ hsub_pos]
    have hpow_nn : 0 ≤ r ^ Q := pow_nonneg hr0 Q
    linarith [show (∑ k ∈ Finset.range Q, r ^ k) * (1 - r) = 1 - r ^ Q by linarith]
  calc r * ∑ k ∈ Finset.range Q, r ^ k ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hsum_le hr0
    _ = r / (1 - r) := by ring

/-- Helper: `∑ e ∈ range (R + 1), r^e ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
private lemma sum_range_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ e ∈ Finset.range N, r ^ e ≤ 1 / (1 - r) := by
  have hgeom := geom_sum_mul r N
  have hsub_pos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hsub_pos]
  have hpow_nn : 0 ≤ r ^ N := pow_nonneg hr0 N
  linarith [show (∑ e ∈ Finset.range N, r ^ e) * (1 - r) = 1 - r ^ N by linarith]

/-- **Two-Class Sieve Denominator Lower Bound (`lower_bound_L_two_class`):**
For any even `m ≥ 2` and `Q ≥ 1`,
`(1/4) * (φ(m)/m) * (log Q)² ≤ ∑_{d ∈ Icc 1 Q, sqfree} ∏_{p ∈ d.primeFactors} |bad2 m p| / (p - |bad2 m p|)`. -/
theorem lower_bound_L_two_class {m Q : ℕ} (hm : Even m) (hm_pos : 0 < m) (hQ : 1 ≤ Q) :
    (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) * (Real.log (Q : ℝ)) ^ 2 ≤
      ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ d.primeFactors, ((bad2 m p).card : ℝ) / ((p - (bad2 m p).card : ℕ) : ℝ) := by
  -- Step 1: `∑_{k ∈ Icc 1 Q} omega2Tot m k / k ≤ ∑_{d ≤ Q, sqfree} ∏_{p | d} omega2 m p / (p - omega2 m p)`
  have hstep1 : ∑ k ∈ Finset.Icc 1 Q, ((omega2Tot m k : ℝ) / (k : ℝ)) ≤
      ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ d.primeFactors, ((bad2 m p).card : ℝ) / ((p - (bad2 m p).card : ℕ) : ℝ) := by
    let rad : ℕ → ℕ := fun k => ∏ p ∈ k.primeFactors, p
    have hrad_mem : ∀ k ∈ Finset.Icc 1 Q, rad k ∈ (Finset.Icc 1 Q).filter Squarefree := fun k hk => by
      have hkI := Finset.mem_Icc.mp hk
      have hsqf : Squarefree (rad k) := by
        dsimp only [rad]
        exact Nat.squarefree_prod_primeFactors k
      have hdvd : rad k ∣ k := Nat.prod_primeFactors_dvd k
      have hpos : 0 < rad k := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd (by omega) hdvd).trans hkI.2⟩, hsqf⟩
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hdsqf : Squarefree d := (Finset.mem_filter.mp hd).2
    have hprod_d : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hdsqf
    have hrew_d : ∏ p ∈ d.primeFactors, ((bad2 m p).card : ℝ) / ((p - (bad2 m p).card : ℕ) : ℝ) =
        ∏ p ∈ d.primeFactors, ((omega2 m p : ℝ) / (p : ℝ)) / (1 - (omega2 m p : ℝ) / (p : ℝ)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have ⟨_, hcard, hlt⟩ := bad2_props hm hpr
      rw [hcard]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hsub : ((p - omega2 m p : ℕ) : ℝ) = (p : ℝ) - (omega2 m p : ℝ) :=
        Nat.cast_sub (by rw [← hcard]; exact hlt.le)
      have hne : (p : ℝ) - (omega2 m p : ℝ) ≠ 0 := by
        have : (omega2 m p : ℝ) < (p : ℝ) := by rw [← hcard]; exact_mod_cast hlt
        linarith
      rw [hsub]; field_simp [hp_pos.ne', hne]
    rw [hrew_d]
    -- Inject `{k ∈ Icc 1 Q : rad k = d}` into `e : (p : d.primeFactors) → Finset.Icc 1 Q`
    let B := Fintype.piFinset (fun _ : d.primeFactors => Finset.Icc 1 Q)
    let ψ : ℕ → (d.primeFactors → ℕ) := fun k p => k.factorization p.1
    have hψ_maps : ∀ k ∈ (Finset.Icc 1 Q).filter (fun k => rad k = d), ψ k ∈ B := fun k hk => by
      have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hrad_eq : rad k = d := (Finset.mem_filter.mp hk).2
      have hpf_eq : k.primeFactors = d.primeFactors := by
        have h1 : (rad k).primeFactors = k.primeFactors :=
          Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp
        rw [← h1, hrad_eq]
      refine Fintype.mem_piFinset.mpr fun p => ?_
      have hp_k : p.1 ∈ k.primeFactors := by rw [hpf_eq]; exact p.2
      have hpr := Nat.prime_of_mem_primeFactors p.2
      have he_pos : 1 ≤ k.factorization p.1 :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization k ▸ hp_k))
      have he_le : k.factorization p.1 ≤ Q := by
        have hpow : 2 ^ (k.factorization p.1) ≤ k := by
          calc 2 ^ (k.factorization p.1) ≤ p.1 ^ (k.factorization p.1) :=
                Nat.pow_le_pow_left hpr.two_le _
            _ ≤ k := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p.1)
        have hlin : k.factorization p.1 < 2 ^ (k.factorization p.1) := Nat.lt_two_pow_self
        omega
      exact Finset.mem_Icc.mpr ⟨he_pos, he_le⟩
    have hψ_inj : Set.InjOn ψ (((Finset.Icc 1 Q).filter (fun k => rad k = d) : Finset ℕ) : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)
      have hk1_ne : k₁ ≠ 0 := by have := (Finset.mem_Icc.mp h1.1).1; omega
      have hk2_ne : k₂ ≠ 0 := by have := (Finset.mem_Icc.mp h2.1).1; omega
      have hpf1 : k₁.primeFactors = d.primeFactors := by
        rw [← h1.2]; exact (Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp).symm
      have hpf2 : k₂.primeFactors = d.primeFactors := by
        rw [← h2.2]; exact (Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp).symm
      rw [← Nat.prod_factorization_pow_eq_self hk1_ne, ← Nat.prod_factorization_pow_eq_self hk2_ne,
        Finsupp.prod, Finsupp.prod, Nat.support_factorization, Nat.support_factorization, hpf1, hpf2]
      refine Finset.prod_congr rfl fun p hp => ?_
      have := congrFun heq ⟨p, hp⟩
      dsimp only [ψ] at this; rw [this]
    have hterm_eq : ∀ k ∈ (Finset.Icc 1 Q).filter (fun k => rad k = d),
        ((omega2Tot m k : ℝ) / (k : ℝ)) =
          ∏ p : d.primeFactors, ((omega2 m p.1 : ℝ) / (p.1 : ℝ)) ^ (ψ k p) := fun k hk => by
      have h1 := Finset.mem_filter.mp hk
      have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp h1.1).1; omega
      have hpf : k.primeFactors = d.primeFactors := by
        rw [← h1.2]; exact (Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp).symm
      have hk_fac : (k : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (k.factorization p) := by
        have hnat := Nat.prod_factorization_pow_eq_self hk_ne
        rw [Finsupp.prod, Nat.support_factorization, hpf] at hnat
        calc (k : ℝ) = ((∏ p ∈ d.primeFactors, p ^ (k.factorization p) : ℕ) : ℝ) := by exact_mod_cast hnat.symm
          _ = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (k.factorization p) := by
              rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ => Nat.cast_pow _ _
      unfold omega2Tot
      rw [hpf, hk_fac, Nat.cast_prod, ← Finset.prod_div_distrib, ← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow, div_pow]
    calc ∑ k ∈ (Finset.Icc 1 Q).filter (fun k => rad k = d), ((omega2Tot m k : ℝ) / (k : ℝ))
        = ∑ k ∈ (Finset.Icc 1 Q).filter (fun k => rad k = d),
            ∏ p : d.primeFactors, ((omega2 m p.1 : ℝ) / (p.1 : ℝ)) ^ (ψ k p) :=
          Finset.sum_congr rfl hterm_eq
      _ = ∑ e ∈ ((Finset.Icc 1 Q).filter (fun k => rad k = d)).image ψ,
            ∏ p : d.primeFactors, ((omega2 m p.1 : ℝ) / (p.1 : ℝ)) ^ (e p) :=
          (Finset.sum_image (f := fun e : d.primeFactors → ℕ =>
            ∏ p : d.primeFactors, ((omega2 m p.1 : ℝ) / (p.1 : ℝ)) ^ (e p)) hψ_inj).symm
      _ ≤ ∑ e ∈ B, ∏ p : d.primeFactors, ((omega2 m p.1 : ℝ) / (p.1 : ℝ)) ^ (e p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he; exact hψ_maps k hk)
            fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ p : d.primeFactors, ∑ e ∈ Finset.Icc 1 Q, ((omega2 m p.1 : ℝ) / (p.1 : ℝ)) ^ e := by
          dsimp only [B]; exact (Finset.prod_univ_sum (t := fun _ : d.primeFactors => Finset.Icc 1 Q)
            (f := fun (p : d.primeFactors) (e : ℕ) => ((omega2 m p.1 : ℝ) / (p.1 : ℝ)) ^ e)).symm
      _ ≤ ∏ p : d.primeFactors, ((omega2 m p.1 : ℝ) / (p.1 : ℝ)) / (1 - (omega2 m p.1 : ℝ) / (p.1 : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
          have hpr := Nat.prime_of_mem_primeFactors p.2
          have ⟨_, hcard, hlt⟩ := bad2_props hm hpr
          have hlt_r : (omega2 m p.1 : ℝ) / (p.1 : ℝ) < 1 :=
            (div_lt_one (Nat.cast_pos.mpr hpr.pos)).mpr (by rw [← hcard]; exact_mod_cast hlt)
          exact sum_Icc_geom_le (by positivity) hlt_r Q
      _ = ∏ p ∈ d.primeFactors, ((omega2 m p : ℝ) / (p : ℝ)) / (1 - (omega2 m p : ℝ) / (p : ℝ)) :=
          Finset.prod_coe_sort d.primeFactors (fun p => ((omega2 m p : ℝ) / (p : ℝ)) / (1 - (omega2 m p : ℝ) / (p : ℝ)))
  -- Step 2: `R = Nat.sqrt Q`, pair `(a, b) ↦ a * b` gives `(∑_{a ≤ R, (a,m)=1} 1/a)(∑_{b ≤ R} 1/b) ≤ ∑_{k ≤ Q} omega2Tot m k / k`
  set R : ℕ := Nat.sqrt Q
  have hR_sq : R * R ≤ Q := Nat.sqrt_le Q
  let A_cop : Finset ℕ := (Finset.Icc 1 R).filter (fun a => Nat.Coprime a m)
  have hstep2 : (∑ a ∈ A_cop, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Finset.Icc 1 R, (1 : ℝ) / (b : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 Q, ((omega2Tot m k : ℝ) / (k : ℝ)) := by
    have hlhs : (∑ a ∈ A_cop, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Finset.Icc 1 R, (1 : ℝ) / (b : ℝ)) =
        ∑ ab ∈ A_cop ×ˢ Finset.Icc 1 R, (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [Nat.cast_mul]; ring
    rw [hlhs]
    have hmaps : ∀ ab ∈ A_cop ×ˢ Finset.Icc 1 R, ab.1 * ab.2 ∈ Finset.Icc 1 Q := by
      rintro ⟨a, b⟩ hab
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have hbI := Finset.mem_Icc.mp hb
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), (Nat.mul_le_mul haI.2 hbI.2).trans hR_sq⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hconst : ∑ ab ∈ (A_cop ×ˢ Finset.Icc 1 R).filter (fun ab => ab.1 * ab.2 = k),
          (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) =
        (((A_cop ×ˢ Finset.Icc 1 R).filter (fun ab => ab.1 * ab.2 = k)).card : ℝ) / (k : ℝ) := by
      rw [Finset.sum_congr rfl (fun ab hab => by rw [(Finset.mem_filter.mp hab).2]),
        Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hconst]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
    -- Bound fiber card by `omega2Tot m k` via factorization injection
    let F_k := (A_cop ×ˢ Finset.Icc 1 R).filter (fun ab => ab.1 * ab.2 = k)
    let box := Fintype.piFinset (fun p : k.primeFactors =>
      if p.1 ∣ m then ({0} : Finset ℕ) else Finset.range (k.factorization p.1 + 1))
    let φ_k : ℕ × ℕ → (k.primeFactors → ℕ) := fun ab p => ab.1.factorization p.1
    have hφ_maps : ∀ ab ∈ F_k, φ_k ab ∈ box := fun ab hab => by
      have ⟨hprod, heq⟩ := Finset.mem_filter.mp hab
      have ha_cop : Nat.Coprime ab.1 m := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
      have ha_dvd : ab.1 ∣ k := ⟨ab.2, heq.symm⟩
      refine Fintype.mem_piFinset.mpr fun p => ?_
      split_ifs with hpm
      · have hndvd : ¬ p.1 ∣ ab.1 := fun h =>
          (Nat.prime_of_mem_primeFactors p.2).not_dvd_one (by
            have := Nat.dvd_gcd h hpm; rwa [ha_cop.gcd_eq_one] at this)
        exact Finset.mem_singleton.mpr (Nat.factorization_eq_zero_of_not_dvd hndvd)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.factorization_le_iff_dvd
          (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).1).1; omega)
          hk_pos.ne').mpr ha_dvd p.1))
    have hφ_inj : Set.InjOn φ_k (F_k : Set (ℕ × ℕ)) := by
      intro ab₁ h1 ab₂ h2 heq
      have ⟨hp1, hm1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
      have ⟨hp2, hm2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
      have ha1_ne : ab₁.1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).1).1; omega
      have ha2_ne : ab₂.1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1).1; omega
      have hfac_eq : ab₁.1.factorization = ab₂.1.factorization := by
        ext p
        by_cases hpk : p ∈ k.primeFactors
        · exact congrFun heq ⟨p, hpk⟩
        · have hle1 : ab₁.1.factorization p ≤ k.factorization p :=
            (Nat.factorization_le_iff_dvd ha1_ne hk_pos.ne').mpr ⟨ab₁.2, hm1.symm⟩ p
          have hle2 : ab₂.1.factorization p ≤ k.factorization p :=
            (Nat.factorization_le_iff_dvd ha2_ne hk_pos.ne').mpr ⟨ab₂.2, hm2.symm⟩ p
          have hk0 : k.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (Nat.support_factorization k ▸ hpk)
          omega
      have ha_eq : ab₁.1 = ab₂.1 := Nat.eq_of_factorization_eq ha1_ne ha2_ne (fun p => by rw [hfac_eq])
      have hb_eq : ab₁.2 = ab₂.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha1_ne) (by rw [hm1, ← hm2, ha_eq])
      exact Prod.ext ha_eq hb_eq
    have hcard_le : F_k.card ≤ omega2Tot m k := by
      calc F_k.card = (F_k.image φ_k).card := (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ box.card := Finset.card_le_card (fun e he => by obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp he; exact hφ_maps ab hab)
        _ = ∏ p : k.primeFactors, (if p.1 ∣ m then ({0} : Finset ℕ) else Finset.range (k.factorization p.1 + 1)).card := by
            dsimp only [box]; rw [Fintype.card_piFinset]
        _ ≤ ∏ p : k.primeFactors, (omega2 m p.1) ^ (k.factorization p.1) := by
            gcongr with p _
            unfold omega2; split_ifs
            · simp
            · rw [Finset.card_range]
              exact Nat.succ_le_of_lt Nat.lt_two_pow_self
        _ = omega2Tot m k := Finset.prod_coe_sort k.primeFactors (fun p => (omega2 m p) ^ (k.factorization p))
    exact_mod_cast hcard_le
  -- Step 3: `∑_{n ∈ Icc 1 R} 1/n ≤ (∑_{a ∈ A_cop} 1/a) * (m / φ(m))`
  have hstep3 : ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ) ≤
      (∑ a ∈ A_cop, (1 : ℝ) / (a : ℝ)) * ((m : ℝ) / (m.totient : ℝ)) := by
    let C_sm : Finset ℕ := (Finset.Icc 1 R).filter (fun c => c.primeFactors ⊆ m.primeFactors)
    have hC_bound : ∑ c ∈ C_sm, (1 : ℝ) / (c : ℝ) ≤ (m : ℝ) / (m.totient : ℝ) := by
      rw [PaperLib.SmoothNumbers.Nat.div_totient_eq_prod_primeFactors hm_pos.ne']
      let B_m := Fintype.piFinset (fun _ : m.primeFactors => Finset.range (R + 1))
      let ψ_m : ℕ → (m.primeFactors → ℕ) := fun c p => c.factorization p.1
      have hψ_maps : ∀ c ∈ C_sm, ψ_m c ∈ B_m := fun c hc => by
        have hcI := Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1
        refine Fintype.mem_piFinset.mpr fun p => Finset.mem_range.mpr ?_
        have hpr := Nat.prime_of_mem_primeFactors p.2
        have hpow : 2 ^ (c.factorization p.1) ≤ c := by
          calc 2 ^ (c.factorization p.1) ≤ p.1 ^ (c.factorization p.1) := Nat.pow_le_pow_left hpr.two_le _
            _ ≤ c := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd c p.1)
        have hlin : c.factorization p.1 < 2 ^ (c.factorization p.1) := Nat.lt_two_pow_self
        have hc_le : c ≤ R := hcI.2
        dsimp only [ψ_m]; omega
      have hψ_inj : Set.InjOn ψ_m (C_sm : Set ℕ) := by
        intro c₁ h1 c₂ h2 heq
        have hc1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
        have hc2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
        have hc1_ne : c₁ ≠ 0 := by have := (Finset.mem_Icc.mp hc1.1).1; omega
        have hc2_ne : c₂ ≠ 0 := by have := (Finset.mem_Icc.mp hc2.1).1; omega
        refine Nat.eq_of_factorization_eq hc1_ne hc2_ne fun p => ?_
        by_cases hpm : p ∈ m.primeFactors
        · exact congrFun heq ⟨p, hpm⟩
        · have h10 : c₁.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (fun h => hpm (hc1.2 (Nat.support_factorization c₁ ▸ h)))
          have h20 : c₂.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (fun h => hpm (hc2.2 (Nat.support_factorization c₂ ▸ h)))
          rw [h10, h20]
      have hterm : ∀ c ∈ C_sm, (1 : ℝ) / (c : ℝ) = ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (ψ_m c p) := fun c hc => by
        have hc1 := Finset.mem_filter.mp hc
        have hc_ne : c ≠ 0 := by have := (Finset.mem_Icc.mp hc1.1).1; omega
        have hc_fac : (c : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (c.factorization p) := by
          have hsub := hc1.2
          have h1 := Nat.prod_factorization_pow_eq_self hc_ne
          rw [Finsupp.prod, Nat.support_factorization] at h1
          have h2 : ∏ p ∈ m.primeFactors, p ^ (c.factorization p) = ∏ p ∈ c.primeFactors, p ^ (c.factorization p) := by
            symm; refine Finset.prod_subset hsub fun p _ hnot => ?_
            have : c.factorization p = 0 := Finsupp.notMem_support_iff.mp (Nat.support_factorization c ▸ hnot)
            rw [this, pow_zero]
          calc (c : ℝ) = ((∏ p ∈ m.primeFactors, p ^ (c.factorization p) : ℕ) : ℝ) := by
                exact_mod_cast (h2.trans h1).symm
            _ = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (c.factorization p) := by
                rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ => Nat.cast_pow _ _
        rw [hc_fac, ← Finset.prod_coe_sort, one_div, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p _ => by rw [one_div, inv_pow]
      calc ∑ c ∈ C_sm, (1 : ℝ) / (c : ℝ)
          = ∑ c ∈ C_sm, ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (ψ_m c p) := Finset.sum_congr rfl hterm
        _ = ∑ e ∈ C_sm.image ψ_m, ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) :=
            (Finset.sum_image (f := fun e : m.primeFactors → ℕ =>
              ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p)) hψ_inj).symm
        _ ≤ ∑ e ∈ B_m, ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he; exact hψ_maps c hc)
              fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
        _ = ∏ p : m.primeFactors, ∑ e ∈ Finset.range (R + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ e := by
            dsimp only [B_m]; exact (Finset.prod_univ_sum (t := fun _ : m.primeFactors => Finset.range (R + 1))
              (f := fun (p : m.primeFactors) (e : ℕ) => ((1 : ℝ) / (p.1 : ℝ)) ^ e)).symm
        _ ≤ ∏ p : m.primeFactors, (p.1 : ℝ) / ((p.1 : ℝ) - 1) := by
            refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
            have hpr := Nat.prime_of_mem_primeFactors p.2
            have hp_gt1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hpr.one_lt
            have hlt1 : (1 : ℝ) / (p.1 : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp_gt1
            refine (sum_range_geom_le (by positivity) hlt1 (R + 1)).trans_eq ?_
            field_simp [(by linarith : (p.1 : ℝ) ≠ 0), (by linarith : (p.1 : ℝ) - 1 ≠ 0)]
        _ = ∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
            Finset.prod_coe_sort m.primeFactors (fun p => (p : ℝ) / ((p : ℝ) - 1))
    have hsplit_n : ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ) ≤
        (∑ a ∈ A_cop, (1 : ℝ) / (a : ℝ)) * (∑ c ∈ C_sm, (1 : ℝ) / (c : ℝ)) := by
      have hrhs : (∑ a ∈ A_cop, (1 : ℝ) / (a : ℝ)) * (∑ c ∈ C_sm, (1 : ℝ) / (c : ℝ)) =
          ∑ ac ∈ A_cop ×ˢ C_sm, (1 : ℝ) / ((ac.1 * ac.2 : ℕ) : ℝ) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [Nat.cast_mul]; ring
      rw [hrhs]
      -- Inject `n ∈ Icc 1 R` into `A_cop ×ˢ C_sm` via splitting prime factors into `p ∤ m` and `p ∣ m`
      let split : ℕ → ℕ × ℕ := fun n =>
        (∏ p ∈ n.primeFactors \ m.primeFactors, p ^ (n.factorization p),
         ∏ p ∈ n.primeFactors ∩ m.primeFactors, p ^ (n.factorization p))
      have hmul_id : ∀ n ∈ Finset.Icc 1 R, (split n).1 * (split n).2 = n := fun n hn => by
        have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        dsimp only [split]
        have hdisj : Disjoint (n.primeFactors \ m.primeFactors) (n.primeFactors ∩ m.primeFactors) :=
          Finset.disjoint_sdiff_inter _ _
        have hun : (n.primeFactors \ m.primeFactors) ∪ (n.primeFactors ∩ m.primeFactors) = n.primeFactors :=
          Finset.sdiff_union_inter _ _
        rw [← Finset.prod_union hdisj, hun]
        have h1 := Nat.prod_factorization_pow_eq_self hn_ne
        rwa [Finsupp.prod, Nat.support_factorization] at h1
      have hmaps : ∀ n ∈ Finset.Icc 1 R, split n ∈ A_cop ×ˢ C_sm := fun n hn => by
        have hnI := Finset.mem_Icc.mp hn
        have hprod := hmul_id n hn
        have ha_pos : 0 < (split n).1 := by
          dsimp only [split]
          exact Finset.prod_pos fun p hp =>
            pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
        have hc_pos : 0 < (split n).2 := by
          dsimp only [split]
          exact Finset.prod_pos fun p hp =>
            pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos _
        have ha_le : (split n).1 ≤ R := (Nat.le_of_dvd (by omega) ⟨(split n).2, hprod.symm⟩).trans hnI.2
        have hc_le : (split n).2 ≤ R := (Nat.le_of_dvd (by omega) ⟨(split n).1, by linarith⟩).trans hnI.2
        have ha_cop : Nat.Coprime (split n).1 m := by
          dsimp only [split]
          refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.pow_left _ ?_
          have ⟨hpn, hnpm⟩ := Finset.mem_sdiff.mp hp
          have hpr := Nat.prime_of_mem_primeFactors hpn
          exact hpr.coprime_iff_not_dvd.mpr fun hdvd => hnpm (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hm_pos.ne'⟩)
        have hc_sub : (split n).2.primeFactors ⊆ m.primeFactors := fun q hq => by
          have ⟨hqpr, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
          dsimp only [split] at hqdvd
          obtain ⟨p, hp_in, hqp⟩ := nat_prime_dvd_finset_prod' hqpr hqdvd
          have hqp' : q ∣ p := hqpr.dvd_of_dvd_pow hqp
          have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp_in).1
          rw [(Nat.prime_dvd_prime_iff_eq hqpr hpr).mp hqp']
          exact (Finset.mem_inter.mp hp_in).2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_cop⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_pos, hc_le⟩, hc_sub⟩⟩
      have hinj : Set.InjOn split ((Finset.Icc 1 R : Finset ℕ) : Set ℕ) := by
        intro n₁ h1 n₂ h2 heq
        rw [← hmul_id n₁ (Finset.mem_coe.mp h1), ← hmul_id n₂ (Finset.mem_coe.mp h2), heq]
      calc ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ)
          = ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (((split n).1 * (split n).2 : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun n hn => by rw [hmul_id n hn]
        _ = ∑ ac ∈ (Finset.Icc 1 R).image split, (1 : ℝ) / ((ac.1 * ac.2 : ℕ) : ℝ) :=
            (Finset.sum_image (f := fun ac : ℕ × ℕ => (1 : ℝ) / ((ac.1 * ac.2 : ℕ) : ℝ)) hinj).symm
        _ ≤ ∑ ac ∈ A_cop ×ˢ C_sm, (1 : ℝ) / ((ac.1 * ac.2 : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun ac hac => by
              obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hac; exact hmaps n hn)
              fun _ _ _ => by positivity
    exact hsplit_n.trans (mul_le_mul_of_nonneg_left hC_bound (Finset.sum_nonneg fun _ _ => by positivity))
  -- Step 4: Combine with `log Q ≤ 2 * log (R + 1) ≤ 2 * ∑_{n=1}^R 1/n`
  have hlog_Q : Real.log (Q : ℝ) ≤ 2 * ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ) := by
    have hlt_sq : Q < (R + 1) * (R + 1) := Nat.lt_succ_sqrt Q
    have hQ_le : (Q : ℝ) ≤ ((R + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast hlt_sq.le
    have hlog1 : Real.log (Q : ℝ) ≤ 2 * Real.log ((R + 1 : ℕ) : ℝ) := by
      calc Real.log (Q : ℝ) ≤ Real.log (((R + 1 : ℕ) : ℝ) ^ 2) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) hQ_le
        _ = 2 * Real.log ((R + 1 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    linarith [sum_Icc_inv_ge_log_succ R]
  have htot_pos : (0 : ℝ) < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hlog_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  have hS_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hA_ge : ((m.totient : ℝ) / (m : ℝ)) * (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ)) ≤
      ∑ a ∈ A_cop, (1 : ℝ) / (a : ℝ) := by
    have := mul_le_mul_of_nonneg_left hstep3 (div_pos htot_pos hm_rpos).le
    have hrhs : (m.totient : ℝ) / (m : ℝ) * ((∑ a ∈ A_cop, (1 : ℝ) / (a : ℝ)) * ((m : ℝ) / (m.totient : ℝ))) =
        ∑ a ∈ A_cop, (1 : ℝ) / (a : ℝ) := by field_simp [hm_rpos.ne', htot_pos.ne']
    linarith
  have hsq : (1 / 4 : ℝ) * (Real.log (Q : ℝ)) ^ 2 ≤ (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ hlog_nn hlog_Q 2; linarith
  calc (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) * (Real.log (Q : ℝ)) ^ 2
      = ((m.totient : ℝ) / (m : ℝ)) * ((1 / 4 : ℝ) * (Real.log (Q : ℝ)) ^ 2) := by ring
    _ ≤ ((m.totient : ℝ) / (m : ℝ)) * (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (((m.totient : ℝ) / (m : ℝ)) * (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ))) *
          (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ)) := by ring
    _ ≤ (∑ a ∈ A_cop, (1 : ℝ) / (a : ℝ)) * (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hA_ge hS_nn
    _ ≤ ∑ k ∈ Finset.Icc 1 Q, ((omega2Tot m k : ℝ) / (k : ℝ)) := hstep2
    _ ≤ _ := hstep1

/-- Non-vacuity witness for `T3D_PrimeFourthMoment` (Part 1). -/
example : Real.log 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (n : ℝ) := by
  simpa using sum_Icc_inv_ge_log_succ 1

end HardGapBarrier1.ShellLowerBound
