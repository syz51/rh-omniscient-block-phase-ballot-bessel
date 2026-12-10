/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.CircleMethodSlice
import BallotBessel.PilatteDecoupling.Main
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `TT25` §3.2–3.3 Algebraic Identities & Mod-`h` Decoupling Bridge (`TT25DecouplingBridge`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) algebraic and
congruence bridges connecting `B22TT25Decoupling.tt25_pilatte_decoupling_thm33_piFinset` and
`CircleMethodPropC1.pilatte_prop_c1_mu_signed` to the `TT25` §3.3 expansion of `S_{N, ∅}`:
1. `prod_eq_prod_sub_sub_sum_nonempty`: exact inclusion-exclusion identity for `∏_{j} A_j`.
2. `dvd_prod_iff_forall_dvd` & `indicator_prod_dvd_eq_prod`: prime-product divisibility splitting.
3. `mu_mul_coprime_sq`: `μ(d₀ m) μ(d₀ k) = μ(m) μ(k)` for squarefree coprime prime products `d₀`.
4. `card_Ioc_dvd_le`: elementary upper bound `((Ioc A B).filter (p ∣ · + s)).card ≤ (B - A) / p + 1`.
5. `sum_Ioc_dvd_eq_sum_Ioc_div`: exact bijection `{n ∈ Ioc ⌊N⌋₊ ⌊2 N⌋₊ | d₀ ∣ n} ↔ Ioc ⌊N/d₀⌋₊ ⌊2 N/d₀⌋₊`.
6. `decoupling_mod_h_bound`: splits `n ∈ Ioc ⌊N⌋₊ ⌊2 N⌋₊` into residue classes mod `h` and invokes
   `tt25_pilatte_decoupling_thm33_piFinset`, yielding `≤ 4 * V ^ ((51 / 100) * J)`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real
open BallotBessel.PilatteWalks
open BallotBessel.PilatteDecoupling

noncomputable section

/-! ## Part 1: Inclusion-Exclusion, Divisibility & Möbius Multiplicativity Helpers -/

/-- Exact inclusion-exclusion identity:
`∏ j, A j = ∏ j, (A j - B j) - ∑ I ∈ univ.powerset.erase ∅, (-1)^|I| * (∏ j ∈ I, B j) * (∏ j ∈ Iᶜ, A j)`. -/
lemma prod_eq_prod_sub_sub_sum_nonempty {J : ℕ} (A B : Fin J → ℝ) :
    ∏ j : Fin J, A j =
      ∏ j : Fin J, (A j - B j) -
        ∑ I ∈ (Finset.univ : Finset (Fin J)).powerset.erase ∅,
          ((-1 : ℝ) ^ I.card) * (∏ j ∈ I, B j) * (∏ j ∈ Iᶜ, A j) := by
  have hexp : ∏ j : Fin J, (A j - B j) =
      ∑ I ∈ (Finset.univ : Finset (Fin J)).powerset,
        ((-1 : ℝ) ^ I.card) * (∏ j ∈ I, B j) * (∏ j ∈ Iᶜ, A j) := by
    have hadd : ∏ j : Fin J, (A j - B j) = ∏ j ∈ (Finset.univ : Finset (Fin J)), ((-B j) + A j) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [hadd, Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hneg : ∏ j ∈ I, (-B j) = (-1 : ℝ) ^ I.card * ∏ j ∈ I, B j := by
      have h1 : ∀ j ∈ I, -B j = (-1 : ℝ) * B j := fun _ _ => by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
    have hc : Finset.univ \ I = Iᶜ := by ext x; simp
    rw [hneg, hc]
  have hmem : (∅ : Finset (Fin J)) ∈ (Finset.univ : Finset (Fin J)).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [hexp, ← Finset.add_sum_erase _ _ hmem]
  simp

/-- For `hP : PrimeFamily P H₀ H V` and `f : S → ℕ` with `∀ j, f j ∈ P j.1`, the product
`∏ j : S, f j` divides `n` iff every `f j` divides `n`. -/
lemma dvd_prod_iff_forall_dvd {J : ℕ} {P : Fin J → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {S : Finset (Fin J)} {f : S → ℕ}
    (hf : ∀ j : S, f j ∈ P j.1) (n : ℕ) :
    (∏ j : S, f j) ∣ n ↔ ∀ j : S, f j ∣ n := by
  constructor
  · intro h j; exact dvd_trans (Finset.dvd_prod_of_mem f (Finset.mem_univ j)) h
  · intro hall
    have hcop : ∀ j₁ j₂ : S, j₁ ≠ j₂ → Nat.Coprime (f j₁) (f j₂) := fun j₁ j₂ hne => by
      have hpr1 := (hP.1 j₁.1 (f j₁) (hf j₁)).1
      have hpr2 := (hP.1 j₂.1 (f j₂) (hf j₂)).1
      have hne_p : f j₁ ≠ f j₂ := fun heq =>
        Finset.disjoint_left.mp (hP.2.1 j₁.1 j₂.1 (Subtype.coe_ne_coe.mpr hne)) (hf j₁) (heq ▸ hf j₂)
      exact (Nat.coprime_primes hpr1 hpr2).mpr hne_p
    have hgen : ∀ T : Finset S, (∏ j ∈ T, f j) ∣ n := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hcop_s : Nat.Coprime (f a) (∏ j ∈ s, f j) :=
          Nat.Coprime.prod_right fun j hj => hcop a j (fun h => ha (h ▸ hj))
        exact hcop_s.mul_dvd_of_dvd_of_dvd (hall a) ih
    exact hgen Finset.univ

/-- Indicator of divisibility by `∏ j : S, f j` factors as a product of prime indicators. -/
lemma indicator_prod_dvd_eq_prod {J : ℕ} {P : Fin J → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {S : Finset (Fin J)} {f : S → ℕ}
    (hf : ∀ j : S, f j ∈ P j.1) (n : ℕ) :
    (if (∏ j : S, f j) ∣ n then (1 : ℝ) else 0) =
      ∏ j : S, (if f j ∣ n then (1 : ℝ) else 0) := by
  by_cases h : (∏ j : S, f j) ∣ n
  · simp only [h, ↓reduceIte]
    have hall := (dvd_prod_iff_forall_dvd hP hf n).mp h
    exact (Finset.prod_eq_one fun j _ => by simp only [hall j, ↓reduceIte]).symm
  · simp only [h, ↓reduceIte]
    have hnot : ∃ j : S, ¬ (f j ∣ n) := by
      by_contra hall; push Not at hall; exact h ((dvd_prod_iff_forall_dvd hP hf n).mpr hall)
    obtain ⟨j₀, hj₀⟩ := hnot
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte])).symm

/-- For a prime product `d₀ = ∏ j : S, f j` from `PrimeFamily`, `μ(d₀)^2 = 1` and
`μ(d₀ * m) * μ(d₀ * k) = μ(m) * μ(k)` whenever no `f j` divides `m` or `k`. -/
lemma mu_mul_coprime_sq {J : ℕ} {P : Fin J → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {S : Finset (Fin J)} {f : Fin J → ℕ}
    (hf : ∀ j ∈ S, f j ∈ P j) {m k : ℕ}
    (hm : ∀ j ∈ S, ¬ (f j ∣ m)) (hk : ∀ j ∈ S, ¬ (f j ∣ k)) :
    (ArithmeticFunction.moebius ((∏ j ∈ S, f j) * m) : ℝ) *
        (ArithmeticFunction.moebius ((∏ j ∈ S, f j) * k) : ℝ) =
      (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius k : ℝ) := by
  have hcop_m : Nat.Coprime (∏ j ∈ S, f j) m :=
    Nat.Coprime.prod_left fun j hj =>
      ((hP.1 j (f j) (hf j hj)).1.coprime_iff_not_dvd).mpr (hm j hj)
  have hcop_k : Nat.Coprime (∏ j ∈ S, f j) k :=
    Nat.Coprime.prod_left fun j hj =>
      ((hP.1 j (f j) (hf j hj)).1.coprime_iff_not_dvd).mpr (hk j hj)
  have hmu_sq : ∀ T : Finset (Fin J), (∀ j ∈ T, f j ∈ P j) →
      (ArithmeticFunction.moebius (∏ j ∈ T, f j) : ℝ) ^ 2 = 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hT
      have hcop : Nat.Coprime (f a) (∏ j ∈ T, f j) :=
        Nat.Coprime.prod_right fun j hj => by
          have hp1 := (hP.1 a (f a) (hT a (Finset.mem_insert_self a T))).1
          have hp2 := (hP.1 j (f j) (hT j (Finset.mem_insert_of_mem hj))).1
          have hne : f a ≠ f j := fun heq =>
            Finset.disjoint_left.mp (hP.2.1 a j (fun h => ha (h ▸ hj)))
              (hT a (Finset.mem_insert_self a T)) (heq ▸ hT j (Finset.mem_insert_of_mem hj))
          exact (Nat.coprime_primes hp1 hp2).mpr hne
      rw [Finset.prod_insert ha, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
      have hpa : ArithmeticFunction.moebius (f a) = -1 :=
        ArithmeticFunction.moebius_apply_prime (hP.1 a (f a) (hT a (Finset.mem_insert_self a T))).1
      rw [hpa]; push_cast
      have ihT := ih fun j hj => hT j (Finset.mem_insert_of_mem hj)
      nlinarith
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_m,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_k]
  push_cast
  have hsq := hmu_sq S hf
  calc ((ArithmeticFunction.moebius (∏ j ∈ S, f j) : ℝ) * (ArithmeticFunction.moebius m : ℝ)) *
        ((ArithmeticFunction.moebius (∏ j ∈ S, f j) : ℝ) * (ArithmeticFunction.moebius k : ℝ))
      = (ArithmeticFunction.moebius (∏ j ∈ S, f j) : ℝ) ^ 2 *
          ((ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius k : ℝ)) := by ring
    _ = _ := by rw [hsq, one_mul]

/-- Number of integers `m ∈ Ioc A B` with `p ∣ m + s` is at most `(B - A) / p + 1`. -/
lemma card_Ioc_dvd_le (A B p s : ℕ) (hp : 1 ≤ p) :
    ((Finset.Ioc A B).filter (fun m => p ∣ m + s)).card ≤ (B - A) / p + 1 := by
  have hinj : Set.InjOn (fun m => (m + s) / p)
      (((Finset.Ioc A B).filter (fun m => p ∣ m + s)) : Set ℕ) := by
    intro m₁ h1 m₂ h2 heq
    have hd1 : p ∣ m₁ + s := (Finset.mem_filter.mp h1).2
    have hd2 : p ∣ m₂ + s := (Finset.mem_filter.mp h2).2
    have hm1 : m₁ + s = p * ((m₁ + s) / p) := (Nat.mul_div_cancel' hd1).symm
    have hm2 : m₂ + s = p * ((m₂ + s) / p) := (Nat.mul_div_cancel' hd2).symm
    dsimp only at heq; rw [heq] at hm1; omega
  have hsub : ((Finset.Ioc A B).filter (fun m => p ∣ m + s)).image (fun m => (m + s) / p) ⊆
      Finset.Ioc ((A + s) / p) ((B + s) / p) := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
    have hdvd := (Finset.mem_filter.mp hm).2
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩
    have hlt : A + s < p * ((m + s) / p) := by rw [Nat.mul_div_cancel' hdvd]; omega
    exact Nat.div_lt_of_lt_mul hlt
  have hcard : ((Finset.Ioc A B).filter (fun m => p ∣ m + s)).card ≤ (B + s) / p - (A + s) / p := by
    calc _ = (((Finset.Ioc A B).filter (fun m => p ∣ m + s)).image (fun m => (m + s) / p)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ioc ((A + s) / p) ((B + s) / p)).card := Finset.card_le_card hsub
      _ = (B + s) / p - (A + s) / p := Nat.card_Ioc _ _
  have hdiff : (B + s) / p - (A + s) / p ≤ (B - A) / p + 1 := by
    by_cases hAB : B ≤ A
    · have hle : (B + s) / p ≤ (A + s) / p := Nat.div_le_div_right (by omega)
      rw [Nat.sub_eq_zero_of_le hle]; exact Nat.zero_le _
    · set q1 := (A + s) / p
      set q2 := (B + s) / p
      by_cases hq : q2 ≤ q1 + 1
      · calc q2 - q1 ≤ 1 := by omega
          _ ≤ (B - A) / p + 1 := Nat.le_add_left 1 _
      · have h1 : q2 * p ≤ B + s := Nat.div_mul_le_self (B + s) p
        have h2 : A + s < (q1 + 1) * p := by
          have := Nat.lt_mul_div_succ (A + s) hp; rwa [mul_comm] at this
        have h3 : (q2 - q1 - 1) * p ≤ B - A := by
          have hsub_mul : (q2 - (q1 + 1)) * p = q2 * p - (q1 + 1) * p := Nat.sub_mul q2 (q1 + 1) p
          have : q2 - q1 - 1 = q2 - (q1 + 1) := by omega
          rw [this, hsub_mul]; omega
        have h4 : q2 - q1 - 1 ≤ (B - A) / p := (Nat.le_div_iff_mul_le hp).mpr h3
        omega
  exact hcard.trans hdiff

/-- Exact substitution `n = d₀ * m` on `Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊`: zero boundary error. -/
lemma sum_Ioc_dvd_eq_sum_Ioc_div {N : ℝ} (hN : 0 ≤ N) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, F n * (if d₀ ∣ n then (1 : ℝ) else 0) =
      ∑ m ∈ Finset.Ioc ⌊N / (d₀ : ℝ)⌋₊ ⌊2 * (N / (d₀ : ℝ))⌋₊, F (d₀ * m) := by
  have hd₀_rpos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀
  have hfilt : ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, F n * (if d₀ ∣ n then (1 : ℝ) else 0) =
      ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => d₀ ∣ n), F n := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  rw [hfilt]
  refine (Finset.sum_bij (fun m _ => d₀ * m) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro m hm
    have hm' := Finset.mem_Ioc.mp hm
    have hlo_r : N / (d₀ : ℝ) < (m : ℝ) := (Nat.floor_lt (div_nonneg hN hd₀_rpos.le)).mp hm'.1
    have hhi_r : (m : ℝ) ≤ 2 * (N / (d₀ : ℝ)) := (Nat.le_floor_iff (by positivity)).mp hm'.2
    have hlo_n : ⌊N⌋₊ < d₀ * m := by
      refine (Nat.floor_lt hN).mpr ?_
      rw [Nat.cast_mul]; exact (div_lt_iff₀ hd₀_rpos).mp hlo_r |> fun h => by linarith
    have hhi_n : d₀ * m ≤ ⌊2 * N⌋₊ := by
      refine (Nat.le_floor_iff (by linarith)).mpr ?_
      rw [Nat.cast_mul]
      have h1 : (m : ℝ) * (d₀ : ℝ) ≤ 2 * N :=
        (le_div_iff₀ hd₀_rpos).mp (hhi_r.trans_eq (by ring))
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo_n, hhi_n⟩, dvd_mul_right d₀ m⟩
  · intro m₁ _ m₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd₀ heq
  · intro n hn
    obtain ⟨hIoc, hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨m, rfl⟩ := hdvd
    have hIoc' := Finset.mem_Ioc.mp hIoc
    have hlo_r : N < ((d₀ * m : ℕ) : ℝ) := (Nat.floor_lt hN).mp hIoc'.1
    have hhi_r : ((d₀ * m : ℕ) : ℝ) ≤ 2 * N := (Nat.le_floor_iff (by linarith)).mp hIoc'.2
    refine ⟨m, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
    · refine (Nat.floor_lt (div_nonneg hN hd₀_rpos.le)).mpr ?_
      rw [div_lt_iff₀ hd₀_rpos]; rw [Nat.cast_mul] at hlo_r; linarith
    · refine (Nat.le_floor_iff (by positivity)).mpr ?_
      have h1 : (m : ℝ) ≤ (2 * N) / (d₀ : ℝ) := (le_div_iff₀ hd₀_rpos).mpr (by rw [Nat.cast_mul] at hhi_r; linarith)
      exact h1.trans_eq (by ring)

/-! ## Part 2: Mod-`h` Splitting & `tt25_pilatte_decoupling_thm33_piFinset` Bridge -/

set_option maxHeartbeats 600000 in
/-- **Mod-`h` Pilatte Decoupling Bridge (`decoupling_mod_h_bound`):**
Splits `n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊` into residue classes `a ∈ Finset.range h`, applies
`tt25_pilatte_decoupling_thm33_piFinset` with CRT residue shift `b_res p = -a * gcdA h p` and
`g_a m = μ(h m + a)` on each class, and sums over `a` so `h` cancels completely. -/
theorem decoupling_mod_h_bound {ε₁ : ℝ} {H J h : ℕ} {N : ℝ}
    (hε : 0 < ε₁) (hε_small : ε₁ ≤ Real.exp (-1201))
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hh : 1 ≤ h) (hh_lt : (h : ℝ) < pilatteH0 ε₁ H)
    (hN_lo : 4 * (h : ℝ) * Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ N)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1) :
    let P : Fin J → Finset ℕ := fun j => pilattePrimeSet ε₁ H J j.1
    |(1 / N) * ∑ f ∈ Fintype.piFinset P, c (∏ j : Fin J, f j) *
      ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
          ∏ j : Fin J, ((if f j ∣ n then (1 : ℝ) else 0) - 1 / (f j : ℝ))| ≤
      4 * (pilatteVMax ε₁ H J) ^ ((51 / 100 : ℝ) * (J : ℝ)) := by
  intro P
  have hε_2000 : ε₁ ≤ 1 / 2000 := by
    have he : (2000 : ℝ) ≤ Real.exp 1201 := by
      have h2 := Real.pow_div_factorial_le_exp (1201 : ℝ) (by norm_num) 2
      have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hfac] at h2; linarith
    exact hε_small.trans (by rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) he)
  have hH200 : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε₁)))).trans hH
  have hP := pilatte_subselection_primeFamily hε (by linarith) hH200 hJ0 hJ id strictMono_id
  have hExp_ge1 : (1 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hh_rpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hN_ge4h : 4 * (h : ℝ) ≤ N := by nlinarith
  have hN_pos : 0 < N := by linarith
  have hflN_ge : h ≤ ⌊N⌋₊ := Nat.le_floor (by linarith)
  -- For each residue class `a ∈ range h`, define exact `m`-interval `[m_lo a, m_hi a]`
  let m_lo : ℕ → ℕ := fun a => (⌊N⌋₊ - a) / h + 1
  let m_hi : ℕ → ℕ := fun a => (⌊2 * N⌋₊ - a) / h
  -- Split the `n`-sum mod `h`
  have hsplit_n : ∀ f ∈ Fintype.piFinset P,
      ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
          ∏ j : Fin J, ((if f j ∣ n then (1 : ℝ) else 0) - 1 / (f j : ℝ)) =
      ∑ a ∈ Finset.range h, ∑ m ∈ Finset.Icc (m_lo a : ℤ) (m_hi a : ℤ),
        (if 0 ≤ m then (ArithmeticFunction.moebius (h * m.toNat + a) : ℝ) else 0) *
        (if 0 ≤ m + ((∏ j : Fin J, f j : ℕ) : ℤ) then
          (ArithmeticFunction.moebius (h * (m + ((∏ j : Fin J, f j : ℕ) : ℤ)).toNat + a) : ℝ) else 0) *
        ∏ j : Fin J, centeredShiftFactor (f j) (-(a : ℤ) * Nat.gcdA h (f j)) m := fun f hf => by
    have hpart_Ioc : ∀ F : ℕ → ℝ,
        ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, F n =
        ∑ a ∈ Finset.range h, ∑ m ∈ Finset.Icc (m_lo a) (m_hi a), F (h * m + a) := fun F => by
      have hbi : Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ =
          (Finset.range h).biUnion (fun a => (Finset.Icc (m_lo a) (m_hi a)).image (fun m => h * m + a)) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨n % h, Nat.mod_lt n hh, n / h, ⟨?_, ?_⟩, ?_⟩
          · dsimp only [m_lo]
            have ha_le : n % h ≤ ⌊N⌋₊ := (Nat.mod_lt n hh).le.trans hflN_ge
            have hlt : ⌊N⌋₊ - n % h < (n / h) * h := by
              have hdm := Nat.div_add_mod n h; rw [mul_comm] at hdm; omega
            have hdiv := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt)
            omega
          · dsimp only [m_hi]
            have hle : (n / h) * h ≤ ⌊2 * N⌋₊ - n % h := by
              have hdm := Nat.div_add_mod n h; rw [mul_comm] at hdm; omega
            exact (Nat.le_div_iff_mul_le hh).mpr hle
          · exact Nat.div_add_mod n h
        · rintro ⟨a, ha, m, ⟨h1, h2⟩, rfl⟩
          have ha_le : a ≤ ⌊N⌋₊ := ha.le.trans hflN_ge
          have ha_le2 : a ≤ ⌊2 * N⌋₊ := ha_le.trans (Nat.floor_mono (by linarith))
          have hlo : ⌊N⌋₊ < h * m + a := by
            dsimp only [m_lo] at h1
            have hlt : (⌊N⌋₊ - a) / h < m := by omega
            have hmul := (Nat.div_lt_iff_lt_mul hh).mp hlt
            rw [mul_comm] at hmul; omega
          have hhi : h * m + a ≤ ⌊2 * N⌋₊ := by
            dsimp only [m_hi] at h2
            have hmul := (Nat.le_div_iff_mul_le hh).mp h2
            rw [mul_comm] at hmul; omega
          exact ⟨hlo, hhi⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range h : Set ℕ)
          (fun a => (Finset.Icc (m_lo a) (m_hi a)).image (fun m => h * m + a)) := by
        intro a₁ ha₁ a₂ ha₂ hne
        refine Finset.disjoint_left.mpr fun n h1 h2 => ?_
        obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨m₂, _, heq⟩ := Finset.mem_image.mp h2
        have hmod1 : (h * m₁ + a₁) % h = a₁ := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp ha₁)]
        have hmod2 : (h * m₂ + a₂) % h = a₂ := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp ha₂)]
        exact hne (by rw [← hmod1, ← hmod2, heq])
      rw [hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun m₁ _ m₂ _ heq => Nat.eq_of_mul_eq_mul_left hh (by omega))]
    rw [hpart_Ioc]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_bij (fun (m : ℕ) _ => (m : ℤ))
      (fun m hm => Finset.mem_Icc.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp hm).1,
        by exact_mod_cast (Finset.mem_Icc.mp hm).2⟩)
      (fun _ _ _ _ h => Int.ofNat.inj h)
      (fun m hm => ⟨m.toNat, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
        by have := (Finset.mem_Icc.mp hm).2; omega⟩, by have := (Finset.mem_Icc.mp hm).1; omega⟩)
      (fun m _ => ?_)
    have hnn1 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
    have hnn2 : (0 : ℤ) ≤ (m : ℤ) + ((∏ j : Fin J, f j : ℕ) : ℤ) := by positivity
    simp only [hnn1, hnn2, ↓reduceIte, Int.toNat_natCast]
    have hadd_eq : h * ((m : ℤ) + ((∏ j : Fin J, f j : ℕ) : ℤ)).toNat + a =
        h * m + a + h * ∏ j : Fin J, f j := by
      have htn : ((m : ℤ) + ((∏ j : Fin J, f j : ℕ) : ℤ)).toNat = m + ∏ j : Fin J, f j := by omega
      rw [htn]; ring
    rw [hadd_eq]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold centeredShiftFactor
    congr 1
    have hp_pr := (hP.1 j (f j) (Fintype.mem_piFinset.mp hf j)).1
    have hp_gt : pilatteH0 ε₁ H < (f j : ℝ) := (hP.1 j (f j) (Fintype.mem_piFinset.mp hf j)).2.1
    have hh_lt_p : h < f j := by exact_mod_cast hh_lt.trans hp_gt
    have hcop : Nat.Coprime h (f j) := (hp_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh hh_lt_p)).symm
    have hdvd_iff : f j ∣ h * m + a ↔ (f j : ℤ) ∣ (m : ℤ) - (-(a : ℤ) * Nat.gcdA h (f j)) := by
      have hbez : (1 : ℤ) = (h : ℤ) * Nat.gcdA h (f j) + (f j : ℤ) * Nat.gcdB h (f j) := by
        have := Nat.gcd_eq_gcd_ab h (f j); rwa [hcop.gcd_eq_one, Nat.cast_one] at this
      have hrel : (h : ℤ) * ((m : ℤ) - (-(a : ℤ) * Nat.gcdA h (f j))) - ((h * m + a : ℕ) : ℤ) =
          -(a : ℤ) * (f j : ℤ) * Nat.gcdB h (f j) := by
        push_cast; linear_combination -(a : ℤ) * hbez
      rw [← Int.natCast_dvd_natCast]
      constructor
      · intro hd
        have hd_mul : (f j : ℤ) ∣ (h : ℤ) * ((m : ℤ) - (-(a : ℤ) * Nat.gcdA h (f j))) := by
          have hd2 : (f j : ℤ) ∣ -(a : ℤ) * (f j : ℤ) * Nat.gcdB h (f j) :=
            ⟨-(a : ℤ) * Nat.gcdB h (f j), by ring⟩
          have heq : (h : ℤ) * ((m : ℤ) - (-(a : ℤ) * Nat.gcdA h (f j))) =
              ((h * m + a : ℕ) : ℤ) + (-(a : ℤ) * (f j : ℤ) * Nat.gcdB h (f j)) := by linarith
          rw [heq]; exact dvd_add hd hd2
        exact IsCoprime.dvd_of_dvd_mul_left (Nat.isCoprime_iff_coprime.mpr hcop.symm) hd_mul
      · intro hd
        have hd2 : (f j : ℤ) ∣ -(a : ℤ) * (f j : ℤ) * Nat.gcdB h (f j) :=
          ⟨-(a : ℤ) * Nat.gcdB h (f j), by ring⟩
        have heq : ((h * m + a : ℕ) : ℤ) =
            (h : ℤ) * ((m : ℤ) - (-(a : ℤ) * Nat.gcdA h (f j))) -
            (-(a : ℤ) * (f j : ℤ) * Nat.gcdB h (f j)) := by linarith
        rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd _) hd2
    simp only [hdvd_iff]
  -- Swap `∑ f` and `∑ a`, then apply `tt25_pilatte_decoupling_thm33_piFinset` for each `a ∈ range h`
  have hswap : (∑ f ∈ Fintype.piFinset P, c (∏ j : Fin J, f j) *
        ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
            ∏ j : Fin J, ((if f j ∣ n then (1 : ℝ) else 0) - 1 / (f j : ℝ))) =
      ∑ a ∈ Finset.range h, ∑ f ∈ Fintype.piFinset P, c (∏ j : Fin J, f j) *
        ∑ m ∈ Finset.Icc (m_lo a : ℤ) (m_hi a : ℤ),
          (if 0 ≤ m then (ArithmeticFunction.moebius (h * m.toNat + a) : ℝ) else 0) *
          (if 0 ≤ m + ((∏ j : Fin J, f j : ℕ) : ℤ) then
            (ArithmeticFunction.moebius (h * (m + ((∏ j : Fin J, f j : ℕ) : ℤ)).toNat + a) : ℝ) else 0) *
          ∏ j : Fin J, centeredShiftFactor (f j) (-(a : ℤ) * Nat.gcdA h (f j)) m := by
    have h1 : ∀ f ∈ Fintype.piFinset P,
        c (∏ j : Fin J, f j) *
          ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
              ∏ j : Fin J, ((if f j ∣ n then (1 : ℝ) else 0) - 1 / (f j : ℝ)) =
        ∑ a ∈ Finset.range h, c (∏ j : Fin J, f j) *
          ∑ m ∈ Finset.Icc (m_lo a : ℤ) (m_hi a : ℤ),
            (if 0 ≤ m then (ArithmeticFunction.moebius (h * m.toNat + a) : ℝ) else 0) *
            (if 0 ≤ m + ((∏ j : Fin J, f j : ℕ) : ℤ) then
              (ArithmeticFunction.moebius (h * (m + ((∏ j : Fin J, f j : ℕ) : ℤ)).toNat + a) : ℝ) else 0) *
            ∏ j : Fin J, centeredShiftFactor (f j) (-(a : ℤ) * Nat.gcdA h (f j)) m := fun f hf => by
      rw [hsplit_n f hf, Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hclass_bd : ∀ a ∈ Finset.range h,
      |∑ f ∈ Fintype.piFinset P, c (∏ j : Fin J, f j) *
        ∑ m ∈ Finset.Icc (m_lo a : ℤ) (m_hi a : ℤ),
          (if 0 ≤ m then (ArithmeticFunction.moebius (h * m.toNat + a) : ℝ) else 0) *
          (if 0 ≤ m + ((∏ j : Fin J, f j : ℕ) : ℤ) then
            (ArithmeticFunction.moebius (h * (m + ((∏ j : Fin J, f j : ℕ) : ℤ)).toNat + a) : ℝ) else 0) *
          ∏ j : Fin J, centeredShiftFactor (f j) (-(a : ℤ) * Nat.gcdA h (f j)) m| ≤
        4 * (pilatteVMax ε₁ H J) ^ ((51 / 100 : ℝ) * (J : ℝ)) * (N / (h : ℝ)) := fun a ha => by
    have ha_lt : a < h := Finset.mem_range.mp ha
    have ha_le : a ≤ ⌊N⌋₊ := ha_lt.le.trans hflN_ge
    have hfl_diff : N - 1 ≤ (⌊2 * N⌋₊ : ℝ) - (⌊N⌋₊ : ℝ) ∧ (⌊2 * N⌋₊ : ℝ) - (⌊N⌋₊ : ℝ) ≤ N + 1 :=
      ⟨by linarith [Nat.floor_le hN_pos.le, Nat.lt_floor_add_one (2 * N)],
       by linarith [Nat.floor_le (show 0 ≤ 2 * N by linarith), Nat.lt_floor_add_one N]⟩
    -- Length bounds on `Finset.Icc (m_lo a : ℤ) (m_hi a : ℤ)`
    have hlo_hi_r : N / (h : ℝ) - 3 ≤ ((m_hi a : ℤ) + 1 - (m_lo a : ℤ) : ℝ) ∧
        ((m_hi a : ℤ) + 1 - (m_lo a : ℤ) : ℝ) ≤ N / (h : ℝ) + 2 := by
      dsimp only [m_lo, m_hi]
      have h1 := Nat.div_add_mod (⌊N⌋₊ - a) h
      have h2 := Nat.div_add_mod (⌊2 * N⌋₊ - a) h
      have hm1 := Nat.mod_lt (⌊N⌋₊ - a) hh
      have hm2 := Nat.mod_lt (⌊2 * N⌋₊ - a) hh
      have ha_le2 : a ≤ ⌊2 * N⌋₊ := ha_le.trans (Nat.floor_mono (by linarith))
      have h1r : (h : ℝ) * (((⌊N⌋₊ - a) / h : ℕ) : ℝ) + (((⌊N⌋₊ - a) % h : ℕ) : ℝ) = (⌊N⌋₊ : ℝ) - (a : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) h1; push_cast [Nat.cast_sub ha_le] at this; linarith
      have h2r : (h : ℝ) * (((⌊2 * N⌋₊ - a) / h : ℕ) : ℝ) + (((⌊2 * N⌋₊ - a) % h : ℕ) : ℝ) = (⌊2 * N⌋₊ : ℝ) - (a : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) h2; push_cast [Nat.cast_sub ha_le2] at this; linarith
      have hm1r : (0 : ℝ) ≤ (((⌊N⌋₊ - a) % h : ℕ) : ℝ) ∧ (((⌊N⌋₊ - a) % h : ℕ) : ℝ) ≤ (h : ℝ) :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast hm1.le⟩
      have hm2r : (0 : ℝ) ≤ (((⌊2 * N⌋₊ - a) % h : ℕ) : ℝ) ∧ (((⌊2 * N⌋₊ - a) % h : ℕ) : ℝ) ≤ (h : ℝ) :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast hm2.le⟩
      have hdiff_h : (h : ℝ) * ((((⌊2 * N⌋₊ - a) / h : ℕ) : ℝ) - (((⌊N⌋₊ - a) / h : ℕ) : ℝ)) =
          ((⌊2 * N⌋₊ : ℝ) - (⌊N⌋₊ : ℝ)) + ((((⌊N⌋₊ - a) % h : ℕ) : ℝ) - (((⌊2 * N⌋₊ - a) % h : ℕ) : ℝ)) := by linarith
      have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one]
      constructor
      · rw [sub_le_iff_le_add, div_le_iff₀ hh_rpos]; nlinarith
      · rw [← sub_le_iff_le_add, le_div_iff₀ hh_rpos]; nlinarith
    have hcard_eq : ((Finset.Icc (m_lo a : ℤ) (m_hi a : ℤ)).card : ℝ) =
        ((m_hi a : ℤ) + 1 - (m_lo a : ℤ) : ℝ) := by
      have hle : (m_lo a : ℤ) ≤ (m_hi a : ℤ) := by
        have : (1 : ℝ) ≤ ((m_hi a : ℤ) + 1 - (m_lo a : ℤ) : ℝ) := by
          have : (4 : ℝ) ≤ N / (h : ℝ) := (le_div_iff₀ hh_rpos).mpr (by linarith)
          linarith
        have : (1 : ℤ) ≤ (m_hi a : ℤ) + 1 - (m_lo a : ℤ) := by exact_mod_cast this
        omega
      rw [Int.card_Icc]; have : 0 ≤ (m_hi a : ℤ) + 1 - (m_lo a : ℤ) := by omega
      exact_mod_cast Int.toNat_of_nonneg this
    have hcard_lo : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤
        ((Finset.Icc (m_lo a : ℤ) (m_hi a : ℤ)).card : ℝ) := by
      rw [hcard_eq]
      have hNh : 4 * Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ N / (h : ℝ) :=
        (le_div_iff₀ hh_rpos).mpr (by linarith)
      linarith
    have hcard_hi : ((Finset.Icc (m_lo a : ℤ) (m_hi a : ℤ)).card : ℝ) ≤ 2 * (N / (h : ℝ)) := by
      rw [hcard_eq]
      have hNh : (4 : ℝ) ≤ N / (h : ℝ) := (le_div_iff₀ hh_rpos).mpr (by linarith)
      linarith
    let g_a : ℤ → ℝ := fun m => if 0 ≤ m then (ArithmeticFunction.moebius (h * m.toNat + a) : ℝ) else 0
    have hga : ∀ m : ℤ, |g_a m| ≤ 1 := fun m => by
      dsimp only [g_a]; split_ifs
      · exact abs_moebius_real_le_one _
      · norm_num
    have hV_ge1 : (1 : ℝ) ≤ pilatteVMax ε₁ H J := (pilatte_VMax_ge_one_and_nonempty hε hε_2000 hH hJ0 hJ).1
    have hdec := tt25_pilatte_decoupling_thm33_piFinset hε hε_small hH hJ0 hJ hJ0 strictMono_id
      (V_bd := pilatteVMax ε₁ H J) le_rfl hc hga (fun p => -(a : ℤ) * Nat.gcdA h p) (Or.inl rfl) hcard_lo
    simp only [id_eq, one_mul] at hdec
    calc _ ≤ 2 * (pilatteVMax ε₁ H J) ^ ((51 / 100 : ℝ) * (J : ℝ)) *
            ((Finset.Icc (m_lo a : ℤ) (m_hi a : ℤ)).card : ℝ) := hdec
      _ ≤ 2 * (pilatteVMax ε₁ H J) ^ ((51 / 100 : ℝ) * (J : ℝ)) * (2 * (N / (h : ℝ))) :=
          mul_le_mul_of_nonneg_left hcard_hi (by positivity)
      _ = 4 * (pilatteVMax ε₁ H J) ^ ((51 / 100 : ℝ) * (J : ℝ)) * (N / (h : ℝ)) := by ring
  rw [hswap, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
  calc (1 / N) * |∑ a ∈ Finset.range h, _|
      ≤ (1 / N) * ∑ a ∈ Finset.range h, |_| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / N) * ∑ _a ∈ Finset.range h, (4 * (pilatteVMax ε₁ H J) ^ ((51 / 100 : ℝ) * (J : ℝ)) * (N / (h : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hclass_bd) (by positivity)
    _ = 4 * (pilatteVMax ε₁ H J) ^ ((51 / 100 : ℝ) * (J : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne', hh_rpos.ne']

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `card_Ioc_dvd_le` at `A = 0, B = 10, p = 3, s = 0`. -/
example : ((Finset.Ioc 0 10).filter (fun m => 3 ∣ m + 0)).card ≤ (10 - 0) / 3 + 1 :=
  card_Ioc_dvd_le 0 10 3 0 (by norm_num)

end BallotBessel.ChowlaShell
