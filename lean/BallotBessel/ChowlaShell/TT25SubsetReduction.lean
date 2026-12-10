/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.CircleMethodPropC1
import BallotBessel.ChowlaShell.TT25DecouplingBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `TT25` §3.3 Non-Empty Subset Reduction (`TT25SubsetReduction`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) reduction of
each non-empty subset term `I ⊆ Fin J` (`I ≠ ∅`) in the `TT25` §3.3 inclusion-exclusion expansion
to `pilatte_prop_c1_mu_signed`:
1. `piFinset_subblock_inj`, `sum_piFinset_subblock_eq`, `sum_piFinset_split_compl`: prime-block
   factorization uniqueness and `(I, Iᶜ)` splitting.
2. `moebius_coprime_defect_le`: coprimality defect `≤ (16 * J / H₀) * N'` when factoring out `d₀`.
3. `nonempty_subset_prop_c1_bound`: combines `(I, Iᶜ)` splitting, exact substitution `n = d₀ * m`,
   coprimality defect, and `pilatte_prop_c1_mu_signed` to give `≤ (C_C1 + 1) * V^J * (log X)^{-c_C1}`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real
open BallotBessel.PilatteWalks
open BallotBessel.PilatteDecoupling
open BallotBessel.ShortExpSum

noncomputable section

/-- Uniqueness of prime-tuple factorization for `Fintype.piFinset (fun j : I => P j.1)`. -/
lemma piFinset_subblock_inj {J : ℕ} {P : Fin J → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (I : Finset (Fin J)) :
    Set.InjOn (fun f : I → ℕ => ∏ j : I, f j) (Fintype.piFinset (fun j : I => P j.1) : Set (I → ℕ)) := by
  intro f₁ hf₁ f₂ hf₂ heq
  have h1 := Fintype.mem_piFinset.mp hf₁
  have h2 := Fintype.mem_piFinset.mp hf₂
  funext j
  have hpr1 := (hP.1 j.1 (f₁ j) (h1 j)).1
  dsimp only at heq
  have hdvd : f₁ j ∣ ∏ k : I, f₂ k := heq ▸ Finset.dvd_prod_of_mem f₁ (Finset.mem_univ j)
  obtain ⟨k, _, hjk⟩ := natPrime_dvd_finset_prod hpr1 hdvd
  have hpr2 := (hP.1 k.1 (f₂ k) (h2 k)).1
  have hpeq : f₁ j = f₂ k := (Nat.prime_dvd_prime_iff_eq hpr1 hpr2).mp hjk
  have hjk_eq : j = k := by
    by_contra hne
    exact Finset.disjoint_left.mp (hP.2.1 j.1 k.1 (Subtype.coe_ne_coe.mpr hne)) (h1 j) (hpeq ▸ h2 k)
  subst hjk_eq; exact hpeq

/-- Exact `Finset.sum` rewrite between `Fintype.piFinset` on `I` and `subblockProducts P I`. -/
lemma sum_piFinset_subblock_eq {J : ℕ} {P : Fin J → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (I : Finset (Fin J)) (F : ℕ → ℝ) :
    ∑ f ∈ Fintype.piFinset (fun j : I => P j.1), F (∏ j : I, f j) =
      ∑ d ∈ subblockProducts P I, F d := by
  unfold subblockProducts
  exact (Finset.sum_image (fun f₁ hf₁ f₂ hf₂ h => piFinset_subblock_inj hP I hf₁ hf₂ h)).symm

/-- Bijection splitting `Fintype.piFinset P` along `(I, Iᶜ)`. -/
lemma sum_piFinset_split_compl {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (F : (Fin J → ℕ) → ℝ) :
    ∑ f ∈ Fintype.piFinset P, F f =
      ∑ f₀ ∈ Fintype.piFinset (fun j : ↥(Iᶜ) => P j.1),
        ∑ f₁ ∈ Fintype.piFinset (fun j : I => P j.1),
          F (fun j => if hj : j ∈ I then f₁ ⟨j, hj⟩ else f₀ ⟨j, Finset.mem_compl.mpr hj⟩) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun f _ => (fun j : ↥(Iᶜ) => f j.1, fun j : I => f j.1))
    (fun f hf => Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp hf j.1,
       Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp hf j.1⟩)
    (fun f₁ _ f₂ _ heq => by
      funext j
      by_cases hj : j ∈ I
      · exact congrFun (congrArg Prod.snd heq) ⟨j, hj⟩
      · exact congrFun (congrArg Prod.fst heq) ⟨j, Finset.mem_compl.mpr hj⟩)
    (fun pq hpq => by
      obtain ⟨h0, h1⟩ := Finset.mem_product.mp hpq
      refine ⟨fun j => if hj : j ∈ I then pq.2 ⟨j, hj⟩ else pq.1 ⟨j, Finset.mem_compl.mpr hj⟩,
        Fintype.mem_piFinset.mpr fun j => by
          by_cases hj : j ∈ I
          · simp only [hj, ↓reduceDIte]; exact Fintype.mem_piFinset.mp h1 ⟨j, hj⟩
          · simp only [hj, ↓reduceDIte]; exact Fintype.mem_piFinset.mp h0 ⟨j, Finset.mem_compl.mpr hj⟩,
        Prod.ext (by funext j; have hnot : j.1 ∉ I := Finset.mem_compl.mp j.2; simp [hnot])
                 (by funext j; simp [j.2])⟩)
    (fun f _ => by congr 1; funext j; by_cases hj : j ∈ I <;> simp [hj])

/-- Coprimality defect bound for replacing `μ(d₀ m) μ(d₀ (m + s))` by `μ(m) μ(m + s)` on `Ioc ⌊N'⌋₊ ⌊2 N'⌋₊`. -/
lemma moebius_coprime_defect_le {J : ℕ} {P : Fin J → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {S : Finset (Fin J)} {f₀ : S → ℕ}
    (hf₀ : ∀ j : S, f₀ j ∈ P j.1) {N' : ℝ} (hH0_pos : 0 < H₀) (hH0_le : H₀ ≤ N') (s : ℕ) :
    let d₀ : ℕ := ∏ j : S, f₀ j
    |∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        ((ArithmeticFunction.moebius (d₀ * m) : ℝ) * (ArithmeticFunction.moebius (d₀ * (m + s)) : ℝ) -
         (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + s) : ℝ))| ≤
      (16 * (J : ℝ) / H₀) * N' := by
  intro d₀
  have hN'_pos : 0 < N' := lt_of_lt_of_le hH0_pos hH0_le
  set I_N := Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊
  set Bad : Finset ℕ := I_N.filter (fun m => ∃ j : S, f₀ j ∣ m ∨ f₀ j ∣ m + s)
  have hzero : ∀ m ∈ I_N, m ∉ Bad →
      (ArithmeticFunction.moebius (d₀ * m) : ℝ) * (ArithmeticFunction.moebius (d₀ * (m + s)) : ℝ) -
      (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + s) : ℝ) = 0 := fun m hm hnot => by
    have hall : ∀ j : S, ¬ (f₀ j ∣ m) ∧ ¬ (f₀ j ∣ m + s) := by
      intro j; by_contra h; push Not at h
      have hbad : ∃ j' : S, f₀ j' ∣ m ∨ f₀ j' ∣ m + s := by
        by_cases hm1 : f₀ j ∣ m
        · exact ⟨j, Or.inl hm1⟩
        · exact ⟨j, Or.inr (h hm1)⟩
      exact hnot (Finset.mem_filter.mpr ⟨hm, hbad⟩)
    let g : Fin J → ℕ := fun j => if hj : j ∈ S then f₀ ⟨j, hj⟩ else 1
    have hprod_eq : ∏ j ∈ S, g j = d₀ := by
      dsimp only [d₀]; rw [← Finset.prod_attach S g]
      exact Finset.prod_congr rfl fun j _ => by simp [g, j.2]
    have hgP : ∀ j ∈ S, g j ∈ P j := fun j hj => by simp only [g, hj, ↓reduceDIte]; exact hf₀ ⟨j, hj⟩
    have hgm : ∀ j ∈ S, ¬ (g j ∣ m) := fun j hj => by simp only [g, hj, ↓reduceDIte]; exact (hall ⟨j, hj⟩).1
    have hgk : ∀ j ∈ S, ¬ (g j ∣ m + s) := fun j hj => by simp only [g, hj, ↓reduceDIte]; exact (hall ⟨j, hj⟩).2
    have heq := mu_mul_coprime_sq hP hgP hgm hgk
    rw [hprod_eq] at heq; linarith
  have hsum_bad : ∑ m ∈ I_N,
        ((ArithmeticFunction.moebius (d₀ * m) : ℝ) * (ArithmeticFunction.moebius (d₀ * (m + s)) : ℝ) -
         (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + s) : ℝ)) =
      ∑ m ∈ Bad,
        ((ArithmeticFunction.moebius (d₀ * m) : ℝ) * (ArithmeticFunction.moebius (d₀ * (m + s)) : ℝ) -
         (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + s) : ℝ)) := by
    rw [← Finset.sum_subset (s₁ := Bad) (Finset.filter_subset _ I_N)]
    intro m hm hnot; exact hzero m hm hnot
  have hbad_sub : Bad ⊆ (Finset.univ : Finset S).biUnion
      (fun j => I_N.filter (fun m => f₀ j ∣ m + 0) ∪ I_N.filter (fun m => f₀ j ∣ m + s)) := by
    intro m hm
    obtain ⟨hmI, j, hj⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union.mpr ?_⟩
    rcases hj with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hmI, by simpa using h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hmI, h2⟩)
  have hcard_bad : (Bad.card : ℝ) ≤ (8 * (J : ℝ) / H₀) * N' := by
    have hcard_j : ∀ j : S, ((I_N.filter (fun m => f₀ j ∣ m + 0) ∪ I_N.filter (fun m => f₀ j ∣ m + s)).card : ℝ) ≤
        8 * (N' / H₀) := fun j => by
      have hp_pos : 1 ≤ f₀ j := (hP.1 j.1 (f₀ j) (hf₀ j)).1.pos
      have hp_gt : H₀ < (f₀ j : ℝ) := (hP.1 j.1 (f₀ j) (hf₀ j)).2.1
      have h1 := card_Ioc_dvd_le ⌊N'⌋₊ ⌊2 * N'⌋₊ (f₀ j) 0 hp_pos
      have h2 := card_Ioc_dvd_le ⌊N'⌋₊ ⌊2 * N'⌋₊ (f₀ j) s hp_pos
      have hu : (I_N.filter (fun m => f₀ j ∣ m + 0) ∪ I_N.filter (fun m => f₀ j ∣ m + s)).card ≤
          2 * ((⌊2 * N'⌋₊ - ⌊N'⌋₊) / f₀ j + 1) := by
        dsimp only [I_N]; exact (Finset.card_union_le _ _).trans (by omega)
      have hdiv_le : (((⌊2 * N'⌋₊ - ⌊N'⌋₊) / f₀ j : ℕ) : ℝ) ≤ 2 * N' / H₀ := by
        have h1' : (((⌊2 * N'⌋₊ - ⌊N'⌋₊) / f₀ j : ℕ) : ℝ) * (f₀ j : ℝ) ≤ ((⌊2 * N'⌋₊ - ⌊N'⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (⌊2 * N'⌋₊ - ⌊N'⌋₊) (f₀ j)
        have h2' : ((⌊2 * N'⌋₊ - ⌊N'⌋₊ : ℕ) : ℝ) ≤ 2 * N' := by
          have : ⌊2 * N'⌋₊ - ⌊N'⌋₊ ≤ ⌊2 * N'⌋₊ := Nat.sub_le _ _
          exact (by exact_mod_cast this : ((⌊2 * N'⌋₊ - ⌊N'⌋₊ : ℕ) : ℝ) ≤ (⌊2 * N'⌋₊ : ℝ)).trans
            (Nat.floor_le (by linarith))
        have h3' : (((⌊2 * N'⌋₊ - ⌊N'⌋₊) / f₀ j : ℕ) : ℝ) * H₀ ≤ 2 * N' := by
          nlinarith [Nat.cast_nonneg (α := ℝ) ((⌊2 * N'⌋₊ - ⌊N'⌋₊) / f₀ j)]
        exact (le_div_iff₀ hH0_pos).mpr h3'
      have h1_le : (1 : ℝ) ≤ N' / H₀ := (one_le_div hH0_pos).mpr hH0_le
      have hur : ((I_N.filter (fun m => f₀ j ∣ m + 0) ∪ I_N.filter (fun m => f₀ j ∣ m + s)).card : ℝ) ≤
          2 * ((((⌊2 * N'⌋₊ - ⌊N'⌋₊) / f₀ j : ℕ) : ℝ) + 1) := by exact_mod_cast hu
      linarith [show 2 * N' / H₀ = 2 * (N' / H₀) by ring]
    have hnat : Bad.card ≤ ∑ j : S, (I_N.filter (fun m => f₀ j ∣ m + 0) ∪ I_N.filter (fun m => f₀ j ∣ m + s)).card :=
      (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    calc (Bad.card : ℝ)
        ≤ ∑ j : S, ((I_N.filter (fun m => f₀ j ∣ m + 0) ∪ I_N.filter (fun m => f₀ j ∣ m + s)).card : ℝ) := by
          exact_mod_cast hnat
      _ ≤ ∑ _j : S, (8 * (N' / H₀)) := Finset.sum_le_sum fun j _ => hcard_j j
      _ = (S.card : ℝ) * (8 * (N' / H₀)) := by simp
      _ ≤ (J : ℝ) * (8 * (N' / H₀)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ J)) (by positivity)
      _ = (8 * (J : ℝ) / H₀) * N' := by ring
  rw [hsum_bad]
  calc |∑ m ∈ Bad, _|
      ≤ ∑ m ∈ Bad, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Bad, (2 : ℝ) := Finset.sum_le_sum fun m _ => by
        have h1 : |(ArithmeticFunction.moebius (d₀ * m) : ℝ) * (ArithmeticFunction.moebius (d₀ * (m + s)) : ℝ)| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_moebius_real_le_one (d₀ * m), abs_moebius_real_le_one (d₀ * (m + s)),
            abs_nonneg (ArithmeticFunction.moebius (d₀ * m) : ℝ), abs_nonneg (ArithmeticFunction.moebius (d₀ * (m + s)) : ℝ)]
        have h2 : |(ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + s) : ℝ)| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_moebius_real_le_one m, abs_moebius_real_le_one (m + s),
            abs_nonneg (ArithmeticFunction.moebius m : ℝ), abs_nonneg (ArithmeticFunction.moebius (m + s) : ℝ)]
        exact (abs_sub _ _).trans (by linarith)
    _ = 2 * (Bad.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 2 * ((8 * (J : ℝ) / H₀) * N') := mul_le_mul_of_nonneg_left hcard_bad (by norm_num)
    _ = (16 * (J : ℝ) / H₀) * N' := by ring

set_option maxHeartbeats 700000 in
/-- **Non-Empty Subset Term Bound (`nonempty_subset_prop_c1_bound`):**
For any nonempty `I : Finset (Fin J)`, reduces the `I`-term of the inclusion-exclusion expansion
directly to a supplied Prop. C.1 bound plus the coprimality defect `16 * J / H₀`. -/
lemma nonempty_subset_prop_c1_bound {ε₁ : ℝ} {H J h : ℕ} {X N C_C1 c_C1 : ℝ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hN_pos : 0 < N) (hCC1_nn : 0 ≤ C_C1) (hH0_le_NdivH : pilatteH0 ε₁ H ≤ N / (H : ℝ))
    (hJ_H0 : 16 * (J : ℝ) / pilatteH0 ε₁ H ≤ (Real.log X) ^ (-c_C1))
    {I : Finset (Fin J)} (_hI : I.Nonempty)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    (hC1 : ∀ (N' : ℝ), N / (H : ℝ) ≤ N' → N' ≤ N → ∀ (c' : ℕ → ℝ), (∀ d, |c' d| ≤ 1) →
      let P : Fin J → Finset ℕ := fun j => pilattePrimeSet ε₁ H J j.1
      |(1 / N') * ∑ d ∈ subblockProducts P I, (c' d / (d : ℝ)) *
        ∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + h * d) : ℝ)| ≤
        C_C1 * (pilatteVMax ε₁ H J) ^ I.card * (Real.log X) ^ (-c_C1)) :
    let P : Fin J → Finset ℕ := fun j => pilattePrimeSet ε₁ H J j.1
    |(1 / N) * ∑ f ∈ Fintype.piFinset P, c (∏ j : Fin J, f j) *
      ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
        ((∏ j ∈ I, (1 : ℝ) / (f j : ℝ)) * (∏ j ∈ Iᶜ, (if f j ∣ n then (1 : ℝ) else 0)))| ≤
      (C_C1 + 1) * (pilatteVMax ε₁ H J) ^ J * (Real.log X) ^ (-c_C1) := by
  intro P
  set V : ℝ := pilatteVMax ε₁ H J
  have hH200 : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε₁)))).trans hH
  have hP := pilatte_subselection_primeFamily hε (by linarith) hH200 hJ0 hJ id strictMono_id
  obtain ⟨_, hne⟩ := pilatte_VMax_ge_one_and_nonempty hε hε_le hH hJ0 hJ
  have hH_rpos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH
  suffices haux : ∀ (Q : Fin J → Finset ℕ), (∀ j : Fin J, Q j = pilattePrimeSet ε₁ H J j.1) →
      PrimeFamily Q (pilatteH0 ε₁ H) (H : ℝ) (pilatteVMax ε₁ H J) →
      (∀ (N' : ℝ), N / (H : ℝ) ≤ N' → N' ≤ N → ∀ (c' : ℕ → ℝ), (∀ d, |c' d| ≤ 1) →
        |(1 / N') * ∑ d ∈ subblockProducts Q I, (c' d / (d : ℝ)) *
          ∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + h * d) : ℝ)| ≤
          C_C1 * (pilatteVMax ε₁ H J) ^ I.card * (Real.log X) ^ (-c_C1)) →
      |(1 / N) * ∑ f ∈ Fintype.piFinset Q, c (∏ j : Fin J, f j) *
        ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
          ((∏ j ∈ I, (1 : ℝ) / (f j : ℝ)) * (∏ j ∈ Iᶜ, (if f j ∣ n then (1 : ℝ) else 0)))| ≤
        (C_C1 + 1) * (pilatteVMax ε₁ H J) ^ J * (Real.log X) ^ (-c_C1) by
    exact haux P (fun _ => rfl) hP hC1
  clear hC1 hP P
  intro P hP_eq hP hC1
  rw [sum_piFinset_split_compl P I, Finset.mul_sum]
  have hterm_f0 : ∀ f₀ ∈ Fintype.piFinset (fun j : ↥(Iᶜ) => P j.1),
      |(1 / N) * ∑ f₁ ∈ Fintype.piFinset (fun j : I => P j.1),
        let f : Fin J → ℕ := fun j => if hj : j ∈ I then f₁ ⟨j, hj⟩ else f₀ ⟨j, Finset.mem_compl.mpr hj⟩
        c (∏ j : Fin J, f j) *
          ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
            ((∏ j ∈ I, (1 : ℝ) / (f j : ℝ)) * (∏ j ∈ Iᶜ, (if f j ∣ n then (1 : ℝ) else 0)))| ≤
        ((1 : ℝ) / ((∏ j : ↥(Iᶜ), f₀ j : ℕ) : ℝ)) * ((C_C1 + 1) * V ^ I.card * (Real.log X) ^ (-c_C1)) := by
    intro f₀ hf₀
    have hf₀_mem := Fintype.mem_piFinset.mp hf₀
    set d₀ : ℕ := ∏ j : ↥(Iᶜ), f₀ j
    have hd₀_pos : 1 ≤ d₀ := Finset.prod_pos fun j _ => (hP.1 j.1 (f₀ j) (hf₀_mem j)).1.pos
    have hd₀_rpos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀_pos
    have hd₀_le_H : (d₀ : ℝ) ≤ (H : ℝ) := by
      let g : Fin J → ℕ := fun j => if hj : j ∈ Iᶜ then f₀ ⟨j, hj⟩ else (hne j).choose
      have hg : ∀ j, g j ∈ P j := fun j => by
        by_cases hj : j ∈ Iᶜ
        · simp only [g, hj, ↓reduceDIte]; exact hf₀_mem ⟨j, hj⟩
        · simp only [g, hj, ↓reduceDIte]; rw [hP_eq j]; exact (hne j).choose_spec
      have hg_pil : ∀ j : Fin J, g j ∈ pilattePrimeSet ε₁ H J j.1 := fun j => by rw [← hP_eq j]; exact hg j
      have hle : d₀ ≤ ∏ j : Fin J, g j := by
        calc d₀ = ∏ j ∈ Iᶜ, g j := by
              rw [← Finset.prod_coe_sort Iᶜ g]; exact Finset.prod_congr rfl fun j _ => by simp only [g, j.2, ↓reduceDIte]
          _ ≤ ∏ j : Fin J, g j :=
              Nat.le_of_dvd (Finset.prod_pos fun j _ => (hP.1 j (g j) (hg j)).1.pos)
                (Finset.prod_dvd_prod_of_subset Iᶜ Finset.univ g (Finset.subset_univ _))
      exact (by exact_mod_cast hle : (d₀ : ℝ) ≤ ((∏ j : Fin J, g j : ℕ) : ℝ)).trans
        (by simpa [Nat.cast_prod] using (pilatte_lemma_2_3_b hε (by linarith) hH200 hJ0 hJ g hg_pil).1.le)
    set N' : ℝ := N / (d₀ : ℝ)
    have hN'_lo : N / (H : ℝ) ≤ N' := div_le_div_of_nonneg_left hN_pos.le hd₀_rpos hd₀_le_H
    have hN'_hi : N' ≤ N := div_le_self hN_pos.le (by exact_mod_cast hd₀_pos)
    have hN'_pos : 0 < N' := div_pos hN_pos hd₀_rpos
    have hH0_le_N' : pilatteH0 ε₁ H ≤ N' := hH0_le_NdivH.trans hN'_lo
    have hrew_f1 : (1 / N) * ∑ f₁ ∈ Fintype.piFinset (fun j : I => P j.1),
          (let f : Fin J → ℕ := fun j => if hj : j ∈ I then f₁ ⟨j, hj⟩ else f₀ ⟨j, Finset.mem_compl.mpr hj⟩
           c (∏ j : Fin J, f j) *
            ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
              (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
              ((∏ j ∈ I, (1 : ℝ) / (f j : ℝ)) * (∏ j ∈ Iᶜ, (if f j ∣ n then (1 : ℝ) else 0)))) =
        ((1 : ℝ) / (d₀ : ℝ)) * ((1 / N') * ∑ d₁ ∈ subblockProducts P I, (c (d₀ * d₁) / (d₁ : ℝ)) *
          ∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius (d₀ * m) : ℝ) * (ArithmeticFunction.moebius (d₀ * (m + h * d₁)) : ℝ)) := by
      have h1 : ∀ f₁ ∈ Fintype.piFinset (fun j : I => P j.1),
          (let f : Fin J → ℕ := fun j => if hj : j ∈ I then f₁ ⟨j, hj⟩ else f₀ ⟨j, Finset.mem_compl.mpr hj⟩
           c (∏ j : Fin J, f j) *
            ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
              (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
              ((∏ j ∈ I, (1 : ℝ) / (f j : ℝ)) * (∏ j ∈ Iᶜ, (if f j ∣ n then (1 : ℝ) else 0)))) =
          (c (d₀ * ∏ j : I, f₁ j) / ((∏ j : I, f₁ j : ℕ) : ℝ)) *
            ∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
              (ArithmeticFunction.moebius (d₀ * m) : ℝ) *
                (ArithmeticFunction.moebius (d₀ * (m + h * ∏ j : I, f₁ j)) : ℝ) := fun f₁ _ => by
        dsimp only
        set f : Fin J → ℕ := fun j => if hj : j ∈ I then f₁ ⟨j, hj⟩ else f₀ ⟨j, Finset.mem_compl.mpr hj⟩
        have hprod_f : ∏ j : Fin J, f j = d₀ * ∏ j : I, f₁ j := by
          rw [← Finset.prod_compl_mul_prod I f]
          congr 1
          · dsimp only [d₀]; rw [← Finset.prod_attach Iᶜ f]
            exact Finset.prod_congr rfl fun j _ => by
              have hnot : j.1 ∉ I := Finset.mem_compl.mp j.2; simp [f, hnot]
          · rw [← Finset.prod_attach I f]
            exact Finset.prod_congr rfl fun j _ => by simp [f, j.2]
        have hinv_I : ∏ j ∈ I, (1 : ℝ) / (f j : ℝ) = (1 : ℝ) / ((∏ j : I, f₁ j : ℕ) : ℝ) := by
          rw [← Finset.prod_coe_sort I (fun j => (1 : ℝ) / (f j : ℝ)), Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun j _ => by simp only [f, j.2, ↓reduceDIte, one_div]
        have hind_Ic : ∀ n : ℕ, ∏ j ∈ Iᶜ, (if f j ∣ n then (1 : ℝ) else 0) = if d₀ ∣ n then (1 : ℝ) else 0 := fun n => by
          rw [← Finset.prod_coe_sort Iᶜ (fun j => if f j ∣ n then (1 : ℝ) else 0)]
          have heq : ∏ j : ↥(Iᶜ), (if f j.1 ∣ n then (1 : ℝ) else 0) = ∏ j : ↥(Iᶜ), (if f₀ j ∣ n then (1 : ℝ) else 0) :=
            Finset.prod_congr rfl fun j _ => by have hnot : j.1 ∉ I := Finset.mem_compl.mp j.2; simp [f, hnot]
          rw [heq, ← indicator_prod_dvd_eq_prod hP hf₀_mem n]
        rw [hprod_f, hinv_I]
        have hpull : ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
              (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * (d₀ * ∏ j : I, f₁ j)) : ℝ) *
              (((1 : ℝ) / ((∏ j : I, f₁ j : ℕ) : ℝ)) * (∏ j ∈ Iᶜ, (if f j ∣ n then (1 : ℝ) else 0))) =
            ((1 : ℝ) / ((∏ j : I, f₁ j : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
                ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * (d₀ * ∏ j : I, f₁ j)) : ℝ)) *
                  (if d₀ ∣ n then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by rw [hind_Ic n]; ring
        rw [hpull, sum_Ioc_dvd_eq_sum_Ioc_div hN_pos.le hd₀_pos]
        have hmul_arg : ∀ m : ℕ, d₀ * m + h * (d₀ * ∏ j : I, f₁ j) = d₀ * (m + h * ∏ j : I, f₁ j) := fun m => by ring
        simp_rw [hmul_arg]; ring
      rw [Finset.sum_congr rfl h1,
        sum_piFinset_subblock_eq hP I (fun d₁ => (c (d₀ * d₁) / (d₁ : ℝ)) *
          ∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius (d₀ * m) : ℝ) * (ArithmeticFunction.moebius (d₀ * (m + h * d₁)) : ℝ))]
      have hN_eq : 1 / N = ((1 : ℝ) / (d₀ : ℝ)) * (1 / N') := by dsimp only [N']; field_simp [hN_pos.ne', hd₀_rpos.ne']
      rw [hN_eq, mul_assoc]
    rw [hrew_f1, abs_mul, abs_of_pos (one_div_pos.mpr hd₀_rpos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set Main := (1 / N') * ∑ d₁ ∈ subblockProducts P I, (c (d₀ * d₁) / (d₁ : ℝ)) *
        ∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + h * d₁) : ℝ)
    set Full := (1 / N') * ∑ d₁ ∈ subblockProducts P I, (c (d₀ * d₁) / (d₁ : ℝ)) *
        ∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
          (ArithmeticFunction.moebius (d₀ * m) : ℝ) * (ArithmeticFunction.moebius (d₀ * (m + h * d₁)) : ℝ)
    have hmain_bd : |Main| ≤ C_C1 * V ^ I.card * (Real.log X) ^ (-c_C1) :=
      hC1 N' hN'_lo hN'_hi (fun d₁ => c (d₀ * d₁)) (fun d₁ => hc (d₀ * d₁))
    have hdiff_bd : |Full - Main| ≤ V ^ I.card * (Real.log X) ^ (-c_C1) := by
      have hrew : Full - Main = (1 / N') * ∑ d₁ ∈ subblockProducts P I, (c (d₀ * d₁) / (d₁ : ℝ)) *
          ∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            ((ArithmeticFunction.moebius (d₀ * m) : ℝ) * (ArithmeticFunction.moebius (d₀ * (m + h * d₁)) : ℝ) -
             (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + h * d₁) : ℝ)) := by
        dsimp only [Full, Main]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun d₁ _ => by rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hN'_pos)]
      calc (1 / N') * |∑ d₁ ∈ subblockProducts P I, _|
          ≤ (1 / N') * ∑ d₁ ∈ subblockProducts P I, |_| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / N') * ∑ d₁ ∈ subblockProducts P I, ((1 : ℝ) / (d₁ : ℝ)) * ((16 * (J : ℝ) / pilatteH0 ε₁ H) * N') := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d₁ _ => ?_) (by positivity)
            rw [abs_mul, abs_div, abs_of_nonneg (a := (d₁ : ℝ)) (Nat.cast_nonneg d₁)]
            exact mul_le_mul (div_le_div_of_nonneg_right (hc _) (Nat.cast_nonneg d₁))
              (moebius_coprime_defect_le hP hf₀_mem (Real.exp_pos _) hH0_le_N' (h * d₁)) (abs_nonneg _) (by positivity)
        _ = (∑ d₁ ∈ subblockProducts P I, (1 : ℝ) / (d₁ : ℝ)) * (16 * (J : ℝ) / pilatteH0 ε₁ H) := by
            rw [← Finset.sum_mul]; field_simp [hN'_pos.ne']
        _ ≤ V ^ I.card * (Real.log X) ^ (-c_C1) := by
            have hV_nn : 0 ≤ V := by linarith [(pilatte_VMax_ge_one_and_nonempty hε hε_le hH hJ0 hJ).1]
            have hH0_pos : 0 < pilatteH0 ε₁ H := Real.exp_pos _
            exact mul_le_mul (sum_inv_subblockProducts_le hP I) hJ_H0 (by positivity) (by positivity)
    have htri := abs_add_le Main (Full - Main)
    rw [add_sub_cancel] at htri; linarith
  calc |∑ f₀ ∈ Fintype.piFinset (fun j : ↥(Iᶜ) => P j.1), _|
      ≤ ∑ f₀ ∈ Fintype.piFinset (fun j : ↥(Iᶜ) => P j.1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ f₀ ∈ Fintype.piFinset (fun j : ↥(Iᶜ) => P j.1),
          ((1 : ℝ) / ((∏ j : ↥(Iᶜ), f₀ j : ℕ) : ℝ)) * ((C_C1 + 1) * V ^ I.card * (Real.log X) ^ (-c_C1)) :=
        Finset.sum_le_sum hterm_f0
    _ = (∑ d₀ ∈ subblockProducts P Iᶜ, (1 : ℝ) / (d₀ : ℝ)) * ((C_C1 + 1) * V ^ I.card * (Real.log X) ^ (-c_C1)) := by
        rw [← Finset.sum_mul, sum_piFinset_subblock_eq hP Iᶜ (fun d => (1 : ℝ) / (d : ℝ))]
    _ ≤ V ^ Iᶜ.card * ((C_C1 + 1) * V ^ I.card * (Real.log X) ^ (-c_C1)) := by
        refine mul_le_mul_of_nonneg_right (sum_inv_subblockProducts_le hP Iᶜ) ?_
        have hV_nn : 0 ≤ V := by linarith [(pilatte_VMax_ge_one_and_nonempty hε hε_le hH hJ0 hJ).1]
        have hH0_pos : 0 < pilatteH0 ε₁ H := Real.exp_pos _
        have hL_nn : 0 ≤ (Real.log X) ^ (-c_C1) := le_trans (by positivity) hJ_H0
        positivity
    _ = (C_C1 + 1) * V ^ J * (Real.log X) ^ (-c_C1) := by
        have hcard_add : Iᶜ.card + I.card = J := by
          have h1 := Finset.card_compl_add_card I
          simpa only [Fintype.card_fin] using h1
        have hpow : V ^ Iᶜ.card * V ^ I.card = V ^ J := by rw [← pow_add, hcard_add]
        calc V ^ Iᶜ.card * ((C_C1 + 1) * V ^ I.card * (Real.log X) ^ (-c_C1))
            = (C_C1 + 1) * (V ^ Iᶜ.card * V ^ I.card) * (Real.log X) ^ (-c_C1) := by ring
          _ = (C_C1 + 1) * V ^ J * (Real.log X) ^ (-c_C1) := by rw [hpow]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `sum_piFinset_split_compl` on `Fin 1`, `I = ∅`. -/
example :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin 1 => ({2} : Finset ℕ)), (f 0 : ℝ) =
      ∑ f₀ ∈ Fintype.piFinset (fun _ : ↥((∅ : Finset (Fin 1))ᶜ) => ({2} : Finset ℕ)),
        ∑ f₁ ∈ Fintype.piFinset (fun _ : (∅ : Finset (Fin 1)) => ({2} : Finset ℕ)),
          ((if hj : (0 : Fin 1) ∈ (∅ : Finset (Fin 1)) then f₁ ⟨0, hj⟩
            else f₀ ⟨0, Finset.mem_compl.mpr hj⟩ : ℕ) : ℝ) :=
  sum_piFinset_split_compl _ ∅ (fun f => (f 0 : ℝ))

end BallotBessel.ChowlaShell
