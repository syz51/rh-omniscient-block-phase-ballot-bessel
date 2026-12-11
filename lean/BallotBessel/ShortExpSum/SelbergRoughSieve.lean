/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart4
import BallotBessel.ShortExpSum.SelbergWeights

/-!
# Elementary Selberg Upper-Bound Sieve for `[P, Q]`-Rough Numbers (`SelbergRoughSieve`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) proof of:
1. `selbergG_ge_log_div_log`: `Real.log z / (2 * Real.exp 25 * Real.log P) ≤ selbergG P Q z`.
2. `selberg_rough_count_Ioc` & `selberg_rough_count_dyadic`:
   `((Finset.Ioc A B).filter (fun n => ∀ p ∈ Icc P Q, p.Prime → ¬ p ∣ n)).card ≤ 16 * exp 25 * (B - A) * (log P / log Q)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Real Finset HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

private lemma nat_prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (not_le_of_gt hp.one_lt)
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a t, h⟩
    · obtain ⟨i, hi, hpi⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma sum_image_le_sum_of_nonneg {α : Type*} (s : Finset α)
    (f : α → ℕ) (g : ℕ → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ t.image f
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hg (f a)]
    · rw [Finset.sum_insert hmem]
      linarith

private lemma sum_Icc_inv_ge_log {z : ℕ} (hz : 1 ≤ z) :
    Real.log (z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  have hstep : ∀ n : ℕ, 1 ≤ n → Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [← Real.log_div (by positivity) hn_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n + 1 : ℕ) : ℝ) / (n : ℝ) by positivity)
    have hrew : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']; ring
    linarith
  have htele : ∀ k : ℕ, 1 ≤ k → Real.log ((k + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 k, (1 : ℝ) / (n : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Nat.reduceAdd, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    | succ m hm ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      linarith [hstep (m + 1) (by omega)]
  have hmono : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast Nat.le_succ z)
  exact hmono.trans (htele z hz)

private lemma sum_Icc_inv_sq_le_two (z : ℕ) :
    ∑ t ∈ Finset.Icc 1 z, (1 : ℝ) / (t : ℝ) ^ 2 ≤ 2 := by
  induction z with
  | zero => simp
  | succ k _ =>
    have htele : ∀ m : ℕ, 1 ≤ m →
        ∑ t ∈ Finset.Icc 1 m, (1 : ℝ) / (t : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp; norm_num
      | succ j hj ihj =>
        have hsp : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
        have hdiff : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
          have hrew : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) = 1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hj_pos.ne', (by linarith : (j : ℝ) + 1 ≠ 0)]; ring
          rw [hrew]
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
        linarith
    linarith [htele (k + 1) (by omega), show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]

private lemma sum_smooth_lt_P_inv_le {P z : ℕ} (hP : 2 ≤ P) :
    ∑ a ∈ (Finset.Icc 1 z).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ a → p < P), (1 : ℝ) / (a : ℝ) ≤
      Real.exp 25 * Real.log (P : ℝ) := by
  set Pr := (Finset.Icc 1 (P - 1)).filter Nat.Prime
  set A := (Finset.Icc 1 z).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ a → p < P)
  -- Bound `∑_{a ∈ A} 1/a ≤ ∏_{p ∈ Pr} (∑_{k ≤ z} 1/p^k)` by induction on `Pr`? Even cleaner: `Finset.prod_sum`!
  have hprod_ge : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤
      ∏ p ∈ Pr, (∑ k ∈ Finset.range (z + 1), (1 : ℝ) / ((p : ℝ) ^ k)) := by
    have hind : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
        ∑ a ∈ (Finset.Icc 1 z).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ∈ T), (1 : ℝ) / (a : ℝ) ≤
          ∏ p ∈ T, (∑ k ∈ Finset.range (z + 1), (1 : ℝ) / ((p : ℝ) ^ k)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        have hsub : (Finset.Icc 1 z).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
          intro a ha
          have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
          have hno := (Finset.mem_filter.mp ha).2
          rw [Finset.mem_singleton]
          by_contra hne
          obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd hne
          exact Finset.notMem_empty p (hno p hp hpa)
        calc _ ≤ ∑ a ∈ ({1} : Finset ℕ), (1 : ℝ) / (a : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = 1 := by simp
          _ = _ := by simp
      | @insert q T hqT ih =>
        intro hqT_pr
        have hq_pr : q.Prime := hqT_pr q (Finset.mem_insert_self q T)
        have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => hqT_pr p (Finset.mem_insert_of_mem hp)
        rw [Finset.prod_insert hqT]
        set AT := (Finset.Icc 1 z).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ∈ T)
        set AqT := (Finset.Icc 1 z).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ∈ insert q T)
        have hsplit : ∑ a ∈ AqT, (1 : ℝ) / (a : ℝ) ≤
            (∑ k ∈ Finset.range (z + 1), (1 : ℝ) / ((q : ℝ) ^ k)) * ∑ b ∈ AT, (1 : ℝ) / (b : ℝ) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          have hcov : AqT ⊆ (Finset.range (z + 1) ×ˢ AT).image (fun x => q ^ x.1 * x.2) := by
            intro a ha
            have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
            have haP := (Finset.mem_filter.mp ha).2
            set k := a.factorization q
            have hqk_dvd : q ^ k ∣ a := Nat.ordProj_dvd a q
            set b := a / q ^ k
            have hmul : q ^ k * b = a := Nat.mul_div_cancel' hqk_dvd
            have hk_lt : k < z + 1 := by
              have h1 : q ^ k ≤ a := Nat.le_of_dvd haI.1 hqk_dvd
              have h2 : k < 2 ^ k := Nat.lt_two_pow_self
              have h3 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq_pr.two_le k
              omega
            have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd haI.1 hqk_dvd) (pow_pos hq_pr.pos k)
            have hb_le : b ≤ z := (Nat.le_of_dvd haI.1 ⟨q ^ k, by rw [mul_comm]; exact hmul.symm⟩).trans haI.2
            have hb_ndvd : ¬ q ∣ b := by
              intro hqb
              have hq1 : q ^ (k + 1) ∣ a := by
                rcases hqb with ⟨m, hm⟩
                exact ⟨m, by rw [← hmul, hm, pow_succ]; ring⟩
              have hle := (hq_pr.pow_dvd_iff_le_factorization (by omega : a ≠ 0)).mp hq1
              dsimp only [k] at hle; omega
            have hbAT : b ∈ AT := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩, fun p hp hpb => by
              have hpa : p ∣ a := hpb.trans ⟨q ^ k, by rw [mul_comm]; exact hmul.symm⟩
              rcases Finset.mem_insert.mp (haP p hp hpa) with rfl | hpT
              · exact absurd hpb hb_ndvd
              · exact hpT⟩
            exact Finset.mem_image.mpr ⟨(k, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt, hbAT⟩, hmul⟩
          calc ∑ a ∈ AqT, (1 : ℝ) / (a : ℝ)
              ≤ ∑ a ∈ (Finset.range (z + 1) ×ˢ AT).image (fun x : ℕ × ℕ => q ^ x.1 * x.2), (1 : ℝ) / (a : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
            _ ≤ ∑ x ∈ Finset.range (z + 1) ×ˢ AT, (1 : ℝ) / ((q ^ x.1 * x.2 : ℕ) : ℝ) :=
                sum_image_le_sum_of_nonneg (Finset.range (z + 1) ×ˢ AT)
                  (fun x : ℕ × ℕ => q ^ x.1 * x.2) (fun a => (1 : ℝ) / (a : ℝ)) (fun _ => by positivity)
            _ = ∑ x ∈ Finset.range (z + 1) ×ˢ AT, ((1 : ℝ) / ((q : ℝ) ^ x.1)) * ((1 : ℝ) / (x.2 : ℝ)) := by
                refine Finset.sum_congr rfl fun x _ => by
                  rw [Nat.cast_mul, Nat.cast_pow, one_div_mul_one_div]
        exact hsplit.trans (mul_le_mul_of_nonneg_left (ih hT_pr) (Finset.sum_nonneg fun _ _ => by positivity))
    have hA_eq : A = (Finset.Icc 1 z).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ∈ Pr) := by
      ext a; simp only [A, Pr, Finset.mem_filter, Finset.mem_Icc]
      refine and_congr_right fun _ => forall₂_congr fun p hp => forall_congr' fun _ => ?_
      have := hp.one_le
      constructor
      · intro h; exact ⟨⟨by omega, by omega⟩, hp⟩
      · intro h; omega
    rw [hA_eq]
    exact hind Pr fun p hp => (Finset.mem_filter.mp hp).2
  have hgeom : ∏ p ∈ Pr, (∑ k ∈ Finset.range (z + 1), (1 : ℝ) / ((p : ℝ) ^ k)) ≤
      Real.exp (∑ p ∈ Pr, ((1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hinv_lt : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hgeo : ∑ k ∈ Finset.range (z + 1), (1 : ℝ) / ((p : ℝ) ^ k) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
      have hrew : ∑ k ∈ Finset.range (z + 1), (1 : ℝ) / ((p : ℝ) ^ k) =
          ∑ k ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ k :=
        Finset.sum_congr rfl fun k _ => by rw [one_div_pow]
      rw [hrew, geom_sum_eq hinv_lt.ne]
      have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
      rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
      linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)) (z + 1)]
    have hinv_le : (1 - 1 / (p : ℝ))⁻¹ ≤ 1 + 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
      have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
      rw [inv_le_iff_one_le_mul₀ hpos]
      have h1 : (1 - 1 / (p : ℝ)) * (1 + 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) =
          1 + (1 / (p : ℝ) ^ 2) * (1 - 2 / (p : ℝ)) := by field_simp [(by linarith : (p : ℝ) ≠ 0)]; ring
      rw [mul_comm, h1]
      have h2 : 0 ≤ 1 - 2 / (p : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hp2
      nlinarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 by positivity]
    exact hgeo.trans (hinv_le.trans (by linarith [Real.add_one_le_exp ((1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2)]))
  have hsum_sq : ∑ p ∈ Pr, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
    have hsub : Pr ⊆ Finset.Icc 2 (P - 1) := fun p hp => by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.two_le, h1.2⟩
    calc ∑ p ∈ Pr, (2 : ℝ) / (p : ℝ) ^ 2
        = 2 * ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * ∑ n ∈ Finset.Icc 2 (P - 1), (1 : ℝ) / (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hle := sum_Icc_inv_sq_le_two (P - 1)
          have hP2 : 1 ≤ P - 1 := by omega
          have hsp : Finset.Icc 1 (P - 1) = insert 1 (Finset.Icc 2 (P - 1)) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)] at hle
          simp only [Nat.cast_one, one_pow, div_one] at hle; linarith
      _ = 2 := by ring
  by_cases hP4 : 4 ≤ P
  · have hmert := (abs_le.mp (mertens_second_approx (X := (P : ℝ)) (by exact_mod_cast hP4))).2
    rw [Nat.floor_natCast] at hmert
    have hsubP : Pr ⊆ (Finset.Icc 1 P).filter Nat.Prime := fun p hp => by
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_Icc.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.1, by omega⟩, h1.2⟩
    have hsum1 : ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (P : ℝ)) + 22 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsubP fun _ _ _ => by positivity).trans (by linarith)
    have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
    have hexp_le : Real.exp (∑ p ∈ Pr, ((1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2)) ≤ Real.exp 25 * Real.log (P : ℝ) := by
      rw [Finset.sum_add_distrib]
      calc Real.exp ((∑ p ∈ Pr, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ Pr, (2 : ℝ) / (p : ℝ) ^ 2)
          ≤ Real.exp (Real.log (Real.log (P : ℝ)) + 25) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 25 * Real.log (P : ℝ) := by rw [Real.exp_add, Real.exp_log hlogP_pos]; ring
    exact hprod_ge.trans (hgeom.trans hexp_le)
  · have hPr_sub : Pr ⊆ {2} := fun p hp => by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have := (Finset.mem_filter.mp hp).2.two_le
      simp only [Finset.mem_singleton]; omega
    have hsum_small : ∑ p ∈ Pr, ((1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2) ≤ 1 := by
      calc _ ≤ ∑ p ∈ ({2} : Finset ℕ), ((1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPr_sub fun _ _ _ => by positivity
        _ = 1 := by norm_num
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (P : ℝ) := by
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (h2.trans (by exact_mod_cast hP))
    have hexp_sm : Real.exp 1 ≤ Real.exp 25 * (1 / 2 : ℝ) := by
      have h24 : (2 : ℝ) ≤ Real.exp 24 := by linarith [Real.add_one_le_exp (24 : ℝ)]
      have hmul := mul_le_mul_of_nonneg_left h24 (Real.exp_pos 1).le
      rw [← Real.exp_add] at hmul; norm_num at hmul; linarith
    exact hprod_ge.trans (hgeom.trans ((Real.exp_le_exp.mpr hsum_small).trans
      (hexp_sm.trans (mul_le_mul_of_nonneg_left hlog2_ge (Real.exp_pos 25).le))))

/-- Lower bound `selbergG P Q z ≥ Real.log z / (2 * Real.exp 25 * Real.log P)` for `2 ≤ P ≤ z ≤ Q`. -/
lemma selbergG_ge_log_div_log {P Q z : ℕ} (hP : 2 ≤ P) (hPz : P ≤ z) (hzQ : z ≤ Q) :
    Real.log (z : ℝ) / (2 * Real.exp 25 * Real.log (P : ℝ)) ≤ selbergG P Q z := by
  have hz1 : 1 ≤ z := by omega
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  set A := (Finset.Icc 1 z).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ a → p < P)
  set S := smoothSet P Q z
  set T := Finset.Icc 1 z
  have hfac : ∀ n ∈ Finset.Icc 1 z, ∃ x ∈ (A ×ˢ S) ×ˢ T, x.1.1 * x.1.2 * x.2 ^ 2 = n := by
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hn_le : n ≤ z := (Finset.mem_Icc.mp hn).2
    let a : ℕ := ∏ p ∈ n.factorization.support.filter (· < P), p ^ (n.factorization p)
    let b : ℕ := ∏ p ∈ n.factorization.support.filter (fun p => ¬ p < P), p ^ (n.factorization p)
    have hab : a * b = n := by
      dsimp only [a, b]
      rw [Finset.prod_filter_mul_prod_filter_not]
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn_pos.ne'
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hab; omega
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hab; omega
    have ha_le : a ≤ z := (Nat.le_of_dvd hn_pos ⟨b, hab.symm⟩).trans hn_le
    have hb_le : b ≤ z := (Nat.le_of_dvd hn_pos ⟨a, by rw [mul_comm]; exact hab.symm⟩).trans hn_le
    let s : ℕ := ∏ p ∈ b.factorization.support.filter (fun p => b.factorization p % 2 = 1), p
    let t : ℕ := ∏ p ∈ b.factorization.support, p ^ (b.factorization p / 2)
    have hst : s * t ^ 2 = b := by
      have ht2 : t ^ 2 = ∏ p ∈ b.factorization.support, p ^ (2 * (b.factorization p / 2)) := by
        dsimp only [t]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
      have hs' : s = ∏ p ∈ b.factorization.support, p ^ (b.factorization p % 2) := by
        dsimp only [s]
        rw [← Finset.prod_filter_mul_prod_filter_not b.factorization.support (fun p => b.factorization p % 2 = 1)]
        have h1 : ∏ p ∈ b.factorization.support.filter (fun p => b.factorization p % 2 = 1), p ^ (b.factorization p % 2) =
            ∏ p ∈ b.factorization.support.filter (fun p => b.factorization p % 2 = 1), p :=
          Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2, pow_one]
        have h2 : ∏ p ∈ b.factorization.support.filter (fun p => ¬ b.factorization p % 2 = 1), p ^ (b.factorization p % 2) = 1 :=
          Finset.prod_eq_one fun p hp => by
            have h0 : b.factorization p % 2 = 0 := by have := (Finset.mem_filter.mp hp).2; omega
            rw [h0, pow_zero]
        rw [h1, h2, mul_one]
      rw [hs', ht2, ← Finset.prod_mul_distrib]
      calc ∏ p ∈ b.factorization.support, p ^ (b.factorization p % 2) * p ^ (2 * (b.factorization p / 2))
          = ∏ p ∈ b.factorization.support, p ^ (b.factorization p) :=
            Finset.prod_congr rfl fun p _ => by rw [← pow_add]; congr 1; omega
        _ = b := by simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hb_pos.ne'
    have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hst; omega
    have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hst; simp at hst; omega
    have hs_le : s ≤ z := (Nat.le_of_dvd hb_pos ⟨t ^ 2, hst.symm⟩).trans hb_le
    have ht_le : t ≤ z := by
      have ht2 : t ^ 2 ≤ z := (Nat.le_of_dvd hb_pos ⟨s, by rw [mul_comm]; exact hst.symm⟩).trans hb_le
      nlinarith
    have haA : a ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, fun p hp hpa => ?_⟩
      obtain ⟨q, hq, hpdq⟩ := nat_prime_dvd_finset_prod hp hpa
      have hqr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqr).mp (hp.dvd_of_dvd_pow hpdq)
      exact hpq ▸ (Finset.mem_filter.mp hq).2
    have hb_pr : ∀ p : ℕ, p.Prime → p ∣ b → P ≤ p ∧ p ≤ Q := by
      intro p hp hpb
      obtain ⟨q, hq, hpdq⟩ := nat_prime_dvd_finset_prod hp hpb
      have hqr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqr).mp (hp.dvd_of_dvd_pow hpdq)
      have hgeP : P ≤ p := by have := (Finset.mem_filter.mp hq).2; omega
      have hleQ : p ≤ Q := ((Nat.le_of_dvd hb_pos hpb).trans hb_le).trans hzQ
      exact ⟨hgeP, hleQ⟩
    have hs_sq : Squarefree s := by
      -- A product of distinct primes is squarefree by induction on finsets of primes!
      have hprod_sq : ∀ (U : Finset ℕ), (∀ q ∈ U, q.Prime) → Squarefree (∏ q ∈ U, q) := by
        intro U
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | @insert q U hqU ih =>
          intro hU
          have hq : q.Prime := hU q (Finset.mem_insert_self q U)
          have hU' : ∀ r ∈ U, r.Prime := fun r hr => hU r (Finset.mem_insert_of_mem hr)
          rw [Finset.prod_insert hqU]
          have hcop : Nat.Coprime q (∏ r ∈ U, r) := hq.coprime_iff_not_dvd.mpr fun hdvd => by
            obtain ⟨r, hr, hqr⟩ := nat_prime_dvd_finset_prod hq hdvd
            have := (Nat.prime_dvd_prime_iff_eq hq (hU' r hr)).mp hqr
            exact hqU (this ▸ hr)
          exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, ih hU'⟩
      exact hprod_sq _ fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hsS : s ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩, hs_sq,
        fun p hp hps => hb_pr p hp (hps.trans ⟨t ^ 2, hst.symm⟩)⟩
    refine ⟨((a, s), t), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨haA, hsS⟩, Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩⟩, ?_⟩
    dsimp only; rw [mul_assoc, hst, hab]
  have hsum_le : ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) ≤
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * (∑ t ∈ T, (1 : ℝ) / (t : ℝ) ^ 2) := by
    have hprod_eq : (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * (∑ t ∈ T, (1 : ℝ) / (t : ℝ) ^ 2) =
        ∑ x ∈ (A ×ˢ S) ×ˢ T, (1 : ℝ) / ((x.1.1 * x.1.2 * x.2 ^ 2 : ℕ) : ℝ) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun x _ => by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, one_div_mul_one_div, one_div_mul_one_div]
    rw [hprod_eq]
    have hcov : Finset.Icc 1 z ⊆ ((A ×ˢ S) ×ˢ T).image (fun x => x.1.1 * x.1.2 * x.2 ^ 2) := by
      intro n hn; obtain ⟨x, hx, hxeq⟩ := hfac n hn; exact Finset.mem_image.mpr ⟨x, hx, hxeq⟩
    calc ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ ((A ×ˢ S) ×ˢ T).image (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ^ 2), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ ∑ x ∈ (A ×ˢ S) ×ˢ T, (1 : ℝ) / ((x.1.1 * x.1.2 * x.2 ^ 2 : ℕ) : ℝ) :=
          sum_image_le_sum_of_nonneg ((A ×ˢ S) ×ˢ T)
            (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ^ 2) (fun a => (1 : ℝ) / (a : ℝ)) (fun _ => by positivity)
  have hS_le_G : ∑ s ∈ S, (1 : ℝ) / (s : ℝ) ≤ selbergG P Q z := by
    unfold selbergG
    refine Finset.sum_le_sum fun s hs => ?_
    have hφ_pos : (0 : ℝ) < (Nat.totient s : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (smoothSet_pos hs)
    exact one_div_le_one_div_of_le hφ_pos (by exact_mod_cast Nat.totient_le s)
  have hA_bd := sum_smooth_lt_P_inv_le (z := z) hP
  have hT_bd := sum_Icc_inv_sq_le_two z
  have hlog_z := sum_Icc_inv_ge_log hz1
  have hcomb : Real.log (z : ℝ) ≤ (2 * Real.exp 25 * Real.log (P : ℝ)) * selbergG P Q z := by
    calc Real.log (z : ℝ)
        ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * (∑ t ∈ T, (1 : ℝ) / (t : ℝ) ^ 2) :=
          hlog_z.trans hsum_le
      _ ≤ (Real.exp 25 * Real.log (P : ℝ)) * selbergG P Q z * 2 := by
          have hnn2 : 0 ≤ ∑ s ∈ S, (1 : ℝ) / (s : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          have hnn3 : 0 ≤ ∑ t ∈ T, (1 : ℝ) / (t : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
          have h12 := mul_le_mul hA_bd hS_le_G hnn2 (by positivity)
          exact mul_le_mul h12 hT_bd hnn3 (mul_nonneg (by positivity) (hnn2.trans hS_le_G))
      _ = (2 * Real.exp 25 * Real.log (P : ℝ)) * selbergG P Q z := by ring
  exact (div_le_iff₀' (mul_pos (mul_pos two_pos (Real.exp_pos 25)) hlogP_pos)).mpr hcomb

private lemma card_Ioc_multiples_le (A B d : ℕ) (hd : 0 < d) (hAB : A ≤ B) :
    (((Finset.Ioc A B).filter (d ∣ ·)).card : ℝ) ≤ ((B - A : ℕ) : ℝ) / (d : ℝ) + 1 ∧
    ((B - A : ℕ) : ℝ) / (d : ℝ) - 1 ≤ (((Finset.Ioc A B).filter (d ∣ ·)).card : ℝ) := by
  have hcard : ((Finset.Ioc A B).filter (d ∣ ·)).card = B / d - A / d := by
    have hbij : (Finset.Ioc A B).filter (d ∣ ·) = (Finset.Ioc (A / d) (B / d)).image (d * ·) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
        exact ⟨k, ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact h1),
          (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact h2)⟩, rfl⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨by have := (Nat.div_lt_iff_lt_mul hd).mp h1; rw [mul_comm] at this; exact this,
          by have := (Nat.le_div_iff_mul_le hd).mp h2; rw [mul_comm] at this; exact this⟩, dvd_mul_right d k⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hd h), Nat.card_Ioc]
  rw [hcard, Nat.cast_sub (Nat.div_le_div_right hAB), Nat.cast_sub hAB]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hA1' : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self A d)
  have hA2' : (A : ℝ) / (d : ℝ) < ((A / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd_pos]
    have h1 := Nat.div_add_mod A d; have h2 := Nat.mod_lt A hd
    have h3 : A < (A / d + 1) * d := by rw [add_mul, one_mul, mul_comm]; omega
    exact_mod_cast (by simpa [add_mul, one_mul] using h3)
  have hB1' : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self B d)
  have hB2' : (B : ℝ) / (d : ℝ) < ((B / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd_pos]
    have h1 := Nat.div_add_mod B d; have h2 := Nat.mod_lt B hd
    have h3 : B < (B / d + 1) * d := by rw [add_mul, one_mul, mul_comm]; omega
    exact_mod_cast (by simpa [add_mul, one_mul] using h3)
  rw [sub_div]
  exact ⟨by linarith, by linarith⟩

/-- **Headline Selberg Upper-Bound Sieve (`selberg_rough_count_Ioc`):**
For any `A ≤ B` with `16 ≤ B - A`, and any `2 ≤ P ≤ Q` with `(Q : ℝ) ≤ ((B - A : ℕ) : ℝ) ^ (1 / 2 : ℝ)`:
`((Finset.Ioc A B).filter (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n)).card`
`≤ (16 * Real.exp 25) * ((B - A : ℕ) : ℝ) * (Real.log P / Real.log Q)`. -/
theorem selberg_rough_count_Ioc {A B P Q : ℕ} (hAB : A ≤ B) (hL : 16 ≤ B - A)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hQL : (Q : ℝ) ≤ ((B - A : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :
    (((Finset.Ioc A B).filter (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n)).card : ℝ) ≤
      (16 * Real.exp 25) * ((B - A : ℕ) : ℝ) * (Real.log (P : ℝ) / Real.log (Q : ℝ)) := by
  set L : ℝ := ((B - A : ℕ) : ℝ)
  have hL_ge16 : 16 ≤ L := by dsimp only [L]; exact_mod_cast hL
  have hL_pos : 0 < L := by linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  by_cases htriv : Q < P ^ 2 ∨ Q < 16
  · have hcard_le : (((Finset.Ioc A B).filter (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n)).card : ℝ) ≤ L := by
      have hc := Finset.card_le_card (Finset.filter_subset
        (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n) (Finset.Ioc A B))
      rw [Nat.card_Ioc] at hc; dsimp only [L]; exact_mod_cast hc
    have hrat : (1 / 4 : ℝ) ≤ Real.log (P : ℝ) / Real.log (Q : ℝ) := by
      rw [le_div_iff₀ hlogQ_pos]
      rcases htriv with hlt | hlt
      · have h1 : Real.log (Q : ℝ) ≤ 2 * Real.log (P : ℝ) := by
          have h2 := Real.log_le_log hQ_pos (by exact_mod_cast hlt.le : (Q : ℝ) ≤ ((P ^ 2 : ℕ) : ℝ))
          rwa [Nat.cast_pow, Real.log_pow] at h2
        linarith
      · have h1 : Real.log (Q : ℝ) ≤ 4 * Real.log (P : ℝ) := by
          have hP4 : (Q : ℝ) ≤ (P : ℝ) ^ (4 : ℕ) := by
            have h24 : (16 : ℕ) ≤ P ^ 4 := by
              calc 16 = 2 ^ 4 := by norm_num
                _ ≤ P ^ 4 := Nat.pow_le_pow_left hP 4
            exact_mod_cast (by omega : Q ≤ P ^ 4)
          have h2 := Real.log_le_log hQ_pos hP4
          rwa [Real.log_pow] at h2
        linarith
    have hexp1 : (1 : ℝ) ≤ Real.exp 25 := Real.one_le_exp (by norm_num)
    calc _ ≤ L := hcard_le
      _ ≤ (16 * Real.exp 25) * L * (1 / 4 : ℝ) := by nlinarith
      _ ≤ (16 * Real.exp 25) * L * (Real.log (P : ℝ) / Real.log (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
  · push Not at htriv
    rcases htriv with ⟨hP2Q, hQ16⟩
    set z : ℕ := ⌊Real.sqrt (Q : ℝ)⌋₊
    have hz_ge_P : P ≤ z := by
      dsimp only [z]; refine Nat.le_floor ?_
      rw [Real.le_sqrt (Nat.cast_nonneg P) (Nat.cast_nonneg Q)]
      exact_mod_cast hP2Q
    have hz_ge4 : 4 ≤ z := by
      dsimp only [z]; refine Nat.le_floor ?_
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg Q)]
      norm_num; exact_mod_cast hQ16
    have hz_sq_le : (z : ℝ) ^ 2 ≤ (Q : ℝ) := by
      have h1 : (z : ℝ) ≤ Real.sqrt (Q : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg z) h1 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg Q)] at h2
    have hz_le_Q : z ≤ Q := by
      have : (z : ℝ) ≤ (Q : ℝ) := by nlinarith [show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast (by omega : 1 ≤ z)]
      exact_mod_cast this
    set S := smoothSet P Q z
    set Rough := (Finset.Ioc A B).filter (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n)
    have hpt : ∀ n ∈ Rough, (1 : ℝ) ≤ (∑ d ∈ S.filter (· ∣ n), selbergLambda P Q z d) ^ 2 := by
      intro n hn
      have hrough := (Finset.mem_filter.mp hn).2
      have hfilt : S.filter (· ∣ n) = {1} := by
        ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdS, hdn⟩
          by_contra hd1
          have hd_pos := smoothSet_pos hdS
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
          exact hrough p (Finset.mem_Icc.mpr (smoothSet_prime_mem hdS hp hpd)) hp (hpd.trans hdn)
        · rintro rfl; exact ⟨one_mem_smoothSet (by omega), one_dvd n⟩
      rw [hfilt, Finset.sum_singleton, selbergLambda_one (by omega), one_pow]
    have hmaj : (Rough.card : ℝ) ≤
        ∑ n ∈ Finset.Ioc A B, (∑ d ∈ S.filter (· ∣ n), selbergLambda P Q z d) ^ 2 := by
      calc (Rough.card : ℝ) = ∑ _n ∈ Rough, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ n ∈ Rough, (∑ d ∈ S.filter (· ∣ n), selbergLambda P Q z d) ^ 2 := Finset.sum_le_sum hpt
        _ ≤ ∑ n ∈ Finset.Ioc A B, (∑ d ∈ S.filter (· ∣ n), selbergLambda P Q z d) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hexpand : ∑ n ∈ Finset.Ioc A B, (∑ d ∈ S.filter (· ∣ n), selbergLambda P Q z d) ^ 2 =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, selbergLambda P Q z d₁ * selbergLambda P Q z d₂ *
          (((Finset.Ioc A B).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) := by
      have hsq : ∀ n ∈ Finset.Ioc A B,
          (∑ d ∈ S.filter (· ∣ n), selbergLambda P Q z d) ^ 2 =
          ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if Nat.lcm d₁ d₂ ∣ n then selbergLambda P Q z d₁ * selbergLambda P Q z d₂ else 0 := fun n _ => by
        rw [sq, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h1 : d₁ ∣ n <;> by_cases h2 : d₂ ∣ n
        · have hlcm : Nat.lcm d₁ d₂ ∣ n := Nat.lcm_dvd h1 h2
          simp [h1, h2, hlcm]
        · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h2 (Nat.lcm_dvd_iff.mp h).2
          simp [h1, h2, hlcm]
        · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 (Nat.lcm_dvd_iff.mp h).1
          simp [h1, h2, hlcm]
        · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 (Nat.lcm_dvd_iff.mp h).1
          simp [h1, h2, hlcm]
      rw [Finset.sum_congr rfl hsq]
      trans (∑ d₁ ∈ S, ∑ n ∈ Finset.Ioc A B, ∑ d₂ ∈ S,
        if Nat.lcm d₁ d₂ ∣ n then selbergLambda P Q z d₁ * selbergLambda P Q z d₂ else 0)
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsplit_le : ∑ d₁ ∈ S, ∑ d₂ ∈ S, selbergLambda P Q z d₁ * selbergLambda P Q z d₂ *
          (((Finset.Ioc A B).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) ≤
        L / selbergG P Q z + (z : ℝ) ^ 2 := by
      have hmain : L * (∑ d₁ ∈ S, ∑ d₂ ∈ S,
          selbergLambda P Q z d₁ * selbergLambda P Q z d₂ / (Nat.lcm d₁ d₂ : ℝ)) = L / selbergG P Q z := by
        rw [selberg_quad_eq_inv_G (by omega)]; ring
      have hdiff : ∑ d₁ ∈ S, ∑ d₂ ∈ S, selbergLambda P Q z d₁ * selbergLambda P Q z d₂ *
            ((((Finset.Ioc A B).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - L / (Nat.lcm d₁ d₂ : ℝ)) ≤
          (z : ℝ) ^ 2 := by
        have hScard : (S.card : ℝ) ≤ (z : ℝ) := by
          have hc : (smoothSet P Q z).card ≤ (Finset.Icc 1 z).card :=
            Finset.card_le_card (Finset.filter_subset _ (Finset.Icc 1 z))
          rw [Nat.card_Icc] at hc; dsimp only [S]; exact_mod_cast (by omega : (smoothSet P Q z).card ≤ z)
        calc _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S, |selbergLambda P Q z d₁ * selbergLambda P Q z d₂ *
                ((((Finset.Ioc A B).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - L / (Nat.lcm d₁ d₂ : ℝ))| :=
              Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => le_abs_self _
          _ ≤ ∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
              rw [abs_mul, abs_mul]
              have h1 := abs_selbergLambda_le_one P Q z d₁
              have h2 := abs_selbergLambda_le_one P Q z d₂
              have h3 : |(((Finset.Ioc A B).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - L / (Nat.lcm d₁ d₂ : ℝ)| ≤ 1 := by
                have hcb := card_Ioc_multiples_le A B (Nat.lcm d₁ d₂)
                  (Nat.lcm_pos (smoothSet_pos hd₁) (smoothSet_pos hd₂)) hAB
                exact abs_le.mpr ⟨by linarith [hcb.2], by linarith [hcb.1]⟩
              have h12 : |selbergLambda P Q z d₁| * |selbergLambda P Q z d₂| ≤ 1 :=
                (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
              exact (mul_le_mul h12 h3 (abs_nonneg _) zero_le_one).trans (by norm_num)
          _ = (S.card : ℝ) ^ 2 := by simp [sq]
          _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hScard 2
      have hrew : ∑ d₁ ∈ S, ∑ d₂ ∈ S, selbergLambda P Q z d₁ * selbergLambda P Q z d₂ *
            (((Finset.Ioc A B).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) =
          L * (∑ d₁ ∈ S, ∑ d₂ ∈ S, selbergLambda P Q z d₁ * selbergLambda P Q z d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
          ∑ d₁ ∈ S, ∑ d₂ ∈ S, selbergLambda P Q z d₁ * selbergLambda P Q z d₂ *
            ((((Finset.Ioc A B).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) - L / (Nat.lcm d₁ d₂ : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d₂ _ => by ring
      linarith
    have hlogz_ge : (1 / 4 : ℝ) * Real.log (Q : ℝ) ≤ Real.log (z : ℝ) := by
      have hz_ge_half : (1 / 2 : ℝ) * Real.sqrt (Q : ℝ) ≤ (z : ℝ) := by
        have h1 : (4 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg Q)]; norm_num; exact_mod_cast hQ16
        linarith [Nat.lt_floor_add_one (Real.sqrt (Q : ℝ))]
      have hQ_ge16 : (16 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ16
      have hQ14 : (Q : ℝ) ^ (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (Q : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have h2le : (2 : ℝ) ≤ (Q : ℝ) ^ (1 / 4 : ℝ) := by
          have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ (Q : ℝ) := by
            linarith [hQ_ge16, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
          have h := Real.rpow_le_rpow (by positivity) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rwa [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        have hsq : (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 4 : ℝ) = (Q : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hQ_pos]; norm_num
        nlinarith [Real.rpow_pos_of_pos hQ_pos (1 / 4 : ℝ)]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hQ_pos _) (hQ14.trans hz_ge_half)
      rwa [Real.log_rpow hQ_pos] at hlog
    have hG_low : Real.log (Q : ℝ) / (8 * Real.exp 25 * Real.log (P : ℝ)) ≤ selbergG P Q z := by
      have h1 := selbergG_ge_log_div_log hP hz_ge_P hz_le_Q
      have h2 : Real.log (Q : ℝ) / (8 * Real.exp 25 * Real.log (P : ℝ)) ≤
          Real.log (z : ℝ) / (2 * Real.exp 25 * Real.log (P : ℝ)) := by
        rw [show Real.log (Q : ℝ) / (8 * Real.exp 25 * Real.log (P : ℝ)) =
          ((1 / 4 : ℝ) * Real.log (Q : ℝ)) / (2 * Real.exp 25 * Real.log (P : ℝ)) by ring]
        exact div_le_div_of_nonneg_right hlogz_ge (by positivity)
      exact h2.trans h1
    have hmain_bd : L / selbergG P Q z ≤ (8 * Real.exp 25) * L * (Real.log (P : ℝ) / Real.log (Q : ℝ)) := by
      calc L / selbergG P Q z
          ≤ L / (Real.log (Q : ℝ) / (8 * Real.exp 25 * Real.log (P : ℝ))) :=
            div_le_div_of_nonneg_left hL_pos.le (by positivity) hG_low
        _ = (8 * Real.exp 25) * L * (Real.log (P : ℝ) / Real.log (Q : ℝ)) := by
            field_simp [hlogQ_pos.ne', hlogP_pos.ne']
    have herr_bd : (z : ℝ) ^ 2 ≤ (8 * Real.exp 25) * L * (Real.log (P : ℝ) / Real.log (Q : ℝ)) := by
      have hQ_logQ : (Q : ℝ) * Real.log (Q : ℝ) ≤ L := by
        have hlogQ_le : Real.log (Q : ℝ) ≤ (Q : ℝ) := (Real.log_le_sub_one_of_pos hQ_pos).trans (by linarith)
        have hQ2_le : (Q : ℝ) ^ 2 ≤ L := by
          have h := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQL 2
          rwa [← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL_pos.le,
            show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
        nlinarith [hQ_pos]
      have hlogP_ge : (1 / 2 : ℝ) ≤ Real.log (P : ℝ) := by
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
            rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (h2.trans (by exact_mod_cast hP))
      have h1 : (Q : ℝ) ≤ L / Real.log (Q : ℝ) := (le_div_iff₀ hlogQ_pos).mpr hQ_logQ
      have hexp1 : (1 : ℝ) ≤ Real.exp 25 := Real.one_le_exp (by norm_num)
      calc (z : ℝ) ^ 2 ≤ (Q : ℝ) := hz_sq_le
        _ ≤ L / Real.log (Q : ℝ) := h1
        _ = 2 * L * ((1 / 2 : ℝ) / Real.log (Q : ℝ)) := by ring
        _ ≤ 2 * L * (Real.log (P : ℝ) / Real.log (Q : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogP_ge hlogQ_pos.le) (by positivity)
        _ ≤ (8 * Real.exp 25) * L * (Real.log (P : ℝ) / Real.log (Q : ℝ)) := by
            have hnn : 0 ≤ L * (Real.log (P : ℝ) / Real.log (Q : ℝ)) := by positivity
            nlinarith
    linarith [hmaj, hexpand, hsplit_le]

/-- Dyadic-interval convenience wrapper for `selberg_rough_count_Ioc`. -/
theorem selberg_rough_count_dyadic {Y : ℝ} {P Q : ℕ} (hY : 32 ≤ Y)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hQY : (Q : ℝ) ≤ (Y / 2) ^ (1 / 2 : ℝ)) :
    (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n)).card : ℝ) ≤
      (32 * Real.exp 25) * Y * (Real.log (P : ℝ) / Real.log (Q : ℝ)) := by
  have hY_pos : 0 < Y := by linarith
  have hAB : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_mono (by linarith)
  have hL_ge : Y / 2 ≤ ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hAB]
    linarith [Nat.floor_le hY_pos.le, Nat.lt_floor_add_one (2 * Y)]
  have hL_le : ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := by
    rw [Nat.cast_sub hAB]
    linarith [Nat.floor_le (show 0 ≤ 2 * Y by linarith), Nat.lt_floor_add_one Y]
  have hL16 : 16 ≤ ⌊2 * Y⌋₊ - ⌊Y⌋₊ := by
    have : (16 : ℝ) ≤ ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hQL : (Q : ℝ) ≤ ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
    hQY.trans (Real.rpow_le_rpow (by positivity) hL_ge (by norm_num))
  have hbd := selberg_rough_count_Ioc hAB hL16 hP hPQ hQL
  have hlog_nn : 0 ≤ Real.log (P : ℝ) / Real.log (Q : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P)))
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q)))
  calc _ ≤ (16 * Real.exp 25) * ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) * (Real.log (P : ℝ) / Real.log (Q : ℝ)) := hbd
    _ ≤ (16 * Real.exp 25) * (2 * Y) * (Real.log (P : ℝ) / Real.log (Q : ℝ)) := by gcongr
    _ = (32 * Real.exp 25) * Y * (Real.log (P : ℝ) / Real.log (Q : ℝ)) := by ring

/-- Concrete non-vacuity witness for `SelbergRoughSieve`. -/
example :
    (((Finset.Ioc 0 100).filter (fun n => ∀ p ∈ Finset.Icc 2 10, p.Prime → ¬ p ∣ n)).card : ℝ) ≤
      (16 * Real.exp 25) * ((100 - 0 : ℕ) : ℝ) * (Real.log (2 : ℝ) / Real.log (10 : ℝ)) :=
  selberg_rough_count_Ioc (A := 0) (B := 100) (P := 2) (Q := 10)
    (by omega) (by omega) (by omega) (by omega) (by
      have h100 : ((100 - 0 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 10 := by
        rw [show ((100 - 0 : ℕ) : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h100]; norm_num)

end BallotBessel.ShortExpSum
