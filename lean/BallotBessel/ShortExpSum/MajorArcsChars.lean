/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HardGapBarrier1.ShellLowerBound.T3D_MatomakiRadziwillPart3

/-!
# Sifted Major-Arc Residue-Class & Phase-Freezing Split (`MajorArcsChars`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`) helper module for `MajorArcs`:
1. `norm_sifted_moebius_residue_sum_le_chars`: residue-class sifted Möbius sum bounded by
   Dirichlet character sums whenever `G (d * m') ↔ G m'` for `d = Nat.gcd r q`.
2. `sifted_major_arc_pointwise_split`: phase-freezing + residue-class splitting for `1_G * μ`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real
open HardGapBarrier1.ShellLowerBound OpenAI.PrimeGaps

namespace BallotBessel.ShortExpSum

private lemma norm_moebius_le_one_ma (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

/-- Sifted residue-class Möbius sum bounded by Dirichlet character sums mod `q` when `G` is
invariant under `d = Nat.gcd r q`. -/
lemma norm_sifted_moebius_residue_sum_le_chars {q r : ℕ} [NeZero q] (hr : r < q)
    (G : ℕ → Prop) (hG_d : ∀ m' : ℕ, G (Nat.gcd r q * m') ↔ G m')
    {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) :
    let d := Nat.gcd r q
    ‖∑ m ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊).filter (fun m => m % q = r),
        (if G m then (ArithmeticFunction.moebius m : ℂ) else 0)‖ ≤
      ∑ χ : DirichletCharacter ℂ q,
        ‖∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
            if G m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ := by
  intro d
  have hq_pos : 0 < q := NeZero.pos q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r hq_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_dvd_r : d ∣ r := Nat.gcd_dvd_left r q
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right r q
  by_cases hsq : Squarefree d
  · set q' : ℕ := q / d
    set r' : ℕ := r / d
    have hq_eq : d * q' = q := Nat.mul_div_cancel' hd_dvd_q
    have hr_eq : d * r' = r := Nat.mul_div_cancel' hd_dvd_r
    have hcop_rq : Nat.Coprime r' q' := Nat.coprime_div_gcd_div_gcd hd_pos
    have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq_pos hd_dvd_q) hd_pos
    have hr'_lt : r' < q' := Nat.lt_of_mul_lt_mul_left (by rw [hr_eq, hq_eq]; exact hr)
    set U : Finset (ZMod q) := Finset.univ.filter (fun u : ZMod q => IsUnit u ∧ u.val % q' = r')
    have hbij : ∑ m ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊).filter (fun m => m % q = r),
          (if G m then (ArithmeticFunction.moebius m : ℂ) else 0) =
        (ArithmeticFunction.moebius d : ℂ) *
          ∑ m' ∈ (Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊).filter (fun m' : ℕ => (m' : ZMod q) ∈ U),
            (if G m' then (ArithmeticFunction.moebius m' : ℂ) else 0) := by
      have hdrop : ∑ m ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊).filter (fun m => m % q = r),
            (if G m then (ArithmeticFunction.moebius m : ℂ) else 0) =
          ∑ m ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊).filter (fun m => m % q = r ∧ Nat.Coprime d (m / d)),
            (if G m then (ArithmeticFunction.moebius m : ℂ) else 0) := by
        symm
        refine Finset.sum_subset (fun m hm => by simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩) (fun m hm hnot => ?_)
        simp only [Finset.mem_filter] at hm hnot
        have hncop : ¬ Nat.Coprime d (m / d) := fun hc => hnot ⟨hm.1, hm.2, hc⟩
        have hd_dvd_m : d ∣ m := by
          have h2 : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
          rw [h2, hm.2]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) hd_dvd_r
        have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd_m
        have hnot_sq : ¬ Squarefree m := fun hsm => by
          have hne1 : Nat.gcd d (m / d) ≠ 1 := hncop
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
          have hp2m : p * p ∣ m := by rw [← hm_eq]; exact mul_dvd_mul (dvd_trans hpd (Nat.gcd_dvd_left _ _)) (dvd_trans hpd (Nat.gcd_dvd_right _ _))
          exact hp.not_isUnit (hsm p hp2m)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp
      rw [hdrop, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
        have hd_dvd_m : d ∣ m := by
          have h2 : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
          rw [h2, hm.2.1]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) hd_dvd_r
        have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd_m
        have hm_cast : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by exact_mod_cast hm_eq.symm
        have hlo : ⌊x / (d : ℝ)⌋₊ < m / d := by
          have hxlt : x < (m : ℝ) := Nat.lt_of_floor_lt hm.1.1; rw [hm_cast] at hxlt
          exact (Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀' hd_posR).mpr hxlt)
        have hhi : m / d ≤ ⌊(x + L) / (d : ℝ)⌋₊ := by
          have hmle : (m : ℝ) ≤ x + L := (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le (by linarith))
          rw [hm_cast] at hmle; exact Nat.le_floor ((le_div_iff₀' hd_posR).mpr hmle)
        have hmod_q' : (m / d) % q' = r' := by
          have h1 : d * ((m / d) % q') = m % q := by rw [← hq_eq, ← Nat.mul_mod_mul_left, hm_eq]
          rw [hm.2.1, ← hr_eq] at h1; exact Nat.eq_of_mul_eq_mul_left hd_pos h1
        have hcop_q : Nat.Coprime (m / d) q := by
          rw [← hq_eq]; exact Nat.Coprime.mul_right hm.2.2.symm (by unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec, hmod_q']; exact hcop_rq)
        refine ⟨⟨hlo, hhi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime (m / d) q).mpr hcop_q, ?_⟩⟩
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [← hq_eq]; exact dvd_mul_left q' d)]; exact hmod_q'
      · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_filter] at hm₁ hm₂
        have hd₁ : d ∣ m₁ := by rw [← Nat.div_add_mod m₁ q, hm₁.2.1]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) hd_dvd_r
        have hd₂ : d ∣ m₂ := by rw [← Nat.div_add_mod m₂ q, hm₂.2.1]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) hd_dvd_r
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
      · intro m' hm'; simp only [Finset.mem_filter, Finset.mem_Ioc, U, Finset.mem_univ, true_and] at hm'
        refine ⟨d * m', ?_, Nat.mul_div_cancel_left m' hd_pos⟩
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        have hm'_lo : x < (d : ℝ) * (m' : ℝ) := (div_lt_iff₀' hd_posR).mp (Nat.lt_of_floor_lt hm'.1.1)
        have hm'_hi : (d : ℝ) * (m' : ℝ) ≤ x + L := (le_div_iff₀' hd_posR).mp ((Nat.cast_le.mpr hm'.1.2).trans (Nat.floor_le (by positivity)))
        have hmod_q' : m' % q' = r' := by
          have h1 := hm'.2.2; rwa [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [← hq_eq]; exact dvd_mul_left q' d)] at h1
        have hmod_q : (d * m') % q = r := by rw [← hq_eq, Nat.mul_mod_mul_left, hmod_q', hr_eq]
        have hcop_d : Nat.Coprime d m' := (((ZMod.isUnit_iff_coprime m' q).mp hm'.2.1).coprime_dvd_right hd_dvd_q).symm
        rw [Nat.mul_div_cancel_left m' hd_pos]
        exact ⟨⟨(Nat.floor_lt hx).mpr (by push_cast; exact hm'_lo), Nat.le_floor (by push_cast; exact hm'_hi)⟩, hmod_q, hcop_d⟩
      · intro m hm; simp only [Finset.mem_filter] at hm
        have hd_dvd_m : d ∣ m := by rw [← Nat.div_add_mod m q, hm.2.1]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) hd_dvd_r
        have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd_m
        have hG_iff : G m ↔ G (m / d) := by
          have h := hG_d (m / d); change G (d * (m / d)) ↔ G (m / d) at h; rwa [hm_eq] at h
        have hmul : ArithmeticFunction.moebius m = ArithmeticFunction.moebius d * ArithmeticFunction.moebius (m / d) := by
          conv_lhs => rw [← hm_eq]; exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hm.2.2
        by_cases hGm : G (m / d)
        · have hGm' : G m := hG_iff.mpr hGm
          simp only [hGm, hGm', ↓reduceIte, hmul]; push_cast; rfl
        · have hGm' : ¬ G m := fun h => hGm (hG_iff.mp h)
          simp only [hGm, hGm', ↓reduceIte, mul_zero]
    rw [hbij, norm_mul]
    have hμd_le : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
    have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
    have hexp : ∑ m' ∈ (Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊).filter (fun m' : ℕ => (m' : ZMod q) ∈ U),
          (if G m' then (ArithmeticFunction.moebius m' : ℂ) else 0) =
        ∑ χ : DirichletCharacter ℂ q,
          (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) *
            ∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
              if G m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0 := by
      have hind : ∀ m' : ℕ,
          (if (m' : ZMod q) ∈ U then (1 : ℂ) else 0) =
            ∑ χ : DirichletCharacter ℂ q, (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) * χ m' := fun m' => by
        have h1 : ∑ χ : DirichletCharacter ℂ q, (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) * χ m' =
            ((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, ∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * χ (m' : ZMod q) := by
          calc _ = ∑ χ : DirichletCharacter ℂ q, ∑ u ∈ U, ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (χ u⁻¹ * χ (m' : ZMod q)) :=
                Finset.sum_congr rfl fun χ _ => by rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            _ = ∑ u ∈ U, ∑ χ : DirichletCharacter ℂ q, ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (χ u⁻¹ * χ (m' : ZMod q)) := Finset.sum_comm
            _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
        rw [h1]
        have h2 : ∑ u ∈ U, ∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * χ (m' : ZMod q) =
            ∑ u ∈ U, if u = (m' : ZMod q) then (q.totient : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu_unit : IsUnit u := (Finset.mem_filter.mp hu).2.1
          exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu_unit (m' : ZMod q)
        rw [h2, Finset.sum_ite_eq']
        split_ifs
        · push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne']
        · simp
      rw [Finset.sum_filter]
      have hrew : ∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
            (if (m' : ZMod q) ∈ U then (if G m' then (ArithmeticFunction.moebius m' : ℂ) else 0) else 0) =
          ∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
            ∑ χ : DirichletCharacter ℂ q, (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) *
              (if G m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0) := by
        refine Finset.sum_congr rfl fun m' _ => ?_
        have h1 : (if (m' : ZMod q) ∈ U then (if G m' then (ArithmeticFunction.moebius m' : ℂ) else 0) else 0) =
            (if (m' : ZMod q) ∈ U then (1 : ℂ) else 0) * (if G m' then (ArithmeticFunction.moebius m' : ℂ) else 0) := by
          split_ifs <;> simp
        rw [h1, hind m', Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => by split_ifs <;> ring
      rw [hrew, Finset.sum_comm]
      exact Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
    have hcoeff_le1 : ∀ χ : DirichletCharacter ℂ q, ‖((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹‖ ≤ 1 := fun χ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hU_card : (U.card : ℝ) ≤ (q.totient : ℝ) := by
        have hsub : U ⊆ Finset.univ.filter (fun u : ZMod q => IsUnit u) := fun u hu =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
        have hcard_u : (Finset.univ.filter (fun u : ZMod q => IsUnit u)).card = q.totient := by
          rw [← ZMod.card_units_eq_totient]
          refine Finset.card_bij (fun u hu => (Finset.mem_filter.mp hu).2.unit) (fun _ _ => Finset.mem_univ _)
            (fun u₁ _ u₂ _ h => by have := congrArg Units.val h; simpa using this)
            (fun u _ => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by ext; simp⟩)
        exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard_u
      have hsum : ‖∑ u ∈ U, χ u⁻¹‖ ≤ (U.card : ℝ) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ => by
          have : ‖χ u⁻¹‖ ≤ 1 := by
            by_cases hu : IsUnit u⁻¹
            · obtain ⟨v, hv⟩ := hu
              have hpow : χ u⁻¹ ^ Fintype.card (ZMod q)ˣ = 1 := by
                rw [← map_pow, ← hv, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
              have hnorm : ‖χ u⁻¹‖ ^ Fintype.card (ZMod q)ˣ = 1 := by rw [← norm_pow, hpow, norm_one]
              by_contra hgt; push Not at hgt
              have hne : Fintype.card (ZMod q)ˣ ≠ 0 := Fintype.card_ne_zero
              have := one_lt_pow₀ hgt hne; linarith
            · rw [MulChar.map_nonunit _ hu, norm_zero]; exact zero_le_one
          exact this).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]))
      calc (1 / (q.totient : ℝ)) * ‖∑ u ∈ U, χ u⁻¹‖ ≤ (1 / (q.totient : ℝ)) * (q.totient : ℝ) :=
            mul_le_mul_of_nonneg_left (hsum.trans hU_card) (by positivity)
        _ = 1 := one_div_mul_cancel hφ_pos.ne'
    rw [hexp]
    refine (mul_le_of_le_one_left (norm_nonneg _) hμd_le).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_))
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hcoeff_le1 χ)
  · have hzero : ∑ m ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊).filter (fun m => m % q = r),
        (if G m then (ArithmeticFunction.moebius m : ℂ) else 0) = 0 := Finset.sum_eq_zero fun m hm => by
      have hd_dvd_m : d ∣ m := by
        rw [← Nat.div_add_mod m q, (Finset.mem_filter.mp hm).2]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) hd_dvd_r
      have hnot_sq : ¬ Squarefree m := fun hsm => hsq (hsm.squarefree_of_dvd hd_dvd_m)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp
    rw [hzero, norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Pointwise sifted major-arc block splitting bound (`sifted_major_arc_pointwise_split`). -/
lemma sifted_major_arc_pointwise_split {H K q n : ℕ} [NeZero q] {α : ℝ} {a : ℤ} {Q₀ : ℕ}
    (G : ℕ → Prop) (hG_d : ∀ d m' : ℕ, 1 ≤ d → d ≤ q → (G (d * m') ↔ G m'))
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hKL : 1 ≤ H / K)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * (H : ℝ))) :
    let L : ℕ := H / K
    ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
        (if G (n + h) then (ArithmeticFunction.moebius (n + h) : ℂ) else 0) * bvExp ((h : ℝ) * α)‖ ≤
      (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) + ((K : ℝ) / (H : ℝ)) +
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∑ r ∈ Finset.range q,
          ∑ χ : DirichletCharacter ℂ q,
            ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
              ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                  ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                if G m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ := by
  intro L
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hKL
  have hq_pos : 0 < q := NeZero.pos q
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  have h1H : (H : ℝ) ≤ (q : ℝ) * (H : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast (show 1 ≤ q by omega)) hH_pos.le
  have hβ_le : |β| ≤ (Q₀ : ℝ) / (H : ℝ) := happrox.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hH_pos h1H)
  have hKL_le : K * L ≤ H := Nat.mul_div_le H K
  have hrem_lt : H - K * L < K := by have := Nat.div_add_mod H K; have := Nat.mod_lt H hK; dsimp only [L]; omega
  let fG : ℕ → ℂ := fun m => if G m then (ArithmeticFunction.moebius m : ℂ) else 0
  have hfG_le1 : ∀ m, ‖fG m‖ ≤ 1 := fun m => by
    dsimp only [fG]; split_ifs
    · exact norm_moebius_le_one_ma m
    · rw [norm_zero]; exact zero_le_one
  have hsplit_top : ∑ h ∈ Finset.Icc 1 H, fG (n + h) * bvExp ((h : ℝ) * α) =
      (∑ h ∈ Finset.Icc 1 (K * L), fG (n + h) * bvExp ((h : ℝ) * α)) +
      (∑ h ∈ Finset.Ioc (K * L) H, fG (n + h) * bvExp ((h : ℝ) * α)) := by
    have hun : Finset.Icc 1 (K * L) ∪ Finset.Ioc (K * L) H = Finset.Icc 1 H := by ext h; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (K * L)) (Finset.Ioc (K * L) H) := Finset.disjoint_left.mpr fun h h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [← hun, Finset.sum_union hdisj]
  have hrem_bd : ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Ioc (K * L) H, fG (n + h) * bvExp ((h : ℝ) * α)‖ ≤ (K : ℝ) / (H : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∑ h ∈ Finset.Ioc (K * L) H, fG (n + h) * bvExp ((h : ℝ) * α)‖ ≤ (K : ℝ) := by
      calc _ ≤ ∑ h ∈ Finset.Ioc (K * L) H, ‖fG (n + h) * bvExp ((h : ℝ) * α)‖ := norm_sum_le _ _
        _ ≤ ((Finset.Ioc (K * L) H).card : ℝ) :=
            (Finset.sum_le_sum fun h _ => (by rw [norm_mul, norm_bvExp, mul_one]; exact hfG_le1 _ : ‖fG (n + h) * bvExp ((h : ℝ) * α)‖ ≤ 1)).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
        _ ≤ (K : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast hrem_lt.le
    calc (1 / (H : ℝ)) * _ ≤ (1 / (H : ℝ)) * (K : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (K : ℝ) / (H : ℝ) := by ring
  have hblk_part : ∑ h ∈ Finset.Icc 1 (K * L), fG (n + h) * bvExp ((h : ℝ) * α) =
      ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Icc 1 L, fG (n + (k * L + j)) * bvExp (((k * L + j : ℕ) : ℝ) * α) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun h _ => ⟨(h - 1) / L, (h - 1) % L + 1⟩) ?_ ?_ ?_ ?_
    · intro h hh; simp only [Finset.mem_Icc] at hh; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      have hsub_lt : h - 1 < K * L := (Nat.sub_lt (by omega) one_pos).trans_le hh.2
      have hmod_lt : (h - 1) % L < L := Nat.mod_lt (h - 1) hKL
      exact ⟨(Nat.div_lt_iff_lt_mul hKL).mpr hsub_lt, ⟨by omega, by omega⟩⟩
    · intro h₁ hh₁ h₂ hh₂ heq; simp only [Finset.mem_Icc] at hh₁ hh₂
      have hqeq : (h₁ - 1) / L = (h₂ - 1) / L := congrArg Sigma.fst heq
      have hreq : (h₁ - 1) % L + 1 = (h₂ - 1) % L + 1 := by have := congrArg Sigma.snd heq; simpa using this
      have hd1 := Nat.div_add_mod (h₁ - 1) L; have hd2 := Nat.div_add_mod (h₂ - 1) L
      have hmul : L * ((h₁ - 1) / L) = L * ((h₂ - 1) / L) := by rw [hqeq]
      omega
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
      refine ⟨p.1 * L + p.2, Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mul_le_mul_right L (show p.1 + 1 ≤ K from hp.1); nlinarith [hp.2.2]⟩, ?_⟩
      ext
      · dsimp only
        have hsub : p.1 * L + p.2 - 1 = (p.2 - 1) + L * p.1 := by have := Nat.mul_comm p.1 L; omega
        rw [hsub, Nat.add_mul_div_left _ _ hKL, Nat.div_eq_of_lt (by omega)]; omega
      · dsimp only; refine heq_of_eq ?_
        have hsub : p.1 * L + p.2 - 1 = (p.2 - 1) + L * p.1 := by have := Nat.mul_comm p.1 L; omega
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
    · intro h hh; simp only [Finset.mem_Icc] at hh
      have hre : (h - 1) / L * L + ((h - 1) % L + 1) = h := by have := Nat.div_add_mod (h - 1) L; rw [Nat.mul_comm] at this; omega
      simp only [hre]
  have hblk_bd : ∀ k ∈ Finset.range K,
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 L, fG (n + (k * L + j)) * bvExp (((k * L + j : ℕ) : ℝ) * α)‖ ≤
        (1 / (K : ℝ)) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) +
        (1 / (K : ℝ)) * ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
          ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
            ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
              if G m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ := fun k _ => by
    set S_full := ∑ j ∈ Finset.Icc 1 L, fG (n + (k * L + j)) * bvExp (((k * L + j : ℕ) : ℝ) * α)
    set S_frz := ∑ j ∈ Finset.Icc 1 L, fG (n + (k * L + j)) *
      (bvExp (((k * L : ℕ) : ℝ) * β) * bvExp (((k * L + j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))))
    have hdiff_frz : ‖S_full - S_frz‖ ≤ (L : ℝ) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) := by
      dsimp only [S_full, S_frz]; rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans_eq (by rw [Finset.sum_const, Nat.card_Icc, show L + 1 - 1 = L by omega, nsmul_eq_mul]))
      have hjI := Finset.mem_Icc.mp hj
      have hα_sp : ((k * L + j : ℕ) : ℝ) * α = ((k * L + j : ℕ) : ℝ) * β + ((k * L + j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) := by dsimp only [β]; ring
      rw [hα_sp, bvExp_add, ← mul_sub, ← sub_mul, norm_mul, norm_mul, norm_bvExp, mul_one]
      have h1 := norm_bvExp_sub_le (((k * L + j : ℕ) : ℝ) * β) (((k * L : ℕ) : ℝ) * β)
      have hsub_eq : ((k * L + j : ℕ) : ℝ) * β - ((k * L : ℕ) : ℝ) * β = (j : ℝ) * β := by push_cast; ring
      rw [hsub_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)] at h1
      have hjL : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hjI.2
      have hKL_r : (K : ℝ) * (L : ℝ) ≤ (H : ℝ) := by exact_mod_cast hKL_le
      have hLH : (L : ℝ) / (H : ℝ) ≤ 1 / (K : ℝ) := (div_le_div_iff₀ hH_pos hK_pos).mpr (by linarith)
      calc ‖fG (n + (k * L + j))‖ * ‖bvExp (((k * L + j : ℕ) : ℝ) * β) - bvExp (((k * L : ℕ) : ℝ) * β)‖
          ≤ 1 * (2 * Real.pi * ((j : ℝ) * |β|)) := mul_le_mul (hfG_le1 _) h1 (norm_nonneg _) zero_le_one
        _ ≤ 2 * Real.pi * ((L : ℝ) * ((Q₀ : ℝ) / (H : ℝ))) := by rw [one_mul]; gcongr
        _ = 2 * Real.pi * (Q₀ : ℝ) * ((L : ℝ) / (H : ℝ)) := by ring
        _ ≤ 2 * Real.pi * (Q₀ : ℝ) * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left hLH (by positivity)
        _ = 2 * Real.pi * (Q₀ : ℝ) / (K : ℝ) := by ring
    have hfrz_bd : ‖S_frz‖ ≤ ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
        ‖∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
            ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
          if G m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ := by
      have hshift : ‖S_frz‖ = ‖∑ m ∈ Finset.Ioc (n + k * L) (n + k * L + L), fG m * bvExp ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ := by
        have hfac : S_frz = (bvExp (((k * L : ℕ) : ℝ) * β) * bvExp (-(n : ℝ) * ((a : ℝ) / (q : ℝ)))) *
            ∑ m ∈ Finset.Ioc (n + k * L) (n + k * L + L), fG m * bvExp ((m : ℝ) * ((a : ℝ) / (q : ℝ))) := by
          dsimp only [S_frz]; rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => n + (k * L + j))
            (fun j hj => Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
            (fun j₁ _ j₂ _ h => by omega)
            (fun m hm => ⟨m - (n + k * L), Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega, by have := (Finset.mem_Ioc.mp hm).2; omega⟩, by have := (Finset.mem_Ioc.mp hm).1; omega⟩)
            (fun j _ => by
              have harg : -(n : ℝ) * ((a : ℝ) / (q : ℝ)) + ((n + (k * L + j) : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) =
                  ((k * L + j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) := by push_cast; ring
              calc fG (n + (k * L + j)) * (bvExp (((k * L : ℕ) : ℝ) * β) * bvExp (((k * L + j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))))
                  = bvExp (((k * L : ℕ) : ℝ) * β) * (bvExp (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) * bvExp (((n + (k * L + j) : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))) * fG (n + (k * L + j)) := by
                    have hbv : bvExp (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) * bvExp (((n + (k * L + j) : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) =
                        bvExp (((k * L + j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) := by rw [← bvExp_add, harg]
                    rw [hbv]; ring
                _ = _ := by ring)
        rw [hfac, norm_mul, norm_mul, norm_bvExp, norm_bvExp, one_mul, one_mul]
      rw [hshift]
      have hmod : ∑ m ∈ Finset.Ioc (n + k * L) (n + k * L + L), fG m * bvExp ((m : ℝ) * ((a : ℝ) / (q : ℝ))) =
          ∑ r ∈ Finset.range q, bvExp ((r : ℝ) * ((a : ℝ) / (q : ℝ))) *
            ∑ m ∈ (Finset.Ioc (n + k * L) (n + k * L + L)).filter (fun m => m % q = r), fG m := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m % q) (t := Finset.range q) (fun m _ => Finset.mem_range.mpr (Nat.mod_lt m hq_pos))]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
        have hmr : m % q = r := (Finset.mem_filter.mp hm).2
        have hper : bvExp ((m : ℝ) * ((a : ℝ) / (q : ℝ))) = bvExp ((r : ℝ) * ((a : ℝ) / (q : ℝ))) := by
          have hm_eq : (m : ℝ) * ((a : ℝ) / (q : ℝ)) = (r : ℝ) * ((a : ℝ) / (q : ℝ)) + ((((m / q : ℕ) : ℤ) * a : ℤ) : ℝ) := by
            have hd_nat : m = q * (m / q) + r := by rw [← hmr]; exact (Nat.div_add_mod m q).symm
            have hd : (m : ℝ) = (q : ℝ) * ((m / q : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hd_nat
            have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq_pos).ne'
            rw [hd]; push_cast
            calc ((q : ℝ) * ((m / q : ℕ) : ℝ) + (r : ℝ)) * ((a : ℝ) / (q : ℝ))
                = (r : ℝ) * ((a : ℝ) / (q : ℝ)) + ((q : ℝ) / (q : ℝ)) * (((m / q : ℕ) : ℝ) * (a : ℝ)) := by ring
              _ = (r : ℝ) * ((a : ℝ) / (q : ℝ)) + (((m / q : ℕ) : ℝ) * (a : ℝ)) := by rw [div_self hq_ne, one_mul]
          rw [hm_eq, bvExp_add, bvExp_int, mul_one]
        rw [hper, mul_comm]
      rw [hmod]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      rw [norm_mul, norm_bvExp, one_mul]
      have hr_lt : r < q := Finset.mem_range.mp hr
      have hfl1 : ⌊((n + k * L : ℕ) : ℝ)⌋₊ = n + k * L := Nat.floor_natCast _
      have hfl2 : ⌊((n + k * L : ℕ) : ℝ) + (L : ℝ)⌋₊ = n + k * L + L := by rw [← Nat.cast_add, Nat.floor_natCast]
      have hbd := norm_sifted_moebius_residue_sum_le_chars hr_lt G
        (fun m' => hG_d (Nat.gcd r q) m' (Nat.gcd_pos_of_pos_right r hq_pos) (Nat.gcd_le_right r hq_pos))
        (x := ((n + k * L : ℕ) : ℝ)) (L := (L : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rwa [hfl1, hfl2] at hbd
    have hLH : (L : ℝ) / (H : ℝ) ≤ 1 / (K : ℝ) :=
      (div_le_div_iff₀ hH_pos hK_pos).mpr (by rw [one_mul]; exact_mod_cast (by rw [Nat.mul_comm]; exact hKL_le : L * K ≤ H))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri : ‖S_full‖ ≤ ‖S_full - S_frz‖ + ‖S_frz‖ := by simpa [sub_add_cancel] using norm_add_le (S_full - S_frz) S_frz
    have h1 : (1 / (H : ℝ)) * ‖S_full - S_frz‖ ≤ (1 / (K : ℝ)) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) := by
      calc _ ≤ (1 / (H : ℝ)) * ((L : ℝ) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ))) := mul_le_mul_of_nonneg_left hdiff_frz (by positivity)
        _ = ((L : ℝ) / (H : ℝ)) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hLH (by positivity)
    have h2 : (1 / (H : ℝ)) * ‖S_frz‖ ≤ (1 / (K : ℝ)) * ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
        ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
          ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊ ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
            if G m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ := by
      calc (1 / (H : ℝ)) * ‖S_frz‖
          ≤ ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q, (1 / (H : ℝ)) *
              ‖∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊ ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                if G m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ :=
            (mul_le_mul_of_nonneg_left hfrz_bd (by positivity)).trans_eq (by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..)
        _ ≤ ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q, (1 / (K : ℝ)) *
              ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
                ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊ ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                  if G m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun χ _ => ?_
            have hd_pos : 0 < Nat.gcd r q := Nat.gcd_pos_of_pos_right r hq_pos
            have hd_ge1 : (1 : ℝ) ≤ (Nat.gcd r q : ℝ) := by exact_mod_cast hd_pos
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            calc 1 / (H : ℝ) ≤ 1 / ((K : ℝ) * (L : ℝ)) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hKL_le)
              _ = (1 / (K : ℝ)) * (1 / (L : ℝ)) := by ring
              _ ≤ (1 / (K : ℝ)) * (1 / ((L : ℝ) / (Nat.gcd r q : ℝ))) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (div_le_self hL_pos.le hd_ge1)) (by positivity)
        _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    have htri' : (1 / (H : ℝ)) * ‖S_full‖ ≤ (1 / (H : ℝ)) * ‖S_full - S_frz‖ + (1 / (H : ℝ)) * ‖S_frz‖ := by
      have := mul_le_mul_of_nonneg_left htri (show 0 ≤ 1 / (H : ℝ) by positivity); linarith
    linarith
  rw [hsplit_top, mul_add]
  let T_blk : ℕ → ℝ := fun k =>
    ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
      ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
        ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊ ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
          if G m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖
  have hmain_bd : ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 (K * L), fG (n + h) * bvExp ((h : ℝ) * α)‖ ≤
      (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) + (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, T_blk k := by
    rw [hblk_part, Finset.mul_sum]
    calc _ ≤ ∑ k ∈ Finset.range K, ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 L, fG (n + (k * L + j)) * bvExp (((k * L + j : ℕ) : ℝ) * α)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range K, ((1 / (K : ℝ)) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) + (1 / (K : ℝ)) * T_blk k) := Finset.sum_le_sum hblk_bd
      _ = (K : ℝ) * ((1 / (K : ℝ)) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ))) + (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, T_blk k := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      _ = (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) + (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, T_blk k := by
          rw [← mul_assoc, mul_one_div_cancel hK_pos.ne', one_mul]
  dsimp only [T_blk] at hmain_bd
  exact (norm_add_le _ _).trans (by linarith only [hmain_bd, hrem_bd])


/-- Concrete non-vacuity witness for `MajorArcsChars`. -/
example :
    ‖∑ m ∈ (Finset.Ioc ⌊(0 : ℝ)⌋₊ ⌊(0 : ℝ) + 1⌋₊).filter (fun m => m % 1 = 0),
        (if True then (ArithmeticFunction.moebius m : ℂ) else 0)‖ ≤
      ∑ χ : DirichletCharacter ℂ 1,
        ‖∑ m' ∈ Finset.Ioc ⌊(0 : ℝ) / (Nat.gcd 0 1 : ℝ)⌋₊ ⌊((0 : ℝ) + 1) / (Nat.gcd 0 1 : ℝ)⌋₊,
            if True then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ := by
  have h := norm_sifted_moebius_residue_sum_le_chars (q := 1) (r := 0) Nat.zero_lt_one
    (fun _ => True) (fun _ => Iff.rfl) (x := 0) (L := 1) le_rfl zero_le_one
  dsimp only at h; convert h

end BallotBessel.ShortExpSum
