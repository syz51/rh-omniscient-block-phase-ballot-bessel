/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_MinorArcsFinal
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł–Tao Helpers (`T3D_MatomakiRadziwillPart1`)

Pure-Mathlib building blocks for the major/minor arc unification in `T3D_MatomakiRadziwill.lean`:
1. `dirichlet_approx`: Dirichlet's pigeonhole approximation theorem with coprime `(a, q)`.
2. `norm_moebius_residue_sum_le_chars`: residue-class Möbius sum bounded by Dirichlet character sums
   via `DirichletCharacter.sum_char_inv_mul_char_eq` (reducing `d = gcd(r, q)` cleanly).
3. `short_sum_shift_lip`: `|x - u| ≤ 1` changes a short sum `∑_{n ∈ Ioc ⌊u⌋₊ ⌊u + L⌋₊} a n` by `≤ 2`.
4. `discrete_short_avg_le_sqrt_l2`: converts the discrete average over `n ∈ Ioc ⌊Y⌋₊ ⌊2 Y⌋₊`
   into `Real.sqrt` of the continuous `L²` average on `[Y / d, 2 * (Y / d)]`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- **Dirichlet's Approximation Theorem (Coprime Form):**
For every `α : ℝ` and `N : ℕ` with `1 ≤ N`, there exist `a : ℤ` and `q : ℕ` with
`1 ≤ q ≤ N`, `Nat.Coprime a.natAbs q`, and `|α - a / q| ≤ 1 / (q * N)`. -/
lemma dirichlet_approx (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ N ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Map `k : Fin (N + 1)` to the bin `⌊N * fract (k * α)⌋₊ : Fin N`
  let f : Fin (N + 1) → Fin N := fun k =>
    ⟨⌊(N : ℝ) * Int.fract ((k.1 : ℝ) * α)⌋₊, by
      have hlt : (N : ℝ) * Int.fract ((k.1 : ℝ) * α) < (N : ℝ) := by
        have hf := Int.fract_lt_one ((k.1 : ℝ) * α)
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hN_pos.le (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  -- Order `k₁ < k₂`
  obtain ⟨k₁, k₂, hk_lt, hbin⟩ : ∃ k₁ k₂ : Fin (N + 1), k₁.1 < k₂.1 ∧ (f k₁).1 = (f k₂).1 := by
    rcases lt_or_gt_of_ne hne_val with h | h
    · exact ⟨i, j, h, congrArg Fin.val hfeq⟩
    · exact ⟨j, i, h, (congrArg Fin.val hfeq).symm⟩
  set q₀ : ℕ := k₂.1 - k₁.1
  have hq₀_ge1 : 1 ≤ q₀ := by omega
  have hq₀_le : q₀ ≤ N := by have := k₂.2; omega
  set a₀ : ℤ := ⌊(k₂.1 : ℝ) * α⌋ - ⌊(k₁.1 : ℝ) * α⌋
  have hdiff_eq : (q₀ : ℝ) * α - (a₀ : ℝ) =
      Int.fract ((k₂.1 : ℝ) * α) - Int.fract ((k₁.1 : ℝ) * α) := by
    have hqcast : (q₀ : ℝ) = (k₂.1 : ℝ) - (k₁.1 : ℝ) := by
      dsimp only [q₀]; rw [Nat.cast_sub hk_lt.le]
    have hacast : (a₀ : ℝ) = (⌊(k₂.1 : ℝ) * α⌋ : ℝ) - (⌊(k₁.1 : ℝ) * α⌋ : ℝ) := by
      dsimp only [a₀]; push_cast; rfl
    rw [hqcast, hacast, Int.fract, Int.fract]; ring
  have hbin_bd : |Int.fract ((k₂.1 : ℝ) * α) - Int.fract ((k₁.1 : ℝ) * α)| ≤ 1 / (N : ℝ) := by
    set b : ℕ := (f k₁).1
    have h1_lo : (b : ℝ) ≤ (N : ℝ) * Int.fract ((k₁.1 : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg _))
    have h1_hi : (N : ℝ) * Int.fract ((k₁.1 : ℝ) * α) < (b : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2_lo : (b : ℝ) ≤ (N : ℝ) * Int.fract ((k₂.1 : ℝ) * α) := by
      rw [hbin]; exact Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg _))
    have h2_hi : (N : ℝ) * Int.fract ((k₂.1 : ℝ) * α) < (b : ℝ) + 1 := by
      rw [hbin]; exact Nat.lt_floor_add_one _
    have hNdiff : |(N : ℝ) * (Int.fract ((k₂.1 : ℝ) * α) - Int.fract ((k₁.1 : ℝ) * α))| ≤ 1 := by
      rw [mul_sub, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hN_pos] at hNdiff
    exact (le_div_iff₀' hN_pos).mpr (by linarith)
  -- Reduce `(a₀, q₀)` by `g = gcd(a₀.natAbs, q₀)`
  set g : ℕ := Nat.gcd a₀.natAbs q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hq₀_ge1
  have hg_dvd_q : g ∣ q₀ := Nat.gcd_dvd_right _ _
  have hg_dvd_a : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  set q : ℕ := q₀ / g
  set a : ℤ := a₀ / (g : ℤ)
  have hq_ge1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hq₀_ge1 hg_dvd_q) hg_pos
  have hq_le : q ≤ N := (Nat.div_le_self q₀ g).trans hq₀_le
  have hcop : Nat.Coprime a.natAbs q := by
    have ha_abs : a.natAbs = a₀.natAbs / g := by
      dsimp only [a]
      rcases hg_dvd_a with ⟨k, hk⟩
      rw [hk, Int.mul_ediv_cancel_left _ (by positivity)]
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ hg_pos]
    rw [ha_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have hq_mul : (q : ℝ) * (g : ℝ) = (q₀ : ℝ) := by
      have : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q
      exact_mod_cast this
    have ha_mul : (a : ℝ) * (g : ℝ) = (a₀ : ℝ) := by
      have : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hg_dvd_a
      exact_mod_cast this
    have hg_ne : (g : ℝ) ≠ 0 := by positivity
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    have hq₀_ne : (q₀ : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hq_ne hq₀_ne, ← hq_mul, ← ha_mul]; ring
  refine ⟨a, q, hq_ge1, hq_le, hcop, ?_⟩
  rw [hfrac]
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have hrew : α - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * α - (a₀ : ℝ)) / (q₀ : ℝ) := by
    field_simp [hq₀_pos.ne']
  rw [hrew, abs_div, abs_of_pos hq₀_pos, hdiff_eq]
  calc |Int.fract ((k₂.1 : ℝ) * α) - Int.fract ((k₁.1 : ℝ) * α)| / (q₀ : ℝ)
      ≤ (1 / (N : ℝ)) / (q₀ : ℝ) := div_le_div_of_nonneg_right hbin_bd hq₀_pos.le
    _ = 1 / ((q₀ : ℝ) * (N : ℝ)) := by ring
    _ ≤ 1 / ((q : ℝ) * (N : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hq_le_q₀ : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.div_le_self q₀ g
        exact mul_le_mul_of_nonneg_right hq_le_q₀ hN_pos.le

/-- Residue-class Möbius sum on `Ioc ⌊x⌋₊ ⌊x + L⌋₊` bounded by a sum over Dirichlet characters
mod `q`, after factoring out `d = Nat.gcd r q`. -/
lemma norm_moebius_residue_sum_le_chars {q r : ℕ} [NeZero q] (hr : r < q)
    {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) :
    let d := Nat.gcd r q
    ‖∑ m ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊).filter (fun m => m % q = r),
        (ArithmeticFunction.moebius m : ℂ)‖ ≤
      ∑ χ : DirichletCharacter ℂ q,
        ‖∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
            (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := by
  intro d
  have hq_pos : 0 < q := NeZero.pos q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r hq_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_dvd_r : d ∣ r := Nat.gcd_dvd_left r q
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right r q
  by_cases hsq : Squarefree d
  · -- Case 1: `d` is squarefree; factor `m = d * m'` and expand `U ⊆ (ZMod q)ˣ` via orthogonality
    set q' : ℕ := q / d
    set r' : ℕ := r / d
    have hq_eq : d * q' = q := Nat.mul_div_cancel' hd_dvd_q
    have hr_eq : d * r' = r := Nat.mul_div_cancel' hd_dvd_r
    have hcop_rq : Nat.Coprime r' q' := Nat.coprime_div_gcd_div_gcd hd_pos
    have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq_pos hd_dvd_q) hd_pos
    have hr'_lt : r' < q' := by
      have : d * r' < d * q' := by rw [hr_eq, hq_eq]; exact hr
      exact Nat.lt_of_mul_lt_mul_left this
    set U : Finset (ZMod q) := Finset.univ.filter (fun u : ZMod q => IsUnit u ∧ u.val % q' = r')
    -- Step 1a: Rewrite the filtered sum over `m` as a sum over `m'` via `m = d * m'`
    have hbij : ∑ m ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊).filter (fun m => m % q = r),
          (ArithmeticFunction.moebius m : ℂ) =
        (ArithmeticFunction.moebius d : ℂ) *
          ∑ m' ∈ (Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊).filter
              (fun m' : ℕ => (m' : ZMod q) ∈ U),
            (ArithmeticFunction.moebius m' : ℂ) := by
      -- First drop terms with `¬ Nat.Coprime d (m / d)` since `μ(m) = 0`
      have hdrop : ∑ m ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊).filter (fun m => m % q = r),
            (ArithmeticFunction.moebius m : ℂ) =
          ∑ m ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊).filter (fun m => m % q = r ∧ Nat.Coprime d (m / d)),
            (ArithmeticFunction.moebius m : ℂ) := by
        symm
        refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
        · simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩
        · simp only [Finset.mem_filter] at hm hnot
          have hncop : ¬ Nat.Coprime d (m / d) := fun hc => hnot ⟨hm.1, hm.2, hc⟩
          have hd_dvd_m : d ∣ m := by
            have h1 : d ∣ m % q := by rw [hm.2]; exact hd_dvd_r
            have h2 : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
            rw [h2]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) h1
          have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd_m
          have hnot_sq : ¬ Squarefree m := by
            intro hsm
            have hgt : 1 < Nat.gcd d (m / d) := by
              have hpos : 0 < Nat.gcd d (m / d) := Nat.gcd_pos_of_pos_left _ hd_pos
              have hne1 : Nat.gcd d (m / d) ≠ 1 := hncop
              omega
            obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd d (m / d) ≠ 1)
            have hp1 : p ∣ d := dvd_trans hpd (Nat.gcd_dvd_left _ _)
            have hp2 : p ∣ m / d := dvd_trans hpd (Nat.gcd_dvd_right _ _)
            have hp2m : p * p ∣ m := by rw [← hm_eq]; exact mul_dvd_mul hp1 hp2
            exact hp.not_isUnit (hsm p hp2m)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp
      rw [hdrop, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
      · -- Maps into filtered `Ioc`
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
        have hd_dvd_m : d ∣ m := by
          have h1 : d ∣ m % q := by rw [hm.2.1]; exact hd_dvd_r
          have h2 : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
          rw [h2]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) h1
        have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd_m
        have hm_cast : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by exact_mod_cast hm_eq.symm
        have hlo : ⌊x / (d : ℝ)⌋₊ < m / d := by
          have hxlt : x < (m : ℝ) := Nat.lt_of_floor_lt hm.1.1
          rw [hm_cast] at hxlt
          exact (Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀' hd_posR).mpr hxlt)
        have hhi : m / d ≤ ⌊(x + L) / (d : ℝ)⌋₊ := by
          have hmle : (m : ℝ) ≤ x + L := (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le (by linarith))
          rw [hm_cast] at hmle
          exact Nat.le_floor ((le_div_iff₀' hd_posR).mpr hmle)
        have hmod_q' : (m / d) % q' = r' := by
          have h1 : d * ((m / d) % q') = m % q := by
            rw [← hq_eq, ← Nat.mul_mod_mul_left, hm_eq]
          rw [hm.2.1, ← hr_eq] at h1
          exact Nat.eq_of_mul_eq_mul_left hd_pos h1
        have hcop_q' : Nat.Coprime (m / d) q' := by
          unfold Nat.Coprime
          rw [Nat.gcd_comm, Nat.gcd_rec, hmod_q']
          exact hcop_rq
        have hcop_q : Nat.Coprime (m / d) q := by
          rw [← hq_eq]; exact Nat.Coprime.mul_right hm.2.2.symm hcop_q'
        refine ⟨⟨hlo, hhi⟩, ?_⟩
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(ZMod.isUnit_iff_coprime (m / d) q).mpr hcop_q, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [← hq_eq]; exact dvd_mul_left q' d)]
        exact hmod_q'
      · -- Injective
        intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_filter] at hm₁ hm₂
        have hd₁ : d ∣ m₁ := by
          have h2 : m₁ = q * (m₁ / q) + m₁ % q := (Nat.div_add_mod m₁ q).symm
          rw [h2, hm₁.2.1]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) hd_dvd_r
        have hd₂ : d ∣ m₂ := by
          have h2 : m₂ = q * (m₂ / q) + m₂ % q := (Nat.div_add_mod m₂ q).symm
          rw [h2, hm₂.2.1]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) hd_dvd_r
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
      · -- Surjective
        intro m' hm'
        simp only [Finset.mem_filter, Finset.mem_Ioc, U, Finset.mem_univ, true_and] at hm'
        refine ⟨d * m', ?_, Nat.mul_div_cancel_left m' hd_pos⟩
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        have hm'_lo : x < (d : ℝ) * (m' : ℝ) := (div_lt_iff₀' hd_posR).mp (Nat.lt_of_floor_lt hm'.1.1)
        have hm'_hi : (d : ℝ) * (m' : ℝ) ≤ x + L :=
          (le_div_iff₀' hd_posR).mp ((Nat.cast_le.mpr hm'.1.2).trans (Nat.floor_le (by positivity)))
        have hlo : ⌊x⌋₊ < d * m' := (Nat.floor_lt hx).mpr (by push_cast; exact hm'_lo)
        have hhi : d * m' ≤ ⌊x + L⌋₊ := Nat.le_floor (by push_cast; exact hm'_hi)
        have hmod_q' : m' % q' = r' := by
          have h1 := hm'.2.2
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [← hq_eq]; exact dvd_mul_left q' d)] at h1
          exact h1
        have hmod_q : (d * m') % q = r := by
          rw [← hq_eq, Nat.mul_mod_mul_left, hmod_q', hr_eq]
        have hcop_q : Nat.Coprime m' q := (ZMod.isUnit_iff_coprime m' q).mp hm'.2.1
        have hcop_d : Nat.Coprime d m' := (hcop_q.coprime_dvd_right hd_dvd_q).symm
        rw [Nat.mul_div_cancel_left m' hd_pos]
        exact ⟨⟨hlo, hhi⟩, hmod_q, hcop_d⟩
      · -- Value equality
        intro m hm
        simp only [Finset.mem_filter] at hm
        have hd_dvd_m : d ∣ m := by
          have h2 : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
          rw [h2, hm.2.1]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) hd_dvd_r
        have hmul : ArithmeticFunction.moebius m =
            ArithmeticFunction.moebius d * ArithmeticFunction.moebius (m / d) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hd_dvd_m]
          exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hm.2.2
        rw [hmul]; push_cast; rfl
    rw [hbij, norm_mul]
    have hμd_le : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
    -- Step 1b: Expand `1_{(m' : ZMod q) ∈ U}` using `DirichletCharacter.sum_char_inv_mul_char_eq`
    have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
    have hexp : ∑ m' ∈ (Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊).filter (fun m' : ℕ => (m' : ZMod q) ∈ U),
          (ArithmeticFunction.moebius m' : ℂ) =
        ∑ χ : DirichletCharacter ℂ q,
          (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) *
            ∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
              (ArithmeticFunction.moebius m' : ℂ) * χ m' := by
      have hind : ∀ m' : ℕ,
          (if (m' : ZMod q) ∈ U then (1 : ℂ) else 0) =
            ∑ χ : DirichletCharacter ℂ q, (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) * χ m' := fun m' => by
        have h1 : ∑ χ : DirichletCharacter ℂ q, (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) * χ m' =
            ((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, ∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * χ (m' : ZMod q) := by
          calc ∑ χ : DirichletCharacter ℂ q, (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) * χ m'
              = ∑ χ : DirichletCharacter ℂ q, ∑ u ∈ U, ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (χ u⁻¹ * χ (m' : ZMod q)) := by
                refine Finset.sum_congr rfl fun χ _ => ?_
                rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            _ = ∑ u ∈ U, ∑ χ : DirichletCharacter ℂ q, ((1 / (q.totient : ℝ) : ℝ) : ℂ) * (χ u⁻¹ * χ (m' : ZMod q)) :=
                Finset.sum_comm
            _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
        rw [h1]
        have h2 : ∑ u ∈ U, ∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * χ (m' : ZMod q) =
            ∑ u ∈ U, if u = (m' : ZMod q) then (q.totient : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu_unit : IsUnit u := (Finset.mem_filter.mp hu).2.1
          exact DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hu_unit (m' : ZMod q)
        rw [h2, Finset.sum_ite_eq']
        split_ifs with hmem
        · have hφ_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
          push_cast; field_simp [hφ_ne]
        · simp
      rw [Finset.sum_filter]
      calc ∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
            (if (m' : ZMod q) ∈ U then (ArithmeticFunction.moebius m' : ℂ) else 0)
          = ∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
              (ArithmeticFunction.moebius m' : ℂ) * (if (m' : ZMod q) ∈ U then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun m' _ => by split_ifs <;> simp
        _ = ∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
              ∑ χ : DirichletCharacter ℂ q,
                (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) *
                  ((ArithmeticFunction.moebius m' : ℂ) * χ m') := by
            refine Finset.sum_congr rfl fun m' _ => ?_
            rw [hind m', Finset.mul_sum]
            refine Finset.sum_congr rfl fun χ _ => by ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum ..).symm
    have hU_card : U.card ≤ q.totient := by
      have hsub : U ⊆ Finset.univ.filter (fun u : ZMod q => IsUnit u) := fun u hu => by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.1
      have hcard_units : (Finset.univ.filter (fun u : ZMod q => IsUnit u)).card = q.totient := by
        rw [← ZMod.card_units_eq_totient q]
        refine Finset.card_bij (fun u hu => (Finset.mem_filter.mp hu).2.unit) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := congrArg Units.val heq
          simpa using h1
        · intro u _
          exact ⟨(u : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by ext; rfl⟩
      exact (Finset.card_le_card hsub).trans hcard_units.le
    have hcoeff_le : ∀ χ : DirichletCharacter ℂ q,
        ‖((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹‖ ≤ 1 := fun χ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsum : ‖∑ u ∈ U, χ u⁻¹‖ ≤ (U.card : ℝ) := by
        calc ‖∑ u ∈ U, χ u⁻¹‖ ≤ ∑ u ∈ U, ‖χ u⁻¹‖ := norm_sum_le _ _
          _ ≤ ∑ _u ∈ U, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
              by_cases hu : IsUnit u⁻¹
              · obtain ⟨v, hv⟩ := hu
                have hpow : ‖χ u⁻¹‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
                  rw [← norm_pow, ← map_pow, ← hv, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
                    Units.val_one, map_one, norm_one]
                by_contra hgt; push Not at hgt
                have hgt1 : 1 < ‖χ u⁻¹‖ ^ Fintype.card (ZMod q)ˣ :=
                  one_lt_pow₀ hgt Fintype.card_pos.ne'
                linarith
              · rw [χ.map_nonunit hu, norm_zero]; norm_num
          _ = (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      calc (1 / (q.totient : ℝ)) * ‖∑ u ∈ U, χ u⁻¹‖
          ≤ (1 / (q.totient : ℝ)) * (U.card : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ (1 / (q.totient : ℝ)) * (q.totient : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hU_card) (by positivity)
        _ = 1 := by field_simp [hφ_pos.ne']
    rw [hexp]
    calc ‖(ArithmeticFunction.moebius d : ℂ)‖ *
          ‖∑ χ : DirichletCharacter ℂ q,
            (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) *
              ∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
                (ArithmeticFunction.moebius m' : ℂ) * χ m'‖
        ≤ 1 * ‖∑ χ : DirichletCharacter ℂ q,
            (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) *
              ∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
                (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ :=
          mul_le_mul_of_nonneg_right hμd_le (norm_nonneg _)
      _ = ‖∑ χ : DirichletCharacter ℂ q,
            (((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) *
              ∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
                (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := one_mul _
      _ ≤ ∑ χ : DirichletCharacter ℂ q,
            ‖(((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹) *
              ∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
                (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ q,
            ‖∑ m' ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + L) / (d : ℝ)⌋₊,
                (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          calc ‖((1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ u ∈ U, χ u⁻¹‖ * _
              ≤ 1 * _ := mul_le_mul_of_nonneg_right (hcoeff_le χ) (norm_nonneg _)
            _ = _ := one_mul _
  · -- Case 2: `¬ Squarefree d`; every `m ≡ r (mod q)` is divisible by `d`, so `μ m = 0`
    have hzero : ∑ m ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊).filter (fun m => m % q = r),
          (ArithmeticFunction.moebius m : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmod : m % q = r := (Finset.mem_filter.mp hm).2
      have hd_dvd_m : d ∣ m := by
        have h2 : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
        rw [h2, hmod]; exact dvd_add (dvd_mul_of_dvd_left hd_dvd_q _) hd_dvd_r
      have hnot_sq : ¬ Squarefree m := fun hsm => hsq (hsm.squarefree_of_dvd hd_dvd_m)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp
    rw [hzero, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Non-vacuity witness for `T3D_MatomakiRadziwillPart1`. -/
example : ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ 10 ∧ Nat.Coprime a.natAbs q ∧
    |Real.pi - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (10 : ℝ)) :=
  dirichlet_approx Real.pi (by norm_num)

end HardGapBarrier1.ShellLowerBound
