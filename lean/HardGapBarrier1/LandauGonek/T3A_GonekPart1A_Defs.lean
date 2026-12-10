/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Foundations.LibANTGL1.ShiftedLargeSieve
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Track 3A — Landau–Gonek Part 1A: Distance Functions & Ramanujan Sums

Pure-Mathlib arithmetic foundations for the discrete Landau–Gonek explicit formula:
1. `vonMangoldtReal x`: real-argument von Mangoldt function (`Λ k` if `x = k ∈ ℕ`, else `0`).
2. `distNearestPrimePow x` (`⟨x⟩_pp`) and `distNearestNat x` (`⟨x⟩_ℕ`), with positivity and
   basic inequalities.
3. `coprimeResidues q`, `ramanujanSum_eq_moebius`, and `ramanujanSum_mul_coprime`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset OpenAI.PrimeGaps

namespace HardGapBarrier1.LandauGonek

noncomputable section

/-! ## 1. Real-Argument von Mangoldt & Distance to Nearest Prime Power -/

/-- Real-argument von Mangoldt function: `Λ(k)` if `x = (k : ℝ)` for some `k : ℕ`, else `0`.
Note `Λ 0 = Λ 1 = 0`, so nonzero values occur strictly at prime powers `k ≥ 2`. -/
def vonMangoldtReal (x : ℝ) : ℝ :=
  if (Nat.floor x : ℝ) = x then Λ (Nat.floor x) else 0

lemma vonMangoldtReal_natCast (k : ℕ) : vonMangoldtReal (k : ℝ) = Λ k := by
  unfold vonMangoldtReal
  simp [Nat.floor_natCast]

lemma vonMangoldtReal_nonneg (x : ℝ) : 0 ≤ vonMangoldtReal x := by
  unfold vonMangoldtReal
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

lemma vonMangoldtReal_of_not_nat {x : ℝ} (h : ∀ k : ℕ, (k : ℝ) ≠ x) :
    vonMangoldtReal x = 0 := by
  unfold vonMangoldtReal
  simp [h (Nat.floor x)]

lemma vonMangoldtReal_le_log {x : ℝ} (hx : 1 ≤ x) : vonMangoldtReal x ≤ Real.log x := by
  unfold vonMangoldtReal
  split_ifs with h
  · calc Λ (Nat.floor x) ≤ Real.log (Nat.floor x : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ = Real.log x := by rw [h]
  · exact Real.log_nonneg hx

/-- Distance from `x : ℝ` to the nearest prime power other than `x` (`⟨x⟩` in BFM Lem. 3.2). -/
def distNearestPrimePow (x : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ n : ℕ, IsPrimePow n ∧ (n : ℝ) ≠ x ∧ d = |x - (n : ℝ)|}

/-- Distance from `x : ℝ` to the nearest natural number other than `x`. -/
def distNearestNat (x : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ n : ℕ, (n : ℝ) ≠ x ∧ d = |x - (n : ℝ)|}

lemma distNearestPrimePow_le {x : ℝ} {n : ℕ} (hn : IsPrimePow n) (hne : (n : ℝ) ≠ x) :
    distNearestPrimePow x ≤ |x - (n : ℝ)| := by
  apply csInf_le
  · exact ⟨0, fun d hd => by rcases hd with ⟨_, _, _, rfl⟩; exact abs_nonneg _⟩
  · exact ⟨n, hn, hne, rfl⟩

lemma distNearestNat_le {x : ℝ} {n : ℕ} (hne : (n : ℝ) ≠ x) :
    distNearestNat x ≤ |x - (n : ℝ)| := by
  apply csInf_le
  · exact ⟨0, fun d hd => by rcases hd with ⟨_, _, rfl⟩; exact abs_nonneg _⟩
  · exact ⟨n, hne, rfl⟩

lemma distNearestNat_le_distNearestPrimePow (x : ℝ) :
    distNearestNat x ≤ distNearestPrimePow x := by
  apply csInf_le_csInf
  · exact ⟨0, fun d hd => by rcases hd with ⟨_, _, rfl⟩; exact abs_nonneg _⟩
  · by_cases h2 : (2 : ℝ) = x
    · refine ⟨|x - ((3 : ℕ) : ℝ)|, 3, Nat.prime_three.isPrimePow, ?_, rfl⟩
      push_cast; linarith
    · refine ⟨|x - ((2 : ℕ) : ℝ)|, 2, Nat.prime_two.isPrimePow, ?_, rfl⟩
      simpa using h2
  · rintro d ⟨n, _, hne, rfl⟩
    exact ⟨n, hne, rfl⟩

lemma distNearestNat_pos (x : ℝ) : 0 < distNearestNat x := by
  set S : Set ℝ := {d : ℝ | ∃ n : ℕ, (n : ℝ) ≠ x ∧ d = |x - (n : ℝ)|}
  set N : ℕ := Nat.ceil |x| + 2
  set F : Finset ℕ := (Finset.range (N + 1)).filter (fun n => (n : ℝ) ≠ x)
  have hFne : F.Nonempty := by
    by_cases h0 : (0 : ℝ) = x
    · refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      push_cast; linarith
    · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      simpa using h0
  set δ : ℝ := min 1 (F.inf' hFne (fun n => |x - (n : ℝ)|))
  have hδpos : 0 < δ := by
    apply lt_min zero_lt_one
    rw [Finset.lt_inf'_iff]
    intro n hn
    have hne : (n : ℝ) ≠ x := (Finset.mem_filter.mp hn).2
    exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hSne : S.Nonempty := by
    obtain ⟨n, hn⟩ := hFne
    exact ⟨|x - (n : ℝ)|, n, (Finset.mem_filter.mp hn).2, rfl⟩
  have hle : δ ≤ sInf S := by
    refine le_csInf hSne ?_
    rintro d ⟨n, hne, rfl⟩
    by_cases hnN : n ≤ N
    · have hnF : n ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      exact le_trans (min_le_right _ _) (Finset.inf'_le _ hnF)
    · have hgt : (N : ℝ) < (n : ℝ) := by exact_mod_cast (show N < n by omega)
      have hceil : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil |x|
      have hxle : x ≤ |x| := le_abs_self x
      have hNcast : (Nat.ceil |x| : ℝ) + 2 = (N : ℝ) := by push_cast [N]; ring
      have h1 : (1 : ℝ) ≤ |x - (n : ℝ)| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      exact le_trans (min_le_left _ _) h1
  exact lt_of_lt_of_le hδpos hle

lemma distNearestPrimePow_pos (x : ℝ) : 0 < distNearestPrimePow x :=
  lt_of_lt_of_le (distNearestNat_pos x) (distNearestNat_le_distNearestPrimePow x)

lemma one_le_distNearestNat_natCast (k : ℕ) : (1 : ℝ) ≤ distNearestNat (k : ℝ) := by
  apply le_csInf
  · exact ⟨|(k : ℝ) - ((k + 1 : ℕ) : ℝ)|, k + 1, by push_cast; linarith, rfl⟩
  · rintro d ⟨n, hne, rfl⟩
    have hne' : n ≠ k := fun h => hne (by exact_mod_cast h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · have : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

lemma one_le_distNearestPrimePow_natCast (k : ℕ) : (1 : ℝ) ≤ distNearestPrimePow (k : ℝ) :=
  le_trans (one_le_distNearestNat_natCast k) (distNearestNat_le_distNearestPrimePow (k : ℝ))

/-! ## 2. Ramanujan Sums & Möbius Identity -/

/-- The finite set of reduced residues `{a < q | gcd(a, q) = 1}`. -/
def coprimeResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun a => Nat.Coprime a q)

lemma card_coprimeResidues (q : ℕ) : (coprimeResidues q).card = Nat.totient q := by
  unfold coprimeResidues Nat.totient
  refine congrArg Finset.card (Finset.filter_congr fun a _ => ?_)
  exact Nat.coprime_comm

lemma sum_bvExp_range_div (q : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ Finset.range q, bvExp ((a : ℝ) / (q : ℝ)) = if q = 1 then (1 : ℂ) else 0 := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hq1]
    have hq2 : 2 ≤ q := by omega
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    have hrew : ∀ a : ℕ, bvExp ((a : ℝ) / (q : ℝ)) = bvExp (1 / (q : ℝ)) ^ a := fun a => by
      rw [← bvExp_nat_mul]; congr 1; ring
    simp_rw [hrew]
    have hne : bvExp (1 / (q : ℝ)) - 1 ≠ 0 := by
      have habs : |(1 : ℝ) / (q : ℝ)| ≤ 1 / 2 := by
        rw [abs_of_pos (by positivity)]
        have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        exact one_div_le_one_div_of_le (by norm_num) hq2r
      have hlow := bvExp_sub_one_lower habs
      have hpos : 0 < ‖bvExp (1 / (q : ℝ)) - 1‖ :=
        lt_of_lt_of_le (by rw [abs_of_pos (by positivity)]; positivity) hlow
      exact norm_pos_iff.mp hpos
    have hmul := geom_sum_mul (bvExp (1 / (q : ℝ))) q
    have hpow : bvExp (1 / (q : ℝ)) ^ q = 1 := by
      rw [← bvExp_nat_mul]
      have h1 : (q : ℝ) * (1 / (q : ℝ)) = ((1 : ℤ) : ℝ) := by
        push_cast; field_simp [hqpos.ne']
      rw [h1, bvExp_int]
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hne

/-- Partitioning `range q` by `d = q / gcd(r, q)` gives `∑_{d | q} c_d(1) = ∑_{r < q} e(r/q)`. -/
lemma sum_divisors_ramanujan (q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, ∑ a ∈ coprimeResidues d, bvExp ((a : ℝ) / (d : ℝ)) =
      ∑ r ∈ Finset.range q, bvExp ((r : ℝ) / (q : ℝ)) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => (q / p.1) * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨d, a⟩ hp
    rw [Finset.mem_sigma, Nat.mem_divisors] at hp
    obtain ⟨⟨hdq, _⟩, ha⟩ := hp
    rw [coprimeResidues, Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_range]
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
    have hmul : (q / d) * d = q := Nat.div_mul_cancel hdq
    have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hdpos
    calc (q / d) * a < (q / d) * d := Nat.mul_lt_mul_of_pos_left ha.1 hqd_pos
      _ = q := hmul
  · rintro ⟨d₁, a₁⟩ hp₁ ⟨d₂, a₂⟩ hp₂ heq
    rw [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
    obtain ⟨⟨hd₁, _⟩, ha₁⟩ := hp₁
    obtain ⟨⟨hd₂, _⟩, ha₂⟩ := hp₂
    rw [coprimeResidues, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have hgcd₁ : Nat.gcd ((q / d₁) * a₁) q = q / d₁ := by
      have h := Nat.gcd_mul_left (q / d₁) a₁ d₁
      rw [Nat.div_mul_cancel hd₁, ha₁.2.gcd_eq_one, mul_one] at h
      exact h
    have hgcd₂ : Nat.gcd ((q / d₂) * a₂) q = q / d₂ := by
      have h := Nat.gcd_mul_left (q / d₂) a₂ d₂
      rw [Nat.div_mul_cancel hd₂, ha₂.2.gcd_eq_one, mul_one] at h
      exact h
    have hqdiv : q / d₁ = q / d₂ := by rw [← hgcd₁, heq, hgcd₂]
    have hd₁pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ (by omega)
    have hqd₁pos : 0 < q / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₁) hd₁pos
    have hd_eq : d₁ = d₂ := by
      have h1 : (q / d₁) * d₁ = (q / d₁) * d₂ := by
        rw [Nat.div_mul_cancel hd₁, hqdiv, Nat.div_mul_cancel hd₂]
      exact Nat.eq_of_mul_eq_mul_left hqd₁pos h1
    subst hd_eq
    have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_left hqd₁pos heq
    subst ha_eq
    rfl
  · intro r hr
    rw [Finset.mem_range] at hr
    set g := Nat.gcd r q
    have hgq : g ∣ q := Nat.gcd_dvd_right r q
    have hgr : g ∣ r := Nat.gcd_dvd_left r q
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right r (by omega)
    set d := q / g
    set a := r / g
    have hdq : d ∣ q := Nat.div_dvd_of_dvd hgq
    have hqd : q / d = g := Nat.div_div_self hgq (by omega)
    have hcop : Nat.Coprime a d := Nat.coprime_div_gcd_div_gcd hgpos
    have ha_lt : a < d := by
      have : g * a < g * d := by
        rw [Nat.mul_div_cancel' hgr, Nat.mul_div_cancel' hgq]
        exact hr
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨⟨d, a⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Nat.mem_divisors]
      exact ⟨⟨hdq, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, hcop⟩⟩
    · simp only [hqd]
      exact Nat.mul_div_cancel' hgr
  · rintro ⟨d, a⟩ hp
    rw [Finset.mem_sigma, Nat.mem_divisors] at hp
    have hdq : d ∣ q := hp.1.1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
    have hqd_mul : ((q / d : ℕ) : ℝ) * (d : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdq
    congr 1
    push_cast
    have hdne : (d : ℝ) ≠ 0 := by positivity
    have hqne : (q : ℝ) ≠ 0 := by positivity
    field_simp [hdne, hqne]
    nlinarith [hqd_mul]

/-- **Ramanujan sum identity:** `∑_{a ∈ (ℤ/qℤ)ˣ} e(a/q) = μ(q)` for all `q ≥ 1`. -/
theorem ramanujanSum_eq_moebius (q : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ coprimeResidues q, bvExp ((a : ℝ) / (q : ℝ)) =
      (ArithmeticFunction.moebius q : ℂ) := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    have hsum1 := sum_divisors_ramanujan q hq
    rw [sum_bvExp_range_div q hq] at hsum1
    have hsum2 : (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ)) =
        if q = 1 then (1 : ℂ) else 0 := by
      have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) q =
          (1 : ArithmeticFunction ℤ) q := by
        rw [ArithmeticFunction.moebius_mul_coe_zeta]
      have hmul : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) q =
          ∑ d ∈ q.divisors, ArithmeticFunction.moebius d := by
        rw [ArithmeticFunction.mul_apply]
        have hcongr : ∑ x ∈ q.divisorsAntidiagonal,
            ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
            ∑ x ∈ q.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx2 : x.2 ≠ 0 := by
            have := (Nat.mem_divisorsAntidiagonal.mp hx).1
            intro h0; rw [h0, mul_zero] at this; omega
          simp [ArithmeticFunction.zeta_apply, hx2]
        rw [hcongr]
        exact Nat.sum_divisorsAntidiagonal (fun d _ => ArithmeticFunction.moebius d)
      rw [hmul, ArithmeticFunction.one_apply] at h1
      have hcast : (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ)) =
          ((∑ d ∈ q.divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by push_cast; rfl
      rw [hcast, h1]
      split_ifs <;> simp
    have hqmem : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hsplit1 : ∑ d ∈ q.divisors, ∑ a ∈ coprimeResidues d, bvExp ((a : ℝ) / (d : ℝ)) =
        (∑ a ∈ coprimeResidues q, bvExp ((a : ℝ) / (q : ℝ))) +
        ∑ d ∈ q.divisors.erase q, ∑ a ∈ coprimeResidues d, bvExp ((a : ℝ) / (d : ℝ)) :=
      (Finset.add_sum_erase _ _ hqmem).symm
    have hsplit2 : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) =
        (ArithmeticFunction.moebius q : ℂ) +
        ∑ d ∈ q.divisors.erase q, (ArithmeticFunction.moebius d : ℂ) :=
      (Finset.add_sum_erase _ _ hqmem).symm
    have herase : ∑ d ∈ q.divisors.erase q, ∑ a ∈ coprimeResidues d, bvExp ((a : ℝ) / (d : ℝ)) =
        ∑ d ∈ q.divisors.erase q, (ArithmeticFunction.moebius d : ℂ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_ne : d ≠ q := (Finset.mem_erase.mp hd).1
      have hd_dvd : d ∣ q := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
      have hd_lt : d < q := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) hd_ne
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      exact ih d hd_lt hd_pos
    rw [hsplit1, herase] at hsum1
    rw [hsplit2] at hsum2
    linear_combination hsum1 - hsum2

/-- For `gcd(n, q) = 1`, `∑_{a ∈ (ℤ/qℤ)ˣ} e(n a / q) = μ(q)`. -/
theorem ramanujanSum_mul_coprime (q n : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime n q) :
    ∑ a ∈ coprimeResidues q, bvExp ((n : ℝ) * ((a : ℝ) / (q : ℝ))) =
      (ArithmeticFunction.moebius q : ℂ) := by
  rw [← ramanujanSum_eq_moebius q hq]
  have hqpos : 0 < q := by omega
  refine Finset.sum_bij (fun a _ => (n * a) % q) ?_ ?_ ?_ ?_
  · intro a ha
    rw [coprimeResidues, Finset.mem_filter, Finset.mem_range] at ha ⊢
    refine ⟨Nat.mod_lt _ hqpos, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec q (n * a), Nat.gcd_comm]
    exact (hcop.mul_left ha.2).gcd_eq_one
  · intro a₁ ha₁ a₂ ha₂ hmod
    rw [coprimeResidues, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have hmodeq : n * a₁ ≡ n * a₂ [MOD q] := hmod
    have hcancel : a₁ % q = a₂ % q := Nat.ModEq.cancel_left_of_coprime hcop.symm hmodeq
    exact (Nat.mod_eq_of_lt ha₁.1).symm.trans (hcancel.trans (Nat.mod_eq_of_lt ha₂.1))
  · intro b hb
    rw [coprimeResidues, Finset.mem_filter, Finset.mem_range] at hb
    have : NeZero q := ⟨by omega⟩
    let u : (ZMod q)ˣ := ZMod.unitOfCoprime n hcop
    let a : ℕ := ((u⁻¹ : (ZMod q)ˣ).val * (b : ZMod q)).val
    have ha_lt : a < q := ZMod.val_lt _
    have hna : (n * a) % q = b := by
      have hcast : ((n * a : ℕ) : ZMod q) = (b : ZMod q) := by
        simp only [a, Nat.cast_mul, ZMod.natCast_zmod_val]
        have hu : (n : ZMod q) = (u : ZMod q) := by simp [u]
        rw [hu, ← mul_assoc, Units.mul_inv, one_mul]
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb.1] at hval
      exact hval
    have ha_cop : Nat.Coprime a q := by
      have hmul : Nat.Coprime (n * a) q := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hna]
        exact hb.2.gcd_eq_one
      exact (Nat.coprime_mul_iff_left.mp hmul).2
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ha_cop⟩, hna⟩
  · intro a _
    have hdiv : (n * a : ℕ) = q * ((n * a) / q) + (n * a) % q := (Nat.div_add_mod _ _).symm
    have hdivR : (n : ℝ) * (a : ℝ) =
        (q : ℝ) * (((n * a) / q : ℕ) : ℝ) + (((n * a) % q : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have hqne : (q : ℝ) ≠ 0 := by positivity
    have harg : (n : ℝ) * ((a : ℝ) / (q : ℝ)) =
        ((((n * a) / q : ℕ) : ℤ) : ℝ) + (((n * a) % q : ℕ) : ℝ) / (q : ℝ) := by
      rw [Int.cast_natCast]
      have h1 : (n : ℝ) * ((a : ℝ) / (q : ℝ)) = ((n : ℝ) * (a : ℝ)) / (q : ℝ) := by ring
      rw [h1, hdivR, add_div, mul_div_cancel_left₀ _ hqne]
    rw [harg, bvExp_add, bvExp_int, one_mul]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `vonMangoldtReal 2 = log 2`, `1 ≤ distNearestPrimePow 2`, and
`ramanujanSum_eq_moebius 2 = -1`. -/
example :
    vonMangoldtReal 2 = Real.log 2 ∧
    (1 : ℝ) ≤ distNearestPrimePow 2 ∧
    ∑ a ∈ coprimeResidues 2, bvExp ((a : ℝ) / 2) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := vonMangoldtReal_natCast 2
    rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two] at this
    simpa using this
  · simpa using one_le_distNearestPrimePow_natCast 2
  · have h := ramanujanSum_eq_moebius 2 (by omega)
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two] at h
    simpa using h

end HardGapBarrier1.LandauGonek
