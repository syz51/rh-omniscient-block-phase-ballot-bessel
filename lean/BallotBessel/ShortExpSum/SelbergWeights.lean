/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Selberg Sieve Weights and Quadratic Form Identity (`SelbergWeights`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) core for the Selberg upper-bound
sieve:
1. `smoothSet P Q z`: squarefree `d ∈ [1, z]` with all prime factors in `[P, Q]`.
2. `selbergG P Q z = ∑ r ∈ smoothSet P Q z, 1 / φ(r)` and optimal weights `selbergLambda P Q z d`.
3. `abs_selbergLambda_le_one`: elementary proof `|λ_d| ≤ 1` via `Nat.sum_totient`.
4. `selberg_quad_eq_inv_G`: exact identity `∑_{d₁, d₂} λ_{d₁} λ_{d₂} / lcm(d₁, d₂) = 1 / G(z)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Finset

namespace BallotBessel.ShortExpSum

/-- If `a * b` is squarefree then `a` and `b` are coprime. -/
lemma coprime_of_mul_squarefree {a b : ℕ} (hsq : Squarefree (a * b)) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd a b
  have hgg : g * g ∣ a * b := Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  exact Nat.isUnit_iff.mp (hsq g hgg)

/-- Squarefree integers `d ∈ [1, z]` all of whose prime factors lie in `[P, Q]`. -/
noncomputable def smoothSet (P Q z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → P ≤ p ∧ p ≤ Q)

/-- Selberg weight denominator `G(z) = ∑_{r ∈ smoothSet P Q z} 1 / φ(r)`. -/
noncomputable def selbergG (P Q z : ℕ) : ℝ :=
  ∑ r ∈ smoothSet P Q z, (1 : ℝ) / (Nat.totient r : ℝ)

/-- Optimal Selberg sieve weights `λ_d` supported on `smoothSet P Q z`. -/
noncomputable def selbergLambda (P Q z d : ℕ) : ℝ :=
  if d ∈ smoothSet P Q z then
    ((ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / selbergG P Q z) *
      ∑ r ∈ (smoothSet P Q z).filter (d ∣ ·), (1 : ℝ) / (Nat.totient r : ℝ)
  else 0

lemma one_mem_smoothSet {P Q z : ℕ} (hz : 1 ≤ z) : 1 ∈ smoothSet P Q z := by
  simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨le_rfl, hz⟩, squarefree_one, fun p hp hd => ?_⟩
  exact absurd (Nat.le_of_dvd one_pos hd) (not_le_of_gt hp.one_lt)

lemma smoothSet_pos {P Q z d : ℕ} (hd : d ∈ smoothSet P Q z) : 0 < d :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1

lemma smoothSet_squarefree {P Q z d : ℕ} (hd : d ∈ smoothSet P Q z) : Squarefree d :=
  (Finset.mem_filter.mp hd).2.1

lemma smoothSet_prime_mem {P Q z d p : ℕ} (hd : d ∈ smoothSet P Q z) (hp : p.Prime) (hpd : p ∣ d) :
    P ≤ p ∧ p ≤ Q :=
  (Finset.mem_filter.mp hd).2.2 p hp hpd

lemma selbergG_ge_one {P Q z : ℕ} (hz : 1 ≤ z) : 1 ≤ selbergG P Q z := by
  unfold selbergG
  have h1 := Finset.single_le_sum (f := fun r : ℕ => (1 : ℝ) / (Nat.totient r : ℝ))
    (fun r _ => by positivity) (one_mem_smoothSet (P := P) (Q := Q) hz)
  simpa using h1

lemma selbergLambda_one {P Q z : ℕ} (hz : 1 ≤ z) : selbergLambda P Q z 1 = 1 := by
  have h1 : 1 ∈ smoothSet P Q z := one_mem_smoothSet hz
  have hG : 0 < selbergG P Q z := lt_of_lt_of_le zero_lt_one (selbergG_ge_one hz)
  unfold selbergLambda
  simp only [h1, ↓reduceIte, ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one,
    one_mul]
  have hfilt : (smoothSet P Q z).filter (1 ∣ ·) = smoothSet P Q z := by ext r; simp
  rw [hfilt]
  change (1 / selbergG P Q z) * selbergG P Q z = 1
  field_simp [hG.ne']

/-- For squarefree `d ≥ 1`, `∑ e ∈ d.divisors, 1 / φ(e) = d / φ(d)` via `Nat.sum_totient`. -/
lemma sum_inv_totient_divisors_eq {d : ℕ} (hd : 0 < d) (hsq : Squarefree d) :
    ∑ e ∈ d.divisors, (1 : ℝ) / (Nat.totient e : ℝ) = (d : ℝ) / (Nat.totient d : ℝ) := by
  have hφd : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  rw [eq_div_iff hφd.ne', Finset.sum_mul]
  have hterm : ∀ e ∈ d.divisors,
      (1 : ℝ) / (Nat.totient e : ℝ) * (Nat.totient d : ℝ) = (Nat.totient (d / e) : ℝ) := by
    intro e he
    have hed : e ∣ d := Nat.dvd_of_mem_divisors he
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed hd
    have hφe : (0 : ℝ) < (Nat.totient e : ℝ) := by exact_mod_cast Nat.totient_pos.mpr he_pos
    have hmul : e * (d / e) = d := Nat.mul_div_cancel' hed
    have hcop : Nat.Coprime e (d / e) := coprime_of_mul_squarefree (hmul.symm ▸ hsq)
    have hφmul : Nat.totient d = Nat.totient e * Nat.totient (d / e) := by
      conv_lhs => rw [← hmul]
      exact Nat.totient_mul hcop
    rw [hφmul, Nat.cast_mul]
    field_simp [hφe.ne']
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ e ∈ d.divisors, (Nat.totient (d / e) : ℝ) = ∑ m ∈ d.divisors, (Nat.totient m : ℝ) := by
    refine Finset.sum_bij (fun e _ => d / e)
      (fun e he => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hd.ne'⟩)
      (fun a ha b hb h => ?_)
      (fun m hm => ⟨d / m, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm), hd.ne'⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hm) hd.ne'⟩)
      (fun _ _ => rfl)
    have ha' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    have hb' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)
    have hpos : 0 < d / b := Nat.div_pos (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hb))
      (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hb) hd)
    rw [h] at ha'
    exact Nat.eq_of_mul_eq_mul_right hpos (ha'.trans hb'.symm)
  rw [hbij, ← Nat.cast_sum, Nat.sum_totient d]

/-- Crucial Selberg weight bound: `|selbergLambda P Q z d| ≤ 1` for all `d`. -/
lemma abs_selbergLambda_le_one (P Q z d : ℕ) : |selbergLambda P Q z d| ≤ 1 := by
  unfold selbergLambda
  split_ifs with hd
  · have hd_pos : 0 < d := smoothSet_pos hd
    have hsq : Squarefree d := smoothSet_squarefree hd
    have hd_le_z : d ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hz1 : 1 ≤ z := le_trans hd_pos hd_le_z
    have hG_pos : 0 < selbergG P Q z := lt_of_lt_of_le zero_lt_one (selbergG_ge_one hz1)
    have hφd_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
    have hμ_abs : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
    set K := (smoothSet P Q (z / d)).filter (Nat.Coprime d)
    have hsum_eq : ∑ r ∈ (smoothSet P Q z).filter (d ∣ ·), (1 : ℝ) / (Nat.totient r : ℝ) =
        (1 / (Nat.totient d : ℝ)) * ∑ k ∈ K, (1 : ℝ) / (Nat.totient k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r / d) (fun r hr => ?_) (fun r₁ h1 r₂ h2 heq => ?_)
        (fun k hk => ?_) (fun r hr => ?_)
      · rcases Finset.mem_filter.mp hr with ⟨hrS, hdr⟩
        have hr_pos : 0 < r := smoothSet_pos hrS
        have hr_le : r ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).2
        have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
        have hsq_r : Squarefree (d * (r / d)) := hmul.symm ▸ smoothSet_squarefree hrS
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · exact Nat.div_pos (Nat.le_of_dvd hr_pos hdr) hd_pos
        · exact Nat.div_le_div_right hr_le
        · exact hsq_r.of_mul_right
        · intro p hp hpk; exact smoothSet_prime_mem hrS hp (hmul ▸ dvd_mul_of_dvd_right hpk d)
        · exact coprime_of_mul_squarefree hsq_r
      · have h1' := Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2
        have h2' := Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2
        rw [← h1', ← h2', heq]
      · rcases Finset.mem_filter.mp hk with ⟨hkS, hcop⟩
        have hk_pos : 0 < k := smoothSet_pos hkS
        have hk_le : k ≤ z / d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).2
        refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩, dvd_mul_right d k⟩,
          Nat.mul_div_cancel_left k hd_pos⟩
        · exact Nat.mul_pos hd_pos hk_pos
        · exact (Nat.mul_le_mul_left d hk_le).trans (Nat.mul_div_le z d)
        · exact (Nat.squarefree_mul hcop).mpr ⟨hsq, smoothSet_squarefree hkS⟩
        · intro p hp hpdk
          rcases hp.dvd_mul.mp hpdk with hpd | hpk
          · exact smoothSet_prime_mem hd hp hpd
          · exact smoothSet_prime_mem hkS hp hpk
      · rcases Finset.mem_filter.mp hr with ⟨hrS, hdr⟩
        have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
        have hcop : Nat.Coprime d (r / d) := coprime_of_mul_squarefree (hmul.symm ▸ smoothSet_squarefree hrS)
        conv_lhs => rw [← hmul]
        rw [Nat.totient_mul hcop, Nat.cast_mul]; ring
    have hprod_le : ((d : ℝ) / (Nat.totient d : ℝ)) * ∑ k ∈ K, (1 : ℝ) / (Nat.totient k : ℝ) ≤ selbergG P Q z := by
      rw [← sum_inv_totient_divisors_eq hd_pos hsq, Finset.sum_mul]
      have hrew : ∑ e ∈ d.divisors, (1 : ℝ) / (Nat.totient e : ℝ) * ∑ k ∈ K, (1 : ℝ) / (Nat.totient k : ℝ) =
          ∑ x ∈ d.divisors ×ˢ K, (1 : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hcop_ek : Nat.Coprime e k := (Finset.mem_filter.mp hk).2.coprime_dvd_left (Nat.dvd_of_mem_divisors he)
        rw [Nat.totient_mul hcop_ek, Nat.cast_mul]; ring
      rw [hrew]
      unfold selbergG
      have hmaps : ∀ x ∈ d.divisors ×ˢ K, x.1 * x.2 ∈ smoothSet P Q z := by
        rintro ⟨e, k⟩ hx
        rcases Finset.mem_product.mp hx with ⟨he, hk⟩
        have hed : e ∣ d := Nat.dvd_of_mem_divisors he
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed hd_pos
        have he_le_d : e ≤ d := Nat.le_of_dvd hd_pos hed
        rcases Finset.mem_filter.mp hk with ⟨hkS, hcop_dk⟩
        have hk_pos : 0 < k := smoothSet_pos hkS
        have hk_le : k ≤ z / d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).2
        have hcop_ek : Nat.Coprime e k := hcop_dk.coprime_dvd_left hed
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos he_pos hk_pos, ?_⟩, ?_, ?_⟩
        · exact (Nat.mul_le_mul he_le_d hk_le).trans (Nat.mul_div_le z d)
        · exact (Nat.squarefree_mul hcop_ek).mpr ⟨hsq.squarefree_of_dvd hed, smoothSet_squarefree hkS⟩
        · intro p hp hpek
          rcases hp.dvd_mul.mp hpek with hpe | hpk
          · exact smoothSet_prime_mem hd hp (hpe.trans hed)
          · exact smoothSet_prime_mem hkS hp hpk
      have hinj : ∀ x ∈ d.divisors ×ˢ K, ∀ y ∈ d.divisors ×ˢ K, x.1 * x.2 = y.1 * y.2 → x = y := by
        rintro ⟨e₁, k₁⟩ h1 ⟨e₂, k₂⟩ h2 heq
        simp only [Finset.mem_product] at h1 h2
        have he1d : e₁ ∣ d := Nat.dvd_of_mem_divisors h1.1
        have he2d : e₂ ∣ d := Nat.dvd_of_mem_divisors h2.1
        have hcop1 : Nat.Coprime d k₁ := (Finset.mem_filter.mp h1.2).2
        have hcop2 : Nat.Coprime d k₂ := (Finset.mem_filter.mp h2.2).2
        have hg1 : Nat.gcd (e₁ * k₁) d = e₁ := by
          rw [mul_comm e₁ k₁, hcop1.symm.gcd_mul_left_cancel e₁, Nat.gcd_eq_left he1d]
        have hg2 : Nat.gcd (e₂ * k₂) d = e₂ := by
          rw [mul_comm e₂ k₂, hcop2.symm.gcd_mul_left_cancel e₂, Nat.gcd_eq_left he2d]
        have he_eq : e₁ = e₂ := by rw [← hg1, ← hg2, heq]
        have he1_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos he1d hd_pos
        have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left he1_pos (he_eq ▸ heq)
        exact Prod.ext he_eq hk_eq
      have himg_eq : ∑ x ∈ d.divisors ×ˢ K, (1 : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) =
          ∑ r ∈ (d.divisors ×ˢ K).image (fun x : ℕ × ℕ => x.1 * x.2), (1 : ℝ) / (Nat.totient r : ℝ) :=
        (Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / (Nat.totient r : ℝ)) hinj).symm
      rw [himg_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)
      rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      exact hmaps x hx
    rw [hsum_eq, abs_mul, abs_div, abs_mul, hμ_abs, one_mul,
      abs_of_nonneg (Nat.cast_nonneg d), abs_of_pos hG_pos,
      abs_of_nonneg (by positivity : 0 ≤ (1 / (Nat.totient d : ℝ)) * ∑ k ∈ K, (1 : ℝ) / (Nat.totient k : ℝ))]
    have hrew2 : (d : ℝ) / selbergG P Q z * ((1 / (Nat.totient d : ℝ)) * ∑ k ∈ K, (1 : ℝ) / (Nat.totient k : ℝ)) =
        (((d : ℝ) / (Nat.totient d : ℝ)) * ∑ k ∈ K, (1 : ℝ) / (Nat.totient k : ℝ)) / selbergG P Q z := by ring
    rw [hrew2, div_le_one hG_pos]
    exact hprod_le
  · simp

/-- Exact Selberg quadratic form evaluation:
`∑_{d₁, d₂ ∈ smoothSet P Q z} λ_{d₁} λ_{d₂} / lcm(d₁, d₂) = 1 / selbergG P Q z`. -/
lemma selberg_quad_eq_inv_G {P Q z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ smoothSet P Q z, ∑ d₂ ∈ smoothSet P Q z,
      selbergLambda P Q z d₁ * selbergLambda P Q z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      1 / selbergG P Q z := by
  set S := smoothSet P Q z
  have hG_pos : 0 < selbergG P Q z := lt_of_lt_of_le zero_lt_one (selbergG_ge_one hz)
  have hlcm_id : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
      (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ m ∈ S, if m ∣ d₁ ∧ m ∣ d₂ then (Nat.totient m : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0 := by
    intro d₁ hd₁ d₂ hd₂
    have h1 : 0 < d₁ := smoothSet_pos hd₁
    have h2 : 0 < d₂ := smoothSet_pos hd₂
    have hgl : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have hlcm_pos : (0 : ℝ) < (Nat.lcm d₁ d₂ : ℝ) := by exact_mod_cast Nat.lcm_pos h1 h2
    have hsub : (Nat.gcd d₁ d₂).divisors ⊆ S := by
      intro m hm
      have hmd : m ∣ Nat.gcd d₁ d₂ := Nat.dvd_of_mem_divisors hm
      have hmd1 : m ∣ d₁ := hmd.trans (Nat.gcd_dvd_left d₁ d₂)
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmd1 h1
      have hm_le : m ≤ z := (Nat.le_of_dvd h1 hmd1).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
        (smoothSet_squarefree hd₁).squarefree_of_dvd hmd1,
        fun p hp hpm => smoothSet_prime_mem hd₁ hp (hpm.trans hmd1)⟩
    have hfilt : S.filter (fun m => m ∣ d₁ ∧ m ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
      ext m; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, h12⟩; exact ⟨h12, (Nat.gcd_pos_of_pos_left d₂ h1).ne'⟩
      · rintro ⟨h12, hne⟩; exact ⟨hsub (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h12.1 h12.2, hne⟩), h12⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_totient (Nat.gcd d₁ d₂)]
    have hglR : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by exact_mod_cast hgl
    have hd12_ne : (d₁ : ℝ) * (d₂ : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hlcm_pos.ne' hd12_ne, one_mul, mul_comm, hglR]; ring
  have hswap : ∑ d₁ ∈ S, ∑ d₂ ∈ S, selbergLambda P Q z d₁ * selbergLambda P Q z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ m ∈ S, (Nat.totient m : ℝ) * (∑ d ∈ S.filter (m ∣ ·), selbergLambda P Q z d / (d : ℝ)) ^ 2 := by
    have h1 : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
        selbergLambda P Q z d₁ * selbergLambda P Q z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ m ∈ S, (Nat.totient m : ℝ) *
          (if m ∣ d₁ then selbergLambda P Q z d₁ / (d₁ : ℝ) else 0) *
          (if m ∣ d₂ then selbergLambda P Q z d₂ / (d₂ : ℝ) else 0) := by
      intro d₁ hd₁ d₂ hd₂
      rw [div_eq_mul_one_div, hlcm_id d₁ hd₁ d₂ hd₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h1 : m ∣ d₁ <;> by_cases h2 : m ∣ d₂ <;> simp [h1, h2]
      ring
    calc ∑ d₁ ∈ S, ∑ d₂ ∈ S, selbergLambda P Q z d₁ * selbergLambda P Q z d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ m ∈ S, (Nat.totient m : ℝ) *
            (if m ∣ d₁ then selbergLambda P Q z d₁ / (d₁ : ℝ) else 0) *
            (if m ∣ d₂ then selbergLambda P Q z d₂ / (d₂ : ℝ) else 0) :=
          Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => h1 d₁ hd₁ d₂ hd₂
      _ = ∑ m ∈ S, ∑ d₁ ∈ S, ∑ d₂ ∈ S, (Nat.totient m : ℝ) *
            (if m ∣ d₁ then selbergLambda P Q z d₁ / (d₁ : ℝ) else 0) *
            (if m ∣ d₂ then selbergLambda P Q z d₂ / (d₂ : ℝ) else 0) := by
          trans (∑ d₁ ∈ S, ∑ m ∈ S, ∑ d₂ ∈ S, (Nat.totient m : ℝ) *
            (if m ∣ d₁ then selbergLambda P Q z d₁ / (d₁ : ℝ) else 0) *
            (if m ∣ d₂ then selbergLambda P Q z d₂ / (d₂ : ℝ) else 0))
          · exact Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ m ∈ S, (Nat.totient m : ℝ) * (∑ d ∈ S.filter (m ∣ ·), selbergLambda P Q z d / (d : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [sq, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => by ring
  have hinner : ∀ m ∈ S, ∑ d ∈ S.filter (m ∣ ·), selbergLambda P Q z d / (d : ℝ) =
      (ArithmeticFunction.moebius m : ℝ) / (selbergG P Q z * (Nat.totient m : ℝ)) := by
    intro m hm
    have hterm : ∀ d ∈ S.filter (m ∣ ·),
        selbergLambda P Q z d / (d : ℝ) =
          (1 / selbergG P Q z) * ∑ r ∈ S,
            if d ∣ r then (ArithmeticFunction.moebius d : ℝ) * ((1 : ℝ) / (Nat.totient r : ℝ)) else 0 := by
      intro d hd
      have hdS : d ∈ S := (Finset.mem_filter.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast smoothSet_pos hdS
      unfold selbergLambda
      simp only [show d ∈ smoothSet P Q z from hdS, ↓reduceIte]
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      field_simp [hd_pos.ne', hG_pos.ne']; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hmob : ∀ r ∈ S,
        ∑ d ∈ S.filter (m ∣ ·), (if d ∣ r then (ArithmeticFunction.moebius d : ℝ) * ((1 : ℝ) / (Nat.totient r : ℝ)) else 0) =
        if r = m then (ArithmeticFunction.moebius m : ℝ) * ((1 : ℝ) / (Nat.totient m : ℝ)) else 0 := by
      intro r hr
      by_cases hmr : m ∣ r
      · have hr_pos : 0 < r := smoothSet_pos hr
        have hrm_pos : 0 < r / m := Nat.div_pos (Nat.le_of_dvd hr_pos hmr) (smoothSet_pos hm)
        have hmul : m * (r / m) = r := Nat.mul_div_cancel' hmr
        have hcop_m : Nat.Coprime m (r / m) := coprime_of_mul_squarefree (hmul.symm ▸ smoothSet_squarefree hr)
        rw [← Finset.sum_filter]
        have hsum_k : ∑ d ∈ (S.filter (m ∣ ·)).filter (· ∣ r),
              (ArithmeticFunction.moebius d : ℝ) * ((1 : ℝ) / (Nat.totient r : ℝ)) =
            ((ArithmeticFunction.moebius m : ℝ) * ((1 : ℝ) / (Nat.totient r : ℝ))) *
              ∑ k ∈ (r / m).divisors, (ArithmeticFunction.moebius k : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun d _ => d / m) (fun d hd => ?_) (fun d₁ h1 d₂ h2 heq => ?_)
            (fun k hk => ?_) (fun d hd => ?_)
          · rcases Finset.mem_filter.mp hd with ⟨hd1, hdr⟩
            have hmd := (Finset.mem_filter.mp hd1).2
            refine Nat.mem_divisors.mpr ⟨?_, hrm_pos.ne'⟩
            have h1 : m * (d / m) = d := Nat.mul_div_cancel' hmd
            exact (Nat.mul_dvd_mul_iff_left (smoothSet_pos hm)).mp (by rw [h1, hmul]; exact hdr)
          · have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
            rw [← h1, ← h2, heq]
          · have hkrm : k ∣ r / m := Nat.dvd_of_mem_divisors hk
            have hmk_r : m * k ∣ r := by rw [← hmul]; exact Nat.mul_dvd_mul_left m hkrm
            have hmk_pos : 0 < m * k := Nat.mul_pos (smoothSet_pos hm) (Nat.pos_of_dvd_of_pos hkrm hrm_pos)
            have hmk_le : m * k ≤ z := (Nat.le_of_dvd hr_pos hmk_r).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
            have hmkS : m * k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmk_pos, hmk_le⟩,
              (smoothSet_squarefree hr).squarefree_of_dvd hmk_r,
              fun p hp hpmk => smoothSet_prime_mem hr hp (hpmk.trans hmk_r)⟩
            exact ⟨m * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmkS, dvd_mul_right m k⟩, hmk_r⟩,
              Nat.mul_div_cancel_left k (smoothSet_pos hm)⟩
          · rcases Finset.mem_filter.mp hd with ⟨hd1, hdr⟩
            have hmd := (Finset.mem_filter.mp hd1).2
            have hdm : m * (d / m) = d := Nat.mul_div_cancel' hmd
            have hdm_div : d / m ∣ r / m :=
              (Nat.mul_dvd_mul_iff_left (smoothSet_pos hm)).mp (by rw [hdm, hmul]; exact hdr)
            have hcop_dm : Nat.Coprime m (d / m) := hcop_m.coprime_dvd_right hdm_div
            have hμmul : ArithmeticFunction.moebius d =
                ArithmeticFunction.moebius m * ArithmeticFunction.moebius (d / m) := by
              conv_lhs => rw [← hdm]
              exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_dm
            rw [hμmul, Int.cast_mul]; ring
        rw [hsum_k]
        have hzeta : (∑ k ∈ (r / m).divisors, (ArithmeticFunction.moebius k : ℝ)) =
            if r / m = 1 then 1 else 0 := by
          have hzInt := ArithmeticFunction.moebius_mul_coe_zeta
          have h1 := congrArg (fun f : ArithmeticFunction ℤ => f (r / m)) hzInt
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
          simp only [ArithmeticFunction.natCoe_apply] at h1
          have h2 : ∑ x ∈ (r / m).divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta x.2 : ℤ) =
              ∑ k ∈ (r / m).divisors, ArithmeticFunction.moebius k := by
            rw [Nat.sum_divisorsAntidiagonal (fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta b : ℤ))]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : r / m / k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hrm_pos (Nat.dvd_of_mem_divisors hk))
              (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hk) hrm_pos)).ne'
            simp [ArithmeticFunction.zeta_apply, hne]
          rw [h2] at h1
          have h1R : (∑ k ∈ (r / m).divisors, (ArithmeticFunction.moebius k : ℝ)) =
              ((if r / m = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast h1
          split_ifs at h1R ⊢ <;> simpa using h1R
        rw [hzeta]
        by_cases hreq : r = m
        · subst hreq
          have hdiv1 : r / r = 1 := Nat.div_self hr_pos
          simp [hdiv1]
        · have hne1 : r / m ≠ 1 := fun h1 => hreq (by rw [← hmul, h1, mul_one])
          simp [hreq, hne1]
      · have hne : r ≠ m := fun h => hmr (h ▸ dvd_refl m)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hmd := (Finset.mem_filter.mp hd).2
        have hndr : ¬ d ∣ r := fun hdr => hmr (hmd.trans hdr)
        simp [hndr]
    rw [Finset.sum_congr rfl hmob, Finset.sum_ite_eq' S m]
    simp only [hm, ↓reduceIte]; ring
  rw [hswap]
  have hsq_term : ∀ m ∈ S,
      (Nat.totient m : ℝ) * (∑ d ∈ S.filter (m ∣ ·), selbergLambda P Q z d / (d : ℝ)) ^ 2 =
        (1 / selbergG P Q z ^ 2) * ((1 : ℝ) / (Nat.totient m : ℝ)) := by
    intro m hm
    rw [hinner m hm]
    have hμsq : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree (smoothSet_squarefree hm)]
      simp [← pow_mul]
    have hφm_ne : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (smoothSet_pos hm)).ne'
    rw [div_pow, hμsq, mul_pow]
    field_simp [hG_pos.ne', hφm_ne]
  rw [Finset.sum_congr rfl hsq_term, ← Finset.mul_sum]
  change (1 / selbergG P Q z ^ 2) * selbergG P Q z = 1 / selbergG P Q z
  field_simp [hG_pos.ne']

/-- Concrete non-vacuity witness for `SelbergWeights`. -/
example :
    selbergLambda 2 10 5 1 = 1 ∧ |selbergLambda 2 10 5 2| ≤ 1 :=
  ⟨selbergLambda_one (by omega), abs_selbergLambda_le_one 2 10 5 2⟩

end BallotBessel.ShortExpSum
