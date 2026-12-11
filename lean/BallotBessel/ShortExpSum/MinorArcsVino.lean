/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.ExpSumHelpers

/-!
# Vinogradov Minor-Arc Sum and Ramaré Identity (`MinorArcsVino`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) building blocks for
`MinorArcsDyadic` and `MinorArcs` (`MRT15` §3 / `TT25` §3.5):
1. `vinogradov_min_sum_bound`: Vinogradov's lemma bounding
   `∑ d ∈ Icc 1 P, min A (1 / (2 * distToInt (α * d)))` by `O((P / q + 1) * (A + q * (1 + log q)))`
   whenever `Nat.Coprime a.natAbs q` and `|α - a / q| ≤ 1 / q^2`.
2. `moebius_ramare_exact_of_pos_omega`: exact Ramaré identity for `μ` on `[P₁, P₂]`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset BallotBessel.NonPretentious

namespace BallotBessel.ShortExpSum

/-! ### Part 1: Geometric Sum on `Finset.Ioc` & Quantitative Vinogradov Lemma -/

/-- Clamped reciprocal-distance kernel `min(A, 1 / (2 * distToInt θ))`. -/
noncomputable def minDistKernel (A θ : ℝ) : ℝ :=
  if distToInt θ = 0 then A else min A (1 / (2 * distToInt θ))

lemma minDistKernel_nonneg {A : ℝ} (hA : 0 ≤ A) (θ : ℝ) : 0 ≤ minDistKernel A θ := by
  unfold minDistKernel
  split_ifs
  · exact hA
  · exact le_min hA (div_nonneg zero_le_one (by linarith [distToInt_nonneg θ]))

lemma minDistKernel_le_left (A θ : ℝ) : minDistKernel A θ ≤ A := by
  unfold minDistKernel; split_ifs; exact le_rfl; exact min_le_left _ _

lemma minDistKernel_le_inv {A θ : ℝ} (hpos : 0 < distToInt θ) :
    minDistKernel A θ ≤ 1 / (2 * distToInt θ) := by
  unfold minDistKernel; rw [ite_eq_right (fun h => absurd h hpos.ne')]; exact min_le_right _ _

private lemma abs_sub_round_le_any (x : ℝ) (k : ℤ) : |x - (round x : ℝ)| ≤ |x - (k : ℝ)| := by
  by_contra hlt
  push Not at hlt
  have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hdiff : |(round x : ℝ) - (k : ℝ)| < 1 := by
    have h1 := abs_sub_le (round x : ℝ) x (k : ℝ)
    rw [abs_sub_comm (round x : ℝ) x] at h1
    linarith
  have hdiffZ : |round x - k| < 1 := by exact_mod_cast hdiff
  have hlt1 := abs_lt.mp hdiffZ
  have heq : round x = k := by omega
  rw [heq] at hlt; exact lt_irrefl _ hlt

lemma distToInt_neg (θ : ℝ) : distToInt (-θ) = distToInt θ := by
  unfold distToInt
  have h1 : |-θ - (round (-θ) : ℝ)| ≤ |θ - (round θ : ℝ)| := by
    have := abs_sub_round_le_any (-θ) (-(round θ))
    push_cast at this
    rwa [show -θ - -(round θ : ℝ) = -(θ - (round θ : ℝ)) by ring, abs_neg] at this
  have h2 : |θ - (round θ : ℝ)| ≤ |-θ - (round (-θ) : ℝ)| := by
    have := abs_sub_round_le_any θ (-(round (-θ)))
    push_cast at this
    rwa [show θ - -(round (-θ) : ℝ) = -(-θ - (round (-θ) : ℝ)) by ring, abs_neg] at this
  exact le_antisymm h1 h2

/-- Geometric sum bound on any finite interval `Finset.Ioc L R`:
`‖∑ m ∈ Ioc L R, eReal (θ * m)‖ ≤ minDistKernel A θ` whenever `((R - L : ℕ) : ℝ) ≤ A`. -/
lemma norm_geom_sum_eReal_Ioc {L R : ℕ} {A θ : ℝ} (hLA : ((R - L : ℕ) : ℝ) ≤ A) :
    ‖∑ m ∈ Finset.Ioc L R, eReal (θ * (m : ℝ))‖ ≤ minDistKernel A θ := by
  have htriv : ‖∑ m ∈ Finset.Ioc L R, eReal (θ * (m : ℝ))‖ ≤ A := by
    calc ‖∑ m ∈ Finset.Ioc L R, eReal (θ * (m : ℝ))‖
        ≤ ∑ m ∈ Finset.Ioc L R, ‖eReal (θ * (m : ℝ))‖ := norm_sum_le _ _
      _ = ((Finset.Ioc L R).card : ℝ) := by simp [norm_eReal]
      _ = ((R - L : ℕ) : ℝ) := by rw [Nat.card_Ioc]
      _ ≤ A := hLA
  unfold minDistKernel
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    by_cases hLR : L < R
    · have hpos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h0)
      have hden_ge : 4 * distToInt θ ≤ ‖eReal θ - 1‖ := four_mul_distToInt_le_norm_eReal_sub_one θ
      have hden_pos : 0 < ‖eReal θ - 1‖ := lt_of_lt_of_le (by positivity) hden_ge
      have htele : (eReal θ - 1) * ∑ m ∈ Finset.Ioc L R, eReal (θ * (m : ℝ)) =
          eReal (θ * ((R + 1 : ℕ) : ℝ)) - eReal (θ * ((L + 1 : ℕ) : ℝ)) := by
        have hmap : ∑ m ∈ Finset.Ioc L R, eReal (θ * (m : ℝ)) =
            ∑ k ∈ Finset.range (R - L), eReal (θ * ((L + 1 + k : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun m _ => m - (L + 1)) (fun m hm => by rw [Finset.mem_Ioc] at hm; rw [Finset.mem_range]; omega)
            (fun a ha b hb h => by rw [Finset.mem_Ioc] at ha hb; omega)
            (fun k hk => ⟨L + 1 + k, Finset.mem_Ioc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
            (fun m hm => by rw [Finset.mem_Ioc] at hm; congr 2; exact_mod_cast (by omega : m = L + 1 + (m - (L + 1))))
        rw [hmap, Finset.mul_sum]
        have hterm : ∀ k : ℕ, (eReal θ - 1) * eReal (θ * ((L + 1 + k : ℕ) : ℝ)) =
            eReal (θ * ((L + 1 + (k + 1) : ℕ) : ℝ)) - eReal (θ * ((L + 1 + k : ℕ) : ℝ)) := fun k => by
          rw [sub_mul, one_mul, ← eReal_add]; congr 2; push_cast; ring
        simp_rw [hterm]
        rw [Finset.sum_range_sub (fun k => eReal (θ * ((L + 1 + k : ℕ) : ℝ))) (R - L)]
        have hEq : L + 1 + (R - L) = R + 1 := by omega
        rw [hEq, add_zero]
      have hnorm : ‖eReal θ - 1‖ * ‖∑ m ∈ Finset.Ioc L R, eReal (θ * (m : ℝ))‖ ≤ 2 := by
        rw [← norm_mul, htele]
        exact (norm_sub_le _ _).trans (by rw [norm_eReal, norm_eReal]; norm_num)
      calc ‖∑ m ∈ Finset.Ioc L R, eReal (θ * (m : ℝ))‖
          ≤ 2 / ‖eReal θ - 1‖ := (le_div_iff₀ hden_pos).mpr (by linarith)
        _ ≤ 2 / (4 * distToInt θ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
        _ = 1 / (2 * distToInt θ) := by ring
    · have hemp : Finset.Ioc L R = ∅ := Finset.Ioc_eq_empty_of_le (not_lt.mp hLR)
      rw [hemp, Finset.sum_empty, norm_zero]
      exact div_nonneg zero_le_one (by linarith [distToInt_nonneg θ])

/-- Single-block Vinogradov lemma over `q` consecutive integers `Icc (b + 1) (b + q)`:
if `Nat.Coprime a.natAbs q` and `|α - a / q| ≤ 1 / q^2`, then
`∑ d ∈ Icc (b + 1) (b + q), minDistKernel A (α * d) ≤ 5 * A + 2 * q * (1 + Real.log q)`. -/
lemma vinogradov_block_sum_le {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Nat.Coprime a.natAbs q)
    {α A : ℝ} (hA : 0 ≤ A) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (b : ℕ) :
    ∑ d ∈ Finset.Icc (b + 1) (b + q), minDistKernel A (α * (d : ℝ)) ≤
      5 * A + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Reindex `d = b + r` for `r ∈ Icc 1 q`
  have hreindex : ∑ d ∈ Finset.Icc (b + 1) (b + q), minDistKernel A (α * (d : ℝ)) =
      ∑ r ∈ Finset.Icc 1 q, minDistKernel A (α * ((b + r : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun d _ => d - b) (fun d hd => by rw [Finset.mem_Icc] at hd ⊢; omega)
      (fun d₁ h1 d₂ h2 h => by rw [Finset.mem_Icc] at h1 h2; omega)
      (fun r hr => ⟨b + r, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hr; omega, by rw [Finset.mem_Icc] at hr; omega⟩, by omega⟩)
      (fun d hd => by rw [Finset.mem_Icc] at hd; congr 3; omega)
  rw [hreindex]
  -- Write `α = a / q + β` with `|β| ≤ 1 / q^2`.
  -- Define `γ := α * b - (a * b) / q = β * b`, and let `m₀ := ⌊q * (α * b)⌋`.
  -- Then for every `r ∈ Icc 1 q`, `q * α * (b + r) = (q * α * b) + a * r + q * β * r`.
  -- Let `idx(r) := ((m₀ + a * r) % q).toNat ∈ range q` (a bijection on `Icc 1 q`!).
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  set m₀ : ℤ := ⌊(q : ℝ) * (α * (b : ℝ))⌋
  let idx : ℕ → ℕ := fun r => Int.toNat ((m₀ + a * (r : ℤ)) % (q : ℤ))
  have hidx_lt : ∀ r : ℕ, idx r < q := fun r => by
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hnn := Int.emod_nonneg (m₀ + a * (r : ℤ)) hqZ.ne'
    have hlt := Int.emod_lt_of_pos (m₀ + a * (r : ℤ)) hqZ
    dsimp only [idx]; omega
  have hidx_inj : Set.InjOn idx (Finset.Icc 1 q : Set ℕ) := by
    intro r₁ h1 r₂ h2 heq
    have hr1 := Finset.mem_Icc.mp h1
    have hr2 := Finset.mem_Icc.mp h2
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hnn1 := Int.emod_nonneg (m₀ + a * (r₁ : ℤ)) hqZ.ne'
    have hnn2 := Int.emod_nonneg (m₀ + a * (r₂ : ℤ)) hqZ.ne'
    have hmod : (m₀ + a * (r₁ : ℤ)) % (q : ℤ) = (m₀ + a * (r₂ : ℤ)) % (q : ℤ) := by
      dsimp only [idx] at heq; omega
    have hdvd : (q : ℤ) ∣ a * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      refine ⟨(m₀ + a * (r₁ : ℤ)) / (q : ℤ) - (m₀ + a * (r₂ : ℤ)) / (q : ℤ), ?_⟩
      have h1' := Int.mul_ediv_add_emod (m₀ + a * (r₁ : ℤ)) (q : ℤ)
      have h2' := Int.mul_ediv_add_emod (m₀ + a * (r₂ : ℤ)) (q : ℤ)
      linarith
    have hcopZ : IsCoprime a (q : ℤ) := by
      have h1' : IsCoprime (a.natAbs : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      rcases Int.natAbs_eq a with ha | ha
      · exact ha ▸ h1'
      · exact ha ▸ h1'.neg_left
    have hq_sub : (q : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := hcopZ.symm.dvd_of_dvd_mul_left hdvd
    rcases hq_sub with ⟨k, hk⟩
    have hlt : |(r₁ : ℤ) - (r₂ : ℤ)| < (q : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : 1 ≤ |k| := Int.one_le_abs hne
      have : (q : ℤ) ≤ |(q : ℤ) * k| := by rw [abs_mul, abs_of_pos hqZ]; nlinarith
      rw [← hk] at this; omega
    subst hk0; simp at hk; omega
  -- Distance lower bound for `r ∈ Icc 1 q` with `2 ≤ idx r ≤ q - 3`:
  -- `distToInt (α * (b + r)) ≥ min (idx r - 1) (q - 2 - idx r) / q`!
  have hdist_idx : ∀ r ∈ Finset.Icc 1 q, 2 ≤ idx r → idx r + 3 ≤ q →
      min ((idx r - 1 : ℕ) : ℝ) ((q - 2 - idx r : ℕ) : ℝ) / (q : ℝ) ≤ distToInt (α * ((b + r : ℕ) : ℝ)) := by
    intro r hr hlo hhi
    have hrI := Finset.mem_Icc.mp hr
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hnn := Int.emod_nonneg (m₀ + a * (r : ℤ)) hqZ.ne'
    have hidx_eq : ((idx r : ℕ) : ℤ) = (m₀ + a * (r : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg hnn
    set k_div : ℤ := (m₀ + a * (r : ℤ)) / (q : ℤ)
    have hdiv_mod : (q : ℤ) * k_div + (idx r : ℤ) = m₀ + a * (r : ℤ) := by
      rw [hidx_eq]; exact Int.mul_ediv_add_emod (m₀ + a * (r : ℤ)) (q : ℤ)
    -- `q * α * (b + r) = (q * α * b - m₀) + (m₀ + a * r) + q * β * r`
    -- `= q * k_div + idx r + δ_r` where `-1 ≤ δ_r < 2`!
    set δ_r : ℝ := ((q : ℝ) * (α * (b : ℝ)) - (m₀ : ℝ)) + (q : ℝ) * β * (r : ℝ)
    have hfrac_lo : 0 ≤ (q : ℝ) * (α * (b : ℝ)) - (m₀ : ℝ) := by linarith [Int.floor_le ((q : ℝ) * (α * (b : ℝ)))]
    have hfrac_hi : (q : ℝ) * (α * (b : ℝ)) - (m₀ : ℝ) < 1 := by linarith [Int.lt_floor_add_one ((q : ℝ) * (α * (b : ℝ)))]
    have hqβr : |(q : ℝ) * β * (r : ℝ)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hq_pos, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
      have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrI.2
      calc (q : ℝ) * |β| * (r : ℝ) ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) * (q : ℝ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left happrox hq_pos.le) hr_le (Nat.cast_nonneg r) (by positivity)
        _ = 1 := by field_simp [hq_pos.ne']
    have hδ_lo : -1 ≤ δ_r := by linarith [(abs_le.mp hqβr).1]
    have hδ_hi : δ_r ≤ 2 := by linarith [(abs_le.mp hqβr).2]
    have hqα_eq : (q : ℝ) * (α * ((b + r : ℕ) : ℝ)) = (q : ℝ) * (k_div : ℝ) + (idx r : ℝ) + δ_r := by
      have hdmR : (q : ℝ) * (k_div : ℝ) + (idx r : ℝ) = (m₀ : ℝ) + (a : ℝ) * (r : ℝ) := by exact_mod_cast hdiv_mod
      have hα_def : α = (a : ℝ) / (q : ℝ) + β := by dsimp only [β]; ring
      dsimp only [δ_r]; push_cast
      calc (q : ℝ) * (α * ((b : ℝ) + (r : ℝ)))
          = (q : ℝ) * (α * (b : ℝ)) + (q : ℝ) * (((a : ℝ) / (q : ℝ) + β) * (r : ℝ)) := by rw [← hα_def]; ring
        _ = (q : ℝ) * (α * (b : ℝ)) + (a : ℝ) * (r : ℝ) + (q : ℝ) * β * (r : ℝ) := by field_simp [hq_pos.ne']; ring
        _ = ((m₀ : ℝ) + (a : ℝ) * (r : ℝ)) + ((q : ℝ) * (α * (b : ℝ)) - (m₀ : ℝ)) + (q : ℝ) * β * (r : ℝ) := by ring
        _ = (q : ℝ) * (k_div : ℝ) + (idx r : ℝ) + (((q : ℝ) * (α * (b : ℝ)) - (m₀ : ℝ)) + (q : ℝ) * β * (r : ℝ)) := by
            rw [← hdmR]; ring
    set n_rnd : ℤ := round (α * ((b + r : ℕ) : ℝ))
    have hq_dist : (q : ℝ) * distToInt (α * ((b + r : ℕ) : ℝ)) =
        |(idx r : ℝ) + δ_r - (q : ℝ) * ((n_rnd - k_div : ℤ) : ℝ)| := by
      unfold distToInt
      conv_lhs => rw [← abs_of_pos hq_pos, ← abs_mul, mul_sub, hqα_eq]
      congr 1; rw [Int.cast_sub]; dsimp only [n_rnd]; ring
    rw [div_le_iff₀' hq_pos, hq_dist]
    set m_int : ℤ := n_rnd - k_div
    have hidx_δ_lo : ((idx r - 1 : ℕ) : ℝ) ≤ (idx r : ℝ) + δ_r := by
      rw [Nat.cast_sub (by omega : 1 ≤ idx r), Nat.cast_one]; linarith
    have hidx_δ_hi : (idx r : ℝ) + δ_r ≤ (q : ℝ) - ((q - 2 - idx r : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : idx r ≤ q - 2), Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; linarith
    have hm_cases : m_int ≤ 0 ∨ 1 ≤ m_int := by omega
    rcases hm_cases with hm0 | hm1
    · have hm0R : (m_int : ℝ) ≤ 0 := by exact_mod_cast hm0
      have hge : ((idx r - 1 : ℕ) : ℝ) ≤ (idx r : ℝ) + δ_r - (q : ℝ) * (m_int : ℝ) := by nlinarith
      exact (min_le_left _ _).trans (hge.trans (le_abs_self _))
    · have hm1R : (1 : ℝ) ≤ (m_int : ℝ) := by exact_mod_cast hm1
      have hge : ((q - 2 - idx r : ℕ) : ℝ) ≤ (q : ℝ) * (m_int : ℝ) - ((idx r : ℝ) + δ_r) := by nlinarith
      have habs : (q : ℝ) * (m_int : ℝ) - ((idx r : ℝ) + δ_r) ≤ |(idx r : ℝ) + δ_r - (q : ℝ) * (m_int : ℝ)| := by
        rw [← abs_neg, neg_sub]; exact le_abs_self _
      exact (min_le_right _ _).trans (hge.trans habs)
  -- Split `Icc 1 q` into edge residues (`idx r < 2 ∨ q < idx r + 3`, at most `5` elements),
  -- left-interior (`2 ≤ idx r ∧ idx r + 3 ≤ q ∧ idx r - 1 ≤ q - 2 - idx r`), and right-interior.
  set Edge := (Finset.Icc 1 q).filter (fun r => idx r < 2 ∨ q < idx r + 3)
  set Good := (Finset.Icc 1 q).filter (fun r => ¬ (idx r < 2 ∨ q < idx r + 3))
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 q) (fun r => idx r < 2 ∨ q < idx r + 3)]
  have hEdge_card : Edge.card ≤ 5 := by
    have himg : Edge.image idx ⊆ {0, 1, q - 2, q - 1, q - 3} := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
      have hlt := hidx_lt r
      have hor := (Finset.mem_filter.mp hr).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hinjE : Set.InjOn idx (Edge : Set ℕ) := hidx_inj.mono (Finset.filter_subset _ _)
    calc Edge.card = (Edge.image idx).card := (Finset.card_image_of_injOn hinjE).symm
      _ ≤ ({0, 1, q - 2, q - 1, q - 3} : Finset ℕ).card := Finset.card_le_card himg
      _ ≤ 5 := by
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (by simp)))))))
  have hEdge_sum : ∑ r ∈ Edge, minDistKernel A (α * ((b + r : ℕ) : ℝ)) ≤ 5 * A := by
    calc ∑ r ∈ Edge, minDistKernel A (α * ((b + r : ℕ) : ℝ))
        ≤ ∑ _r ∈ Edge, A := Finset.sum_le_sum fun r _ => minDistKernel_le_left A _
      _ = (Edge.card : ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * A := mul_le_mul_of_nonneg_right (by exact_mod_cast hEdge_card) hA
  set GoodL := Good.filter (fun r => idx r - 1 ≤ q - 2 - idx r)
  set GoodR := Good.filter (fun r => ¬ (idx r - 1 ≤ q - 2 - idx r))
  have hGood_split : ∑ r ∈ Good, minDistKernel A (α * ((b + r : ℕ) : ℝ)) =
      (∑ r ∈ GoodL, minDistKernel A (α * ((b + r : ℕ) : ℝ))) +
      (∑ r ∈ GoodR, minDistKernel A (α * ((b + r : ℕ) : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not Good _ _).symm
  have hGoodL_le : ∑ r ∈ GoodL, minDistKernel A (α * ((b + r : ℕ) : ℝ)) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    let g : ℕ → ℕ := fun r => idx r - 1
    have hpt : ∀ r ∈ GoodL, minDistKernel A (α * ((b + r : ℕ) : ℝ)) ≤ (q : ℝ) * ((1 : ℝ) / (g r : ℝ)) := by
      intro r hr
      have hrG := (Finset.mem_filter.mp hr).1
      have hlr := (Finset.mem_filter.mp hr).2
      have hrI := (Finset.mem_filter.mp hrG).1
      have hnot := (Finset.mem_filter.mp hrG).2
      have hlo : 2 ≤ idx r := by omega
      have hhi : idx r + 3 ≤ q := by omega
      have hd := hdist_idx r hrI hlo hhi
      have hmin_eq : min ((idx r - 1 : ℕ) : ℝ) ((q - 2 - idx r : ℕ) : ℝ) = (g r : ℝ) :=
        min_eq_left (by exact_mod_cast hlr)
      have hg_pos : (0 : ℝ) < (g r : ℝ) := by dsimp only [g]; exact_mod_cast (by omega : 0 < idx r - 1)
      have hd' : (g r : ℝ) / (q : ℝ) ≤ distToInt (α * ((b + r : ℕ) : ℝ)) := by
        rwa [hmin_eq] at hd
      have hpos : 0 < distToInt (α * ((b + r : ℕ) : ℝ)) := lt_of_lt_of_le (by positivity) hd'
      calc minDistKernel A (α * ((b + r : ℕ) : ℝ))
          ≤ 1 / (2 * distToInt (α * ((b + r : ℕ) : ℝ))) := minDistKernel_le_inv hpos
        _ ≤ 1 / (2 * ((g r : ℝ) / (q : ℝ))) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        _ ≤ (q : ℝ) * ((1 : ℝ) / (g r : ℝ)) := by
            have hrew : 1 / (2 * ((g r : ℝ) / (q : ℝ))) = (1 / 2 : ℝ) * ((q : ℝ) * ((1 : ℝ) / (g r : ℝ))) := by
              field_simp [hq_pos.ne', hg_pos.ne']
            rw [hrew]; linarith [show (0 : ℝ) ≤ (q : ℝ) * ((1 : ℝ) / (g r : ℝ)) by positivity]
    have hg_inj : Set.InjOn g (GoodL : Set ℕ) := fun r₁ h1 r₂ h2 heq => by
      have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1)
      have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1)
      have hidx_eq : idx r₁ = idx r₂ := by dsimp only [g] at heq; omega
      exact hidx_inj h1'.1 h2'.1 hidx_eq
    have hg_sub : GoodL.image g ⊆ Finset.Icc 1 q := by
      intro m hm; rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
      have hnot := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      have hlt := hidx_lt r
      exact Finset.mem_Icc.mpr ⟨by dsimp only [g]; omega, by dsimp only [g]; omega⟩
    calc ∑ r ∈ GoodL, minDistKernel A (α * ((b + r : ℕ) : ℝ))
        ≤ ∑ r ∈ GoodL, (q : ℝ) * ((1 : ℝ) / (g r : ℝ)) := Finset.sum_le_sum hpt
      _ = (q : ℝ) * ∑ r ∈ GoodL, (1 : ℝ) / (g r : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (q : ℝ) * ∑ m ∈ GoodL.image g, (1 : ℝ) / (m : ℝ) := by rw [Finset.sum_image hg_inj]
      _ ≤ (q : ℝ) * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun _ _ _ => by positivity) hq_pos.le
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hq) hq_pos.le
  have hGoodR_le : ∑ r ∈ GoodR, minDistKernel A (α * ((b + r : ℕ) : ℝ)) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    let g : ℕ → ℕ := fun r => q - 2 - idx r
    have hpt : ∀ r ∈ GoodR, minDistKernel A (α * ((b + r : ℕ) : ℝ)) ≤ (q : ℝ) * ((1 : ℝ) / (g r : ℝ)) := by
      intro r hr
      have hrG := (Finset.mem_filter.mp hr).1
      have hlr := (Finset.mem_filter.mp hr).2
      have hrI := (Finset.mem_filter.mp hrG).1
      have hnot := (Finset.mem_filter.mp hrG).2
      have hlo : 2 ≤ idx r := by omega
      have hhi : idx r + 3 ≤ q := by omega
      have hd := hdist_idx r hrI hlo hhi
      have hmin_eq : min ((idx r - 1 : ℕ) : ℝ) ((q - 2 - idx r : ℕ) : ℝ) = (g r : ℝ) :=
        min_eq_right (by exact_mod_cast (by omega : q - 2 - idx r ≤ idx r - 1))
      have hg_pos : (0 : ℝ) < (g r : ℝ) := by dsimp only [g]; exact_mod_cast (by omega : 0 < q - 2 - idx r)
      have hd' : (g r : ℝ) / (q : ℝ) ≤ distToInt (α * ((b + r : ℕ) : ℝ)) := by
        rwa [hmin_eq] at hd
      have hpos : 0 < distToInt (α * ((b + r : ℕ) : ℝ)) := lt_of_lt_of_le (by positivity) hd'
      calc minDistKernel A (α * ((b + r : ℕ) : ℝ))
          ≤ 1 / (2 * distToInt (α * ((b + r : ℕ) : ℝ))) := minDistKernel_le_inv hpos
        _ ≤ 1 / (2 * ((g r : ℝ) / (q : ℝ))) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        _ ≤ (q : ℝ) * ((1 : ℝ) / (g r : ℝ)) := by
            have hrew : 1 / (2 * ((g r : ℝ) / (q : ℝ))) = (1 / 2 : ℝ) * ((q : ℝ) * ((1 : ℝ) / (g r : ℝ))) := by
              field_simp [hq_pos.ne', hg_pos.ne']
            rw [hrew]; linarith [show (0 : ℝ) ≤ (q : ℝ) * ((1 : ℝ) / (g r : ℝ)) by positivity]
    have hg_inj : Set.InjOn g (GoodR : Set ℕ) := fun r₁ h1 r₂ h2 heq => by
      have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1)
      have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1)
      have hidx_eq : idx r₁ = idx r₂ := by dsimp only [g] at heq; omega
      exact hidx_inj h1'.1 h2'.1 hidx_eq
    have hg_sub : GoodR.image g ⊆ Finset.Icc 1 q := by
      intro m hm; rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
      have hnot := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      exact Finset.mem_Icc.mpr ⟨by dsimp only [g]; omega, by dsimp only [g]; omega⟩
    calc ∑ r ∈ GoodR, minDistKernel A (α * ((b + r : ℕ) : ℝ))
        ≤ ∑ r ∈ GoodR, (q : ℝ) * ((1 : ℝ) / (g r : ℝ)) := Finset.sum_le_sum hpt
      _ = (q : ℝ) * ∑ r ∈ GoodR, (1 : ℝ) / (g r : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (q : ℝ) * ∑ m ∈ GoodR.image g, (1 : ℝ) / (m : ℝ) := by rw [Finset.sum_image hg_inj]
      _ ≤ (q : ℝ) * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun _ _ _ => by positivity) hq_pos.le
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hq) hq_pos.le
  linarith [hEdge_sum, hGood_split, hGoodL_le, hGoodR_le]

private lemma sum_biUnion_le_of_nonneg {ι : Type*} (s : Finset ι)
    (t : ι → Finset ℕ) (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hun : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
      linarith
    linarith

/-- **Quantitative Vinogradov Lemma (`vinogradov_min_sum_bound`):**
For `1 ≤ P`, `1 ≤ q`, `Nat.Coprime a.natAbs q`, `|α - a / q| ≤ 1 / q^2`, and `0 ≤ A`:
`∑ d ∈ Icc 1 P, minDistKernel A (α * d) ≤ ((P : ℝ) / (q : ℝ) + 1) * (5 * A + 2 * q * (1 + Real.log q))`. -/
theorem vinogradov_min_sum_bound {P q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Nat.Coprime a.natAbs q)
    {α A : ℝ} (hA : 0 ≤ A) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ d ∈ Finset.Icc 1 P, minDistKernel A (α * (d : ℝ)) ≤
      ((P : ℝ) / (q : ℝ) + 1) * (5 * A + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  set K : ℕ := P / q + 1
  have hcov : Finset.Icc 1 P ⊆ (Finset.range K).biUnion (fun k => Finset.Icc (k * q + 1) (k * q + q)) := by
    intro d hd
    have hdI := Finset.mem_Icc.mp hd
    set k := (d - 1) / q
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have h1 : (d - 1) / q ≤ P / q := Nat.div_le_div_right (by omega)
      dsimp only [K]; omega
    · have h1 : k * q ≤ d - 1 := Nat.div_mul_le_self (d - 1) q
      omega
    · have h1 := Nat.div_add_mod (d - 1) q
      have h2 := Nat.mod_lt (d - 1) hq
      have h3 : k * q = q * ((d - 1) / q) := by dsimp only [k]; rw [mul_comm]
      omega
  have hK_le : (K : ℝ) ≤ (P : ℝ) / (q : ℝ) + 1 := by
    dsimp only [K]; push_cast
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h1 : ((P / q : ℕ) : ℝ) ≤ (P : ℝ) / (q : ℝ) := (le_div_iff₀ hq_pos).mpr (by exact_mod_cast Nat.div_mul_le_self P q)
    linarith
  have hblk_nn : 0 ≤ 5 * A + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    positivity
  calc ∑ d ∈ Finset.Icc 1 P, minDistKernel A (α * (d : ℝ))
      ≤ ∑ d ∈ (Finset.range K).biUnion (fun k => Finset.Icc (k * q + 1) (k * q + q)),
          minDistKernel A (α * (d : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => minDistKernel_nonneg hA _
    _ ≤ ∑ k ∈ Finset.range K, ∑ d ∈ Finset.Icc (k * q + 1) (k * q + q),
          minDistKernel A (α * (d : ℝ)) :=
        sum_biUnion_le_of_nonneg _ _ (fun d => minDistKernel A (α * (d : ℝ)))
          (fun _ => minDistKernel_nonneg hA _)
    _ ≤ ∑ _k ∈ Finset.range K, (5 * A + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        Finset.sum_le_sum fun k _ => vinogradov_block_sum_le hq hcop hA happrox (k * q)
    _ = (K : ℝ) * (5 * A + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((P : ℝ) / (q : ℝ) + 1) * (5 * A + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        mul_le_mul_of_nonneg_right hK_le hblk_nn

/-! ### Part 2: Exact Ramaré Identity for `μ` and Dyadic 2nd-Moment Minor-Arc Bound -/

/-- Exact Ramaré identity for `μ`: whenever `n ≥ 1` has at least one prime factor in `S`
(a finset of primes), `(μ n : ℂ) = - ∑ p ∈ S.filter (fun p => p ∣ n ∧ ¬ p ∣ n / p), (μ (n / p) : ℂ) / (ω_S(n / p) + 1)`. -/
lemma moebius_ramare_exact_of_pos_omega {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (_hn : 1 ≤ n) (hpos : 0 < (S.filter (· ∣ n)).card) :
    (ArithmeticFunction.moebius n : ℂ) =
      - ∑ p ∈ S.filter (fun p => p ∣ n ∧ ¬ p ∣ n / p),
          (ArithmeticFunction.moebius (n / p) : ℂ) / (((S.filter (· ∣ n / p)).card + 1 : ℕ) : ℂ) := by
  by_cases hsq : Squarefree n
  · have hfilt_eq : S.filter (fun p => p ∣ n ∧ ¬ p ∣ n / p) = S.filter (· ∣ n) := by
      ext p; simp only [Finset.mem_filter, and_congr_right_iff]
      intro hpS
      constructor
      · exact fun h => h.1
      · intro hpn
        refine ⟨hpn, fun hpnp => ?_⟩
        have hpr := hS p hpS
        have hp2 : p * p ∣ n := by
          rcases hpnp with ⟨k, hk⟩
          exact ⟨k, by rw [← Nat.mul_div_cancel' hpn, hk]; ring⟩
        exact hpr.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
    rw [hfilt_eq]
    have hterm : ∀ p ∈ S.filter (· ∣ n),
        (ArithmeticFunction.moebius (n / p) : ℂ) / (((S.filter (· ∣ n / p)).card + 1 : ℕ) : ℂ) =
        -(ArithmeticFunction.moebius n : ℂ) / (((S.filter (· ∣ n)).card : ℕ) : ℂ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpn⟩
      have hpr := hS p hpS
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
      have hcop : Nat.Coprime p (n / p) := hpr.coprime_iff_not_dvd.mpr fun hpnp =>
        hpr.ne_one (Nat.isUnit_iff.mp (hsq p (by rcases hpnp with ⟨k, hk⟩; exact ⟨k, by rw [← hmul, hk]; ring⟩)))
      have hμ : (ArithmeticFunction.moebius n : ℂ) = -(ArithmeticFunction.moebius (n / p) : ℂ) := by
        conv_lhs => rw [← hmul]
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hpr]
        push_cast; ring
      have herase : S.filter (· ∣ n / p) = (S.filter (· ∣ n)).erase p := by
        ext q; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hqS, hqnp⟩
          refine ⟨fun hqp => ?_, hqS, hqnp.trans ⟨p, by rw [mul_comm, hmul]⟩⟩
          rw [hqp] at hqnp
          exact hpr.ne_one (Nat.isUnit_iff.mp (hsq p (by rcases hqnp with ⟨k, hk⟩; exact ⟨k, by rw [← hmul, hk]; ring⟩)))
        · rintro ⟨hne, hqS, hqn⟩
          refine ⟨hqS, ?_⟩
          have hqr := hS q hqS
          rw [← hmul] at hqn
          rcases hqr.dvd_mul.mp hqn with hqp | hqnp
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hqr hpr).mp hqp) hne
          · exact hqnp
      have hcard : (S.filter (· ∣ n / p)).card + 1 = (S.filter (· ∣ n)).card := by
        rw [herase, Finset.card_erase_add_one hp]
      rw [hcard, hμ]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hc_ne : (((S.filter (· ∣ n)).card : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    field_simp [hc_ne]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero]
    symm; rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpn, hpnp⟩
    have hpr := hS p hpS
    have hnsq : ¬ Squarefree (n / p) := by
      intro hsq_np
      apply hsq
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
      have hcop : Nat.Coprime p (n / p) := hpr.coprime_iff_not_dvd.mpr hpnp
      rw [← hmul]
      exact (Nat.squarefree_mul hcop).mpr ⟨hpr.squarefree, hsq_np⟩
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp

/-- Concrete non-vacuity witness for `MinorArcsVino`. -/
example :
    ∑ d ∈ Finset.Icc (1 : ℕ) 5, minDistKernel 3 ((1 / 5 : ℝ) * (d : ℝ)) ≤
      ((5 : ℝ) / (5 : ℝ) + 1) * (5 * 3 + 2 * (5 : ℝ) * (1 + Real.log (5 : ℝ))) :=
  vinogradov_min_sum_bound (P := 5) (q := 5) (a := 1) (by omega) (by decide) (by norm_num) (by simp)

end BallotBessel.ShortExpSum
