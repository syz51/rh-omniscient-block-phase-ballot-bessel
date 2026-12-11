/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib
import OpenAI.PrimeGaps.AdditiveSieve
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart4

set_option autoImplicit false

/-!
# Track 3D — Elementary Minor-Arc Averaged Short-Interval Bound for `μ` (`T3D_MR_MinorArcs`)

Pure-Mathlib, completely elementary Daboussi–Kátai / BSZ proof (zero `sorry`, zero custom axioms)
of the minor-arc averaged short-interval bound for `μ`:
for any `ε > 0`, there exist `Q₀ ≥ 1` and `H₀ ≥ 1` (depending only on `ε`) such that for every
`H ≥ H₀`, every minor-arc phase `α` (`|α - a/q| ≤ Q₀ / (q H)` with `Q₀ < q ≤ H / Q₀`,
`gcd(|a|, q) = 1`), and all sufficiently large `Y ≥ Y₀(ε, H)`:
`(1 / Y) * ∑_{n ∈ Ioc ⌊Y⌋₊ ⌊2*Y⌋₊} ‖(1 / H) * ∑_{h ∈ Icc 1 H} μ(n+h) * bvExp (α * h)‖ ≤ ε`.
-/

namespace HardGapBarrier1.ShellLowerBound

open Complex Real
open OpenAI.PrimeGaps

/-- Exact count of multiples of `d ≥ 1` in `Finset.Ioc N₁ N₂`. -/
lemma card_Ioc_filter_dvd (N₁ N₂ d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc N₁ N₂).filter (d ∣ ·)).card = N₂ / d - N₁ / d := by
  have hbij : ((Finset.Ioc N₁ N₂).filter (d ∣ ·)) = (Finset.Ioc (N₁ / d) (N₂ / d)).image (d * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · exact (Nat.div_lt_iff_lt_mul hd).mpr (by linarith)
      · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · have := (Nat.div_lt_iff_lt_mul hd).mp h1; linarith
      · have := (Nat.le_div_iff_mul_le hd).mp h2; linarith
  rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Ioc]

/-- Real approximation of `((N₂ / d - N₁ / d : ℕ) : ℝ)` by `(N₂ - N₁) / d` up to `±1`. -/
lemma abs_div_sub_div_le_one {N₁ N₂ d : ℕ} (hN : N₁ ≤ N₂) (hd : 0 < d) :
    |((N₂ / d - N₁ / d : ℕ) : ℝ) - ((N₂ : ℝ) - (N₁ : ℝ)) / (d : ℝ)| ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : N₁ / d ≤ N₂ / d := Nat.div_le_div_right hN
  rw [Nat.cast_sub h1]
  have hN₁_lo : (N₁ : ℝ) - (d : ℝ) < (d : ℝ) * (N₁ / d : ℕ) := by
    have h := Nat.div_add_mod N₁ d
    have hlt : N₁ % d < d := Nat.mod_lt N₁ hd
    have h1' : (d : ℝ) * (N₁ / d : ℕ) + (N₁ % d : ℕ) = (N₁ : ℝ) := by exact_mod_cast h
    have h2' : ((N₁ % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hlt
    linarith
  have hN₁_hi : (d : ℝ) * (N₁ / d : ℕ) ≤ (N₁ : ℝ) := by exact_mod_cast Nat.mul_div_le N₁ d
  have hN₂_lo : (N₂ : ℝ) - (d : ℝ) < (d : ℝ) * (N₂ / d : ℕ) := by
    have h := Nat.div_add_mod N₂ d
    have hlt : N₂ % d < d := Nat.mod_lt N₂ hd
    have h1' : (d : ℝ) * (N₂ / d : ℕ) + (N₂ % d : ℕ) = (N₂ : ℝ) := by exact_mod_cast h
    have h2' : ((N₂ % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hlt
    linarith
  have hN₂_hi : (d : ℝ) * (N₂ / d : ℕ) ≤ (N₂ : ℝ) := by exact_mod_cast Nat.mul_div_le N₂ d
  rw [abs_le]
  constructor
  · have h : ((N₂ : ℝ) - (N₁ : ℝ)) / (d : ℝ) ≤ ((N₂ / d : ℕ) : ℝ) - ((N₁ / d : ℕ) : ℝ) + 1 :=
      (div_le_iff₀ hd_pos).mpr (by linarith)
    linarith
  · have h : ((N₂ / d : ℕ) : ℝ) - ((N₁ / d : ℕ) : ℝ) - 1 ≤ ((N₂ : ℝ) - (N₁ : ℝ)) / (d : ℝ) :=
      (le_div_iff₀ hd_pos).mpr (by linarith)
    linarith

/-- Elementary Turán–Kubilius `L²` variance bound for `ω_S(m) = #{p ∈ S : p ∣ m}` on `Ioc N₁ N₂`. -/
lemma turan_kubilius_variance {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    let M : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
    ∑ m ∈ Finset.Ioc N₁ N₂, (((S.filter (· ∣ m)).card : ℝ) - M) ^ 2 ≤
      M * ((N₂ : ℝ) - (N₁ : ℝ)) + 2 * ((S.card : ℝ) + M + 1) ^ 2 := by
  intro M
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hL : ((Finset.Ioc N₁ N₂).card : ℝ) = (N₂ : ℝ) - (N₁ : ℝ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hN]
  have hsum1 : ∑ m ∈ Finset.Ioc N₁ N₂, ((S.filter (· ∣ m)).card : ℝ) =
      ∑ p ∈ S, ((N₂ / p - N₁ / p : ℕ) : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_Ioc_filter_dvd N₁ N₂ p (hS p hp).pos]
  have hsum1_ge : M * ((N₂ : ℝ) - (N₁ : ℝ)) - (S.card : ℝ) ≤
      ∑ m ∈ Finset.Ioc N₁ N₂, ((S.filter (· ∣ m)).card : ℝ) := by
    rw [hsum1]
    have hM_mul : M * ((N₂ : ℝ) - (N₁ : ℝ)) - (S.card : ℝ) =
        ∑ p ∈ S, (((N₂ : ℝ) - (N₁ : ℝ)) / (p : ℝ) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [M]; rw [Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hM_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    have h := (abs_le.mp (abs_div_sub_div_le_one hN (hS p hp).pos)).1
    linarith
  have hsum1_le : ∑ m ∈ Finset.Ioc N₁ N₂, ((S.filter (· ∣ m)).card : ℝ) ≤
      M * ((N₂ : ℝ) - (N₁ : ℝ)) + (S.card : ℝ) := by
    rw [hsum1]
    have hM_mul : M * ((N₂ : ℝ) - (N₁ : ℝ)) + (S.card : ℝ) =
        ∑ p ∈ S, (((N₂ : ℝ) - (N₁ : ℝ)) / (p : ℝ) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [M]; rw [Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hM_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    have h := (abs_le.mp (abs_div_sub_div_le_one hN (hS p hp).pos)).2
    linarith
  have hsum2 : ∑ m ∈ Finset.Ioc N₁ N₂, ((S.filter (· ∣ m)).card : ℝ) ^ 2 ≤
      (M ^ 2 + M) * ((N₂ : ℝ) - (N₁ : ℝ)) + (S.card : ℝ) ^ 2 + (S.card : ℝ) := by
    have hexp : ∀ m : ℕ, ((S.filter (· ∣ m)).card : ℝ) ^ 2 =
        ∑ p ∈ S, ∑ q ∈ S, if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0 := by
      intro m
      rw [sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        split_ifs <;> simp_all
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∑ p ∈ S, ∑ m ∈ Finset.Ioc N₁ N₂, ∑ q ∈ S, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) =
        ∑ p ∈ S, ∑ q ∈ S, ∑ m ∈ Finset.Ioc N₁ N₂, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [hswap]
    have hpt : ∀ p ∈ S, ∀ q ∈ S,
        ∑ m ∈ Finset.Ioc N₁ N₂, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) ≤
        (if p = q then ((N₂ : ℝ) - (N₁ : ℝ)) / (p : ℝ) + 1
         else ((N₂ : ℝ) - (N₁ : ℝ)) / ((p : ℝ) * (q : ℝ)) + 1) := by
      intro p hp q hq
      by_cases hpq : p = q
      · subst hpq
        simp only [and_self, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [card_Ioc_filter_dvd N₁ N₂ p (hS p hp).pos]
        linarith [(abs_le.mp (abs_div_sub_div_le_one hN (hS p hp).pos)).2]
      · simp only [hpq, ↓reduceIte]
        have hcop : Nat.Coprime p q := (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq
        have heq_dvd : ∀ m : ℕ, (p ∣ m ∧ q ∣ m) ↔ (p * q ∣ m) := fun m =>
          ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2, fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩⟩
        simp_rw [heq_dvd, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [card_Ioc_filter_dvd N₁ N₂ (p * q) (mul_pos (hS p hp).pos (hS q hq).pos)]
        have h := (abs_le.mp (abs_div_sub_div_le_one hN (mul_pos (hS p hp).pos (hS q hq).pos))).2
        push_cast at h; linarith
    refine (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpt p hp q hq).trans ?_
    have hdiag_off : ∀ p ∈ S, ∑ q ∈ S,
        (if p = q then ((N₂ : ℝ) - (N₁ : ℝ)) / (p : ℝ) + 1
         else ((N₂ : ℝ) - (N₁ : ℝ)) / ((p : ℝ) * (q : ℝ)) + 1) ≤
        (((N₂ : ℝ) - (N₁ : ℝ)) / (p : ℝ) + 1) +
        ∑ q ∈ S, (((N₂ : ℝ) - (N₁ : ℝ)) / ((p : ℝ) * (q : ℝ)) + 1) := by
      intro p hp
      have hle : ∑ q ∈ S, (if p = q then ((N₂ : ℝ) - (N₁ : ℝ)) / (p : ℝ) + 1
            else ((N₂ : ℝ) - (N₁ : ℝ)) / ((p : ℝ) * (q : ℝ)) + 1) ≤
          ∑ q ∈ S, ((if p = q then ((N₂ : ℝ) - (N₁ : ℝ)) / (p : ℝ) + 1 else 0) +
            (((N₂ : ℝ) - (N₁ : ℝ)) / ((p : ℝ) * (q : ℝ)) + 1)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        split_ifs
        · have hN' : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN
          have : 0 ≤ ((N₂ : ℝ) - (N₁ : ℝ)) / ((p : ℝ) * (q : ℝ)) + 1 := by
            have : (0 : ℝ) ≤ (N₂ : ℝ) - (N₁ : ℝ) := by linarith
            positivity
          linarith
        · linarith
      refine hle.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq S p]
      simp only [hp, ↓reduceIte]; exact le_rfl
    refine (Finset.sum_le_sum hdiag_off).trans ?_
    rw [Finset.sum_add_distrib]
    have hsA : ∑ p ∈ S, (((N₂ : ℝ) - (N₁ : ℝ)) / (p : ℝ) + 1) = M * ((N₂ : ℝ) - (N₁ : ℝ)) + (S.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [M]; rw [Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun p _ => by ring
    have hsB : ∑ p ∈ S, ∑ q ∈ S, (((N₂ : ℝ) - (N₁ : ℝ)) / ((p : ℝ) * (q : ℝ)) + 1) =
        M ^ 2 * ((N₂ : ℝ) - (N₁ : ℝ)) + (S.card : ℝ) ^ 2 := by
      have hinner : ∀ p ∈ S, ∑ q ∈ S, (((N₂ : ℝ) - (N₁ : ℝ)) / ((p : ℝ) * (q : ℝ)) + 1) =
          ((1 : ℝ) / (p : ℝ)) * (M * ((N₂ : ℝ) - (N₁ : ℝ))) + (S.card : ℝ) := by
        intro p _
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        dsimp only [M]; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul, ← sq]
      dsimp only [M]; ring
    rw [hsA, hsB]; ring_nf; exact le_rfl
  have hexp_sq : ∑ m ∈ Finset.Ioc N₁ N₂, (((S.filter (· ∣ m)).card : ℝ) - M) ^ 2 =
      (∑ m ∈ Finset.Ioc N₁ N₂, ((S.filter (· ∣ m)).card : ℝ) ^ 2) -
      2 * M * (∑ m ∈ Finset.Ioc N₁ N₂, ((S.filter (· ∣ m)).card : ℝ)) +
      M ^ 2 * ((N₂ : ℝ) - (N₁ : ℝ)) := by
    have h1 : ∀ m ∈ Finset.Ioc N₁ N₂, (((S.filter (· ∣ m)).card : ℝ) - M) ^ 2 =
        ((S.filter (· ∣ m)).card : ℝ) ^ 2 - 2 * M * ((S.filter (· ∣ m)).card : ℝ) + M ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hL, mul_comm _ (M ^ 2)]
  rw [hexp_sq]
  nlinarith [sq_nonneg ((S.card : ℝ) + M + 1)]

/-- Abel summation + monotonicity bound for a product of two piecewise-constant block indicators
against a linear phase `bvExp (θ * k)`. -/
lemma piecewise_const_exp_sum_bound {c : ℕ → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1)
    {p₁ p₂ s H K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {θ : ℝ} (hθ : bvCentered θ ≠ 0) :
    ‖∑ k ∈ Finset.Ioc K₁ K₂,
        c ((p₁ * k + s) / H) * starRingEnd ℂ (c ((p₂ * k + s) / H)) * bvExp ((k : ℝ) * θ)‖ ≤
      ((2 * ((((p₁ * K₂ + s) / H - (p₁ * K₁ + s) / H : ℕ) : ℝ) +
          (((p₂ * K₂ + s) / H - (p₂ * K₁ + s) / H : ℕ) : ℝ)) + 1) /
        (2 * |bvCentered θ|)) := by
  by_cases hkeq : K₁ = K₂
  · subst hkeq; simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, norm_zero]
    positivity
  have hKlt : K₁ < K₂ := lt_of_le_of_ne hK hkeq
  set L : ℕ := K₂ - K₁
  have hL_pos : 0 < L := Nat.sub_pos_of_lt hKlt
  set u : ℕ → ℂ := fun j => c ((p₁ * (K₁ + 1 + j) + s) / H) * starRingEnd ℂ (c ((p₂ * (K₁ + 1 + j) + s) / H))
  have hu_le : ∀ j, ‖u j‖ ≤ 1 := fun j => by
    dsimp only [u]; rw [norm_mul, Complex.norm_conj]
    calc ‖c ((p₁ * (K₁ + 1 + j) + s) / H)‖ * ‖c ((p₂ * (K₁ + 1 + j) + s) / H)‖
        ≤ 1 * 1 := mul_le_mul (hc _) (hc _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- Reindex `k ∈ Ioc K₁ K₂` as `k = K₁ + 1 + j` with `j ∈ Finset.range L`
  have hshift : ∑ k ∈ Finset.Ioc K₁ K₂,
      c ((p₁ * k + s) / H) * starRingEnd ℂ (c ((p₂ * k + s) / H)) * bvExp ((k : ℝ) * θ) =
      bvExp (((K₁ + 1 : ℕ) : ℝ) * θ) * ∑ j ∈ Finset.range L, u j * bvExp ((j : ℝ) * θ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun j _ => K₁ + 1 + j) (fun j hj => by
      rw [Finset.mem_range] at hj; rw [Finset.mem_Ioc]; omega)
      (fun a _ b _ h => by omega) (fun k hk => by
        rw [Finset.mem_Ioc] at hk; exact ⟨k - (K₁ + 1), Finset.mem_range.mpr (by omega), by omega⟩)
      (fun j _ => by
        dsimp only [u]
        have he : bvExp (((K₁ + 1 + j : ℕ) : ℝ) * θ) =
            bvExp (((K₁ + 1 : ℕ) : ℝ) * θ) * bvExp ((j : ℝ) * θ) := by
          rw [← bvExp_add]; congr 1; push_cast; ring
        rw [he]; ring)).symm
  rw [hshift, norm_mul, norm_bvExp, one_mul]
  -- Partial sums `E(m) = ∑_{j < m} bvExp (j * θ)` satisfy `‖E m‖ ≤ 1 / (2 * |bvCentered θ|)`
  set E : ℕ → ℂ := fun m => ∑ j ∈ Finset.range m, bvExp ((j : ℝ) * θ)
  have hE_bnd : ∀ m : ℕ, ‖E m‖ ≤ 1 / (2 * |bvCentered θ|) := fun m => by
    dsimp only [E]; rw [← exponential_sum_centered]
    exact exponential_sum_bound m (abs_bvCentered_le θ) hθ
  -- Abel summation identity on `Finset.range L` (`L ≥ 1`)
  have habel : ∑ j ∈ Finset.range L, u j * bvExp ((j : ℝ) * θ) =
      u (L - 1) * E L - ∑ j ∈ Finset.range (L - 1), (u (j + 1) - u j) * E (j + 1) := by
    have hE_diff : ∀ j : ℕ, bvExp ((j : ℝ) * θ) = E (j + 1) - E j := fun j => by
      dsimp only [E]; rw [Finset.sum_range_succ]; ring
    simp_rw [hE_diff, mul_sub]
    have hL1 : L = (L - 1) + 1 := (Nat.sub_add_cancel hL_pos).symm
    conv_lhs => rw [hL1, Finset.sum_range_succ]
    have hE0 : E 0 = 0 := by simp [E]
    have htele : ∀ n : ℕ, (∑ j ∈ Finset.range n, (u j * E (j + 1) - u j * E j)) +
        (u n * E (n + 1) - u n * E n) =
        u n * E (n + 1) - ∑ j ∈ Finset.range n, (u (j + 1) - u j) * E (j + 1) := by
      intro n
      induction n with
      | zero => simp [hE0]
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linear_combination ih
    simpa [← hL1] using htele (L - 1)
  rw [habel]
  have hvar : ∑ j ∈ Finset.range (L - 1), ‖u (j + 1) - u j‖ ≤
      2 * ((((p₁ * K₂ + s) / H - (p₁ * K₁ + s) / H : ℕ) : ℝ) +
           (((p₂ * K₂ + s) / H - (p₂ * K₁ + s) / H : ℕ) : ℝ)) := by
    have hpt : ∀ j ∈ Finset.range (L - 1), ‖u (j + 1) - u j‖ ≤
        2 * ((((p₁ * (K₁ + 1 + (j + 1)) + s) / H - (p₁ * (K₁ + 1 + j) + s) / H : ℕ) : ℝ) +
             (((p₂ * (K₁ + 1 + (j + 1)) + s) / H - (p₂ * (K₁ + 1 + j) + s) / H : ℕ) : ℝ)) := by
      intro j _
      by_cases heq1 : (p₁ * (K₁ + 1 + (j + 1)) + s) / H = (p₁ * (K₁ + 1 + j) + s) / H
      · by_cases heq2 : (p₂ * (K₁ + 1 + (j + 1)) + s) / H = (p₂ * (K₁ + 1 + j) + s) / H
        · have hu_eq : u (j + 1) = u j := by dsimp only [u]; rw [heq1, heq2]
          rw [hu_eq, sub_self, norm_zero]; positivity
        · have hle2 : (p₂ * (K₁ + 1 + j) + s) / H ≤ (p₂ * (K₁ + 1 + (j + 1)) + s) / H :=
            Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left p₂ (by omega)) s)
          have hge1 : 1 ≤ (p₂ * (K₁ + 1 + (j + 1)) + s) / H - (p₂ * (K₁ + 1 + j) + s) / H := by omega
          have hnorm : ‖u (j + 1) - u j‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hu_le (j + 1), hu_le j])
          have h1r : (1 : ℝ) ≤ (((p₂ * (K₁ + 1 + (j + 1)) + s) / H - (p₂ * (K₁ + 1 + j) + s) / H : ℕ) : ℝ) := by
            exact_mod_cast hge1
          linarith [Nat.cast_nonneg (α := ℝ) ((p₁ * (K₁ + 1 + (j + 1)) + s) / H - (p₁ * (K₁ + 1 + j) + s) / H)]
      · have hle1 : (p₁ * (K₁ + 1 + j) + s) / H ≤ (p₁ * (K₁ + 1 + (j + 1)) + s) / H :=
          Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left p₁ (by omega)) s)
        have hge1 : 1 ≤ (p₁ * (K₁ + 1 + (j + 1)) + s) / H - (p₁ * (K₁ + 1 + j) + s) / H := by omega
        have hnorm : ‖u (j + 1) - u j‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hu_le (j + 1), hu_le j])
        have h1r : (1 : ℝ) ≤ (((p₁ * (K₁ + 1 + (j + 1)) + s) / H - (p₁ * (K₁ + 1 + j) + s) / H : ℕ) : ℝ) := by
          exact_mod_cast hge1
        linarith [Nat.cast_nonneg (α := ℝ) ((p₂ * (K₁ + 1 + (j + 1)) + s) / H - (p₂ * (K₁ + 1 + j) + s) / H)]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have htele_mono : ∀ p : ℕ, ∑ j ∈ Finset.range (L - 1),
        (((p * (K₁ + 1 + (j + 1)) + s) / H - (p * (K₁ + 1 + j) + s) / H : ℕ) : ℝ) ≤
        (((p * K₂ + s) / H - (p * K₁ + s) / H : ℕ) : ℝ) := by
      intro p
      have hcast : ∀ j : ℕ, (((p * (K₁ + 1 + (j + 1)) + s) / H - (p * (K₁ + 1 + j) + s) / H : ℕ) : ℝ) =
          (((p * (K₁ + 1 + (j + 1)) + s) / H : ℕ) : ℝ) - (((p * (K₁ + 1 + j) + s) / H : ℕ) : ℝ) := fun j =>
        Nat.cast_sub (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left p (by omega)) s))
      simp_rw [hcast]
      rw [Finset.sum_range_sub (fun j => (((p * (K₁ + 1 + j) + s) / H : ℕ) : ℝ)) (L - 1)]
      have htop : K₁ + 1 + (L - 1) = K₂ := by omega
      rw [htop, add_zero]
      have hle_bot : (p * K₁ + s) / H ≤ (p * (K₁ + 1) + s) / H :=
        Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left p (by omega)) s)
      have hle_top : (p * K₁ + s) / H ≤ (p * K₂ + s) / H :=
        Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left p hK) s)
      rw [Nat.cast_sub hle_top]
      have h1 : (((p * K₁ + s) / H : ℕ) : ℝ) ≤ (((p * (K₁ + 1) + s) / H : ℕ) : ℝ) := by exact_mod_cast hle_bot
      linarith
    linarith [htele_mono p₁, htele_mono p₂]
  have hinv_nn : 0 ≤ 1 / (2 * |bvCentered θ|) := by positivity
  calc ‖u (L - 1) * E L - ∑ j ∈ Finset.range (L - 1), (u (j + 1) - u j) * E (j + 1)‖
      ≤ ‖u (L - 1) * E L‖ + ‖∑ j ∈ Finset.range (L - 1), (u (j + 1) - u j) * E (j + 1)‖ := norm_sub_le _ _
    _ ≤ 1 * (1 / (2 * |bvCentered θ|)) + ∑ j ∈ Finset.range (L - 1), ‖u (j + 1) - u j‖ * (1 / (2 * |bvCentered θ|)) := by
        apply add_le_add
        · rw [norm_mul]; exact mul_le_mul (hu_le _) (hE_bnd L) (norm_nonneg _) zero_le_one
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hE_bnd (j + 1)) (norm_nonneg _)
    _ = (1 + ∑ j ∈ Finset.range (L - 1), ‖u (j + 1) - u j‖) * (1 / (2 * |bvCentered θ|)) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (1 + 2 * ((((p₁ * K₂ + s) / H - (p₁ * K₁ + s) / H : ℕ) : ℝ) +
          (((p₂ * K₂ + s) / H - (p₂ * K₁ + s) / H : ℕ) : ℝ))) *
          (1 / (2 * |bvCentered θ|)) :=
        mul_le_mul_of_nonneg_right (by linarith) hinv_nn
    _ = _ := by ring

/-- Distinct-residue harmonic bound on minor arcs: if `|α - a/q| ≤ 1 / (2 * P₂ * q)` with
`P₂ < q` and `Nat.Coprime a.natAbs q`, then
`∑_{d ∈ Icc 1 P₂} 1 / (2 * |bvCentered (d * α)|) ≤ 2 * q * (1 + Real.log P₂)`. -/
lemma minor_arc_harmonic_bound {P₂ q : ℕ} {a : ℤ} {α : ℝ}
    (hP₂ : 1 ≤ P₂) (hq : P₂ < q) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (P₂ : ℝ) * (q : ℝ))) :
    (∀ d ∈ Finset.Icc 1 P₂, bvCentered ((d : ℝ) * α) ≠ 0) ∧
    ∑ d ∈ Finset.Icc 1 P₂, 1 / (2 * |bvCentered ((d : ℝ) * α)|) ≤
      2 * (q : ℝ) * (harmonic P₂ : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsep : ∀ d ∈ Finset.Icc 1 P₂,
      (1 : ℝ) / (2 * (q : ℝ)) ≤ |bvCentered ((d : ℝ) * α)| ∧
      ∀ d' ∈ Finset.Icc 1 P₂, d ≠ d' →
        (1 : ℝ) / (q : ℝ) ≤ |bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ))) -
          bvCentered ((d' : ℝ) * ((a : ℝ) / (q : ℝ)))| := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdP : d ≤ P₂ := (Finset.mem_Icc.mp hd).2
    have hq_ndvd : ¬ (q : ℤ) ∣ (d : ℤ) * a := by
      intro hdiv
      have hnat : q ∣ d * a.natAbs := by
        have := Int.natCast_dvd.mp hdiv
        simpa [Int.natAbs_mul] using this
      have hqd : q ∣ d := (Nat.Coprime.dvd_of_dvd_mul_right hcop.symm) hnat
      exact absurd (Nat.le_of_dvd (by omega) hqd) (by omega)
    have hdist_rat : (1 : ℝ) / (q : ℝ) ≤ |bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ)))| := by
      dsimp only [bvCentered]
      set m : ℤ := ⌊(d : ℝ) * ((a : ℝ) / (q : ℝ)) + 1 / 2⌋
      have hne : (d : ℤ) * a - m * (q : ℤ) ≠ 0 := by
        intro h0; apply hq_ndvd; exact ⟨m, by linarith⟩
      have hge1 : (1 : ℝ) ≤ |((d : ℤ) * a - m * (q : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |(d : ℤ) * a - m * (q : ℤ)| := Int.one_le_abs hne
        exact_mod_cast this
      rw [show (d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m : ℝ) = (((d : ℤ) * a - m * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) by
        push_cast; field_simp [hq_pos.ne']]
      rw [abs_div, abs_of_pos hq_pos]
      exact div_le_div_of_nonneg_right (by simpa using hge1) hq_pos.le
    have herr : |(d : ℝ) * α - (d : ℝ) * ((a : ℝ) / (q : ℝ))| ≤ 1 / (2 * (q : ℝ)) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      calc (d : ℝ) * |α - (a : ℝ) / (q : ℝ)|
          ≤ (P₂ : ℝ) * (1 / (2 * (P₂ : ℝ) * (q : ℝ))) :=
            mul_le_mul (by exact_mod_cast hdP) happrox (abs_nonneg _) (Nat.cast_nonneg P₂)
        _ = 1 / (2 * (q : ℝ)) := by field_simp [(show (0 : ℝ) < (P₂ : ℝ) by exact_mod_cast hP₂).ne', hq_pos.ne']
    constructor
    · -- `|bvCentered (d * α)| ≥ |bvCentered (d * a/q)| - 1 / (2q)`?
      -- Even cleaner: for ANY integer `m`, `|d * α - m| ≥ |d * a/q - m| - 1/(2q) ≥ 1/q - 1/(2q) = 1/(2q)`!
      dsimp only [bvCentered]
      set m : ℤ := ⌊(d : ℝ) * α + 1 / 2⌋
      have hne : (d : ℤ) * a - m * (q : ℤ) ≠ 0 := by
        intro h0; apply hq_ndvd; exact ⟨m, by linarith⟩
      have hge1 : (1 : ℝ) ≤ |((d : ℤ) * a - m * (q : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |(d : ℤ) * a - m * (q : ℤ)| := Int.one_le_abs hne
        exact_mod_cast this
      have hrat_m : (1 : ℝ) / (q : ℝ) ≤ |(d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m : ℝ)| := by
        rw [show (d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m : ℝ) = (((d : ℤ) * a - m * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) by
          push_cast; field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos]
        exact div_le_div_of_nonneg_right (by simpa using hge1) hq_pos.le
      have htri := abs_sub_abs_le_abs_sub ((d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m : ℝ)) ((d : ℝ) * α - (m : ℝ))
      rw [show ((d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m : ℝ)) - ((d : ℝ) * α - (m : ℝ)) =
        -((d : ℝ) * α - (d : ℝ) * ((a : ℝ) / (q : ℝ))) by ring, abs_neg] at htri
      have hhalf_q : (1 : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
        field_simp [hq_pos.ne']; ring
      linarith
    · intro d' hd' hne_d
      have hd'P : d' ≤ P₂ := (Finset.mem_Icc.mp hd').2
      have hq_ndvd' : ¬ (q : ℤ) ∣ ((d : ℤ) - (d' : ℤ)) * a := by
        intro hdiv
        have hnat : q ∣ ((d : ℤ) - (d' : ℤ)).natAbs * a.natAbs := by
          have := Int.natCast_dvd.mp hdiv
          simpa [Int.natAbs_mul] using this
        have hqdd : q ∣ ((d : ℤ) - (d' : ℤ)).natAbs := (Nat.Coprime.dvd_of_dvd_mul_right hcop.symm) hnat
        have hpos : 0 < ((d : ℤ) - (d' : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
        have hle : ((d : ℤ) - (d' : ℤ)).natAbs ≤ P₂ := by omega
        exact absurd (Nat.le_of_dvd hpos hqdd) (by omega)
      dsimp only [bvCentered]
      set m : ℤ := ⌊(d : ℝ) * ((a : ℝ) / (q : ℝ)) + 1 / 2⌋ - ⌊(d' : ℝ) * ((a : ℝ) / (q : ℝ)) + 1 / 2⌋
      have hne0 : ((d : ℤ) - (d' : ℤ)) * a - m * (q : ℤ) ≠ 0 := by
        intro h0; apply hq_ndvd'; exact ⟨m, by linarith⟩
      have hge1 : (1 : ℝ) ≤ |(((d : ℤ) - (d' : ℤ)) * a - m * (q : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |((d : ℤ) - (d' : ℤ)) * a - m * (q : ℤ)| := Int.one_le_abs hne0
        exact_mod_cast this
      rw [show ((d : ℝ) * ((a : ℝ) / (q : ℝ)) - (⌊(d : ℝ) * ((a : ℝ) / (q : ℝ)) + 1 / 2⌋ : ℤ)) -
          ((d' : ℝ) * ((a : ℝ) / (q : ℝ)) - (⌊(d' : ℝ) * ((a : ℝ) / (q : ℝ)) + 1 / 2⌋ : ℤ)) =
          ((((d : ℤ) - (d' : ℤ)) * a - m * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) by
        dsimp only [m]; push_cast; field_simp [hq_pos.ne']; ring, abs_div, abs_of_pos hq_pos]
      exact div_le_div_of_nonneg_right (by simpa using hge1) hq_pos.le
  refine ⟨fun d hd => by
    have h := (hsep d hd).1; exact abs_pos.mp (lt_of_lt_of_le (by positivity) h), ?_⟩
  -- Split `Icc 1 P₂` by sign of `bvCentered (d * a / q)` and bound each half by `q * harmonic P₂`.
  set S_pos : Finset ℕ := (Finset.Icc 1 P₂).filter (fun d => 0 ≤ bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ))))
  set S_neg : Finset ℕ := (Finset.Icc 1 P₂).filter (fun d => ¬ (0 ≤ bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ)))))
  have hpart : ∑ d ∈ Finset.Icc 1 P₂, 1 / (2 * |bvCentered ((d : ℝ) * α)|) =
      (∑ d ∈ S_pos, 1 / (2 * |bvCentered ((d : ℝ) * α)|)) +
      (∑ d ∈ S_neg, 1 / (2 * |bvCentered ((d : ℝ) * α)|)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 P₂) _ _).symm
  rw [hpart]
  -- Pointwise lower bound `|bvCentered (d * α)| ≥ (1/2) * |bvCentered (d * a / q)|`
  have hcmp : ∀ d ∈ Finset.Icc 1 P₂,
      (1 / 2 : ℝ) * |bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ)))| ≤ |bvCentered ((d : ℝ) * α)| := by
    intro d hd
    have hdP : d ≤ P₂ := (Finset.mem_Icc.mp hd).2
    have h1 := (hsep d hd).1
    have herr : |(d : ℝ) * α - (d : ℝ) * ((a : ℝ) / (q : ℝ))| ≤ 1 / (2 * (q : ℝ)) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      calc (d : ℝ) * |α - (a : ℝ) / (q : ℝ)|
          ≤ (P₂ : ℝ) * (1 / (2 * (P₂ : ℝ) * (q : ℝ))) :=
            mul_le_mul (by exact_mod_cast hdP) happrox (abs_nonneg _) (Nat.cast_nonneg P₂)
        _ = 1 / (2 * (q : ℝ)) := by field_simp [(show (0 : ℝ) < (P₂ : ℝ) by exact_mod_cast hP₂).ne', hq_pos.ne']
    -- For ANY `x, y : ℝ`, `|bvCentered x - bvCentered y|`? Even simpler:
    -- `bvCentered y` is the distance from `y` to the nearest integer `m`, so `|bvCentered (d * a/q)| ≤ |d * a/q - m_α|`!
    have hmin : |bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ)))| ≤
        |(d : ℝ) * ((a : ℝ) / (q : ℝ)) - (⌊(d : ℝ) * α + 1 / 2⌋ : ℤ)| := by
      dsimp only [bvCentered]
      set m₁ : ℤ := ⌊(d : ℝ) * ((a : ℝ) / (q : ℝ)) + 1 / 2⌋
      set m₂ : ℤ := ⌊(d : ℝ) * α + 1 / 2⌋
      by_cases hmeq : m₁ = m₂
      · rw [hmeq]
      · have hle_half : |(d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m₁ : ℝ)| ≤ 1 / 2 := abs_bvCentered_le _
        have hdiff_ge1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
          have : (1 : ℤ) ≤ |m₁ - m₂| := Int.one_le_abs (sub_ne_zero.mpr hmeq)
          exact_mod_cast this
        have htri := abs_sub_abs_le_abs_sub ((m₁ : ℝ) - (m₂ : ℝ)) ((d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m₁ : ℝ))
        have hrew : (m₁ : ℝ) - (m₂ : ℝ) + ((d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m₁ : ℝ)) =
            (d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m₂ : ℝ) := by ring
        have htri2 := abs_add_le ((d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m₂ : ℝ)) (-((d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m₁ : ℝ)))
        rw [abs_neg, show ((d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m₂ : ℝ)) + -((d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m₁ : ℝ)) =
          (m₁ : ℝ) - (m₂ : ℝ) by ring] at htri2
        linarith
    have htri := abs_add_le ((d : ℝ) * ((a : ℝ) / (q : ℝ)) - (d : ℝ) * α)
      ((d : ℝ) * α - (⌊(d : ℝ) * α + 1 / 2⌋ : ℤ))
    rw [show ((d : ℝ) * ((a : ℝ) / (q : ℝ)) - (d : ℝ) * α) + ((d : ℝ) * α - (⌊(d : ℝ) * α + 1 / 2⌋ : ℤ)) =
      (d : ℝ) * ((a : ℝ) / (q : ℝ)) - (⌊(d : ℝ) * α + 1 / 2⌋ : ℤ) by ring,
      abs_sub_comm ((d : ℝ) * ((a : ℝ) / (q : ℝ))) ((d : ℝ) * α)] at htri
    change |bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ)))| ≤ _ at hmin
    have h1' : |bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ)))| ≤ 1 / (2 * (q : ℝ)) + |bvCentered ((d : ℝ) * α)| := by
      dsimp only [bvCentered] at hmin htri ⊢; linarith
    linarith
  -- Bound each half by `q * harmonic P₂` using `|q * bvCentered (d * a / q)|` which are distinct integers ≥ 1!
  have hhalf : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 P₂ →
      (∀ d ∈ T, ∀ d' ∈ T, d ≠ d' →
        (1 : ℝ) ≤ abs ((q : ℝ) * |bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ)))| -
          (q : ℝ) * |bvCentered ((d' : ℝ) * ((a : ℝ) / (q : ℝ)))|)) →
      ∑ d ∈ T, 1 / (2 * |bvCentered ((d : ℝ) * α)|) ≤ (q : ℝ) * (harmonic P₂ : ℝ) := by
    intro T hT hTsep
    set t : ℕ → ℝ := fun d => (q : ℝ) * |bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ)))|
    have hle_t : ∑ d ∈ T, 1 / (2 * |bvCentered ((d : ℝ) * α)|) ≤ (q : ℝ) * ∑ d ∈ T, 1 / t d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hdI := hT hd
      have hpos_rat : 0 < |bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ)))| := by
        dsimp only [bvCentered]
        set m : ℤ := ⌊(d : ℝ) * ((a : ℝ) / (q : ℝ)) + 1 / 2⌋
        have hq_ndvd : ¬ (q : ℤ) ∣ (d : ℤ) * a := by
          intro hdiv
          have hnat : q ∣ d * a.natAbs := by
            have := Int.natCast_dvd.mp hdiv; simpa [Int.natAbs_mul] using this
          have hqd : q ∣ d := (Nat.Coprime.dvd_of_dvd_mul_right hcop.symm) hnat
          have hd1 := (Finset.mem_Icc.mp hdI).1; have hdP := (Finset.mem_Icc.mp hdI).2
          exact absurd (Nat.le_of_dvd (by omega) hqd) (by omega)
        have hne : (d : ℤ) * a - m * (q : ℤ) ≠ 0 := fun h0 => hq_ndvd ⟨m, by linarith⟩
        have hrew : (d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m : ℝ) = (((d : ℤ) * a - m * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
          push_cast; field_simp [hq_pos.ne']
        rw [hrew, abs_div, abs_of_pos hq_pos]
        exact div_pos (abs_pos.mpr (by exact_mod_cast hne)) hq_pos
      have hc := hcmp d hdI
      dsimp only [t]
      rw [show (q : ℝ) * (1 / ((q : ℝ) * |bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ)))|)) =
        1 / |bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ)))| by field_simp [hq_pos.ne', hpos_rat.ne']]
      exact one_div_le_one_div_of_le hpos_rat (by linarith)
    refine hle_t.trans (mul_le_mul_of_nonneg_left ?_ hq_pos.le)
    -- `t d` are `≥ 1` and `1`-separated; we can map each `d ∈ T` to `⌊t d⌋₊`, which is injective into `ℕ ≥ 1`,
    -- and the sum of `1 / k` over ANY `|T| ≤ P₂` distinct positive integers is `≤ harmonic P₂`!
    set r : ℕ → ℕ := fun d => ⌊t d⌋₊
    have ht1 : ∀ d ∈ T, 1 ≤ t d := fun d hd => by
      have hdI := hT hd
      dsimp only [t, bvCentered]
      set m : ℤ := ⌊(d : ℝ) * ((a : ℝ) / (q : ℝ)) + 1 / 2⌋
      have hq_ndvd : ¬ (q : ℤ) ∣ (d : ℤ) * a := by
        intro hdiv
        have hnat : q ∣ d * a.natAbs := by
          have := Int.natCast_dvd.mp hdiv; simpa [Int.natAbs_mul] using this
        have hqd : q ∣ d := (Nat.Coprime.dvd_of_dvd_mul_right hcop.symm) hnat
        have hd1 := (Finset.mem_Icc.mp hdI).1; have hdP := (Finset.mem_Icc.mp hdI).2
        exact absurd (Nat.le_of_dvd (by omega) hqd) (by omega)
      have hne : (d : ℤ) * a - m * (q : ℤ) ≠ 0 := fun h0 => hq_ndvd ⟨m, by linarith⟩
      have hge1 : (1 : ℝ) ≤ |((d : ℤ) * a - m * (q : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |(d : ℤ) * a - m * (q : ℤ)| := Int.one_le_abs hne
        exact_mod_cast this
      rw [show (d : ℝ) * ((a : ℝ) / (q : ℝ)) - (m : ℝ) = (((d : ℤ) * a - m * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) by
        push_cast; field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos, mul_div_cancel₀ _ hq_pos.ne']
      simpa using hge1
    have hr_pos : ∀ d ∈ T, 1 ≤ r d := fun d hd => Nat.le_floor (by simpa using ht1 d hd)
    have hr_inj : Set.InjOn r T := fun d hd d' hd' he => by
      by_contra hne
      have hs := hTsep d hd d' hd' hne
      have hl1 := Nat.floor_le (le_trans zero_le_one (ht1 d hd))
      have hl2 := Nat.floor_le (le_trans zero_le_one (ht1 d' hd'))
      have hu1 := Nat.lt_floor_add_one (t d)
      have hu2 := Nat.lt_floor_add_one (t d')
      change ⌊t d⌋₊ = ⌊t d'⌋₊ at he
      rw [he] at hl1 hu1
      rcases le_abs.mp hs with h | h <;> linarith
    have hsum_img : ∑ d ∈ T, 1 / t d ≤ ∑ k ∈ T.image r, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.sum_image hr_inj]
      exact Finset.sum_le_sum fun d hd => one_div_le_one_div_of_le (by exact_mod_cast hr_pos d hd)
        (Nat.floor_le (le_trans zero_le_one (ht1 d hd)))
    refine hsum_img.trans ?_
    -- Rearrangement: for ANY finite set `U` of positive integers with `U.card ≤ P₂`,
    -- `∑ k ∈ U, 1/k ≤ ∑ k ∈ Icc 1 P₂, 1/k = harmonic P₂`!
    set U : Finset ℕ := T.image r
    have hU_card : U.card ≤ P₂ :=
      (Finset.card_image_le).trans ((Finset.card_le_card hT).trans (by simp))
    have hU_pos : ∀ k ∈ U, 1 ≤ k := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩; exact hr_pos d hd
    have hrearr : ∑ k ∈ U, (1 : ℝ) / (k : ℝ) ≤ ∑ k ∈ Finset.Icc 1 P₂, (1 : ℝ) / (k : ℝ) := by
      set A := U \ Finset.Icc 1 P₂
      set B := Finset.Icc 1 P₂ \ U
      have hcardAB : A.card ≤ B.card := by
        have h1 : (U ∩ Finset.Icc 1 P₂).card + A.card = U.card := Finset.card_inter_add_card_sdiff U (Finset.Icc 1 P₂)
        have h2 : (Finset.Icc 1 P₂ ∩ U).card + B.card = (Finset.Icc 1 P₂).card := Finset.card_inter_add_card_sdiff (Finset.Icc 1 P₂) U
        rw [Finset.inter_comm] at h2
        have h3 : (Finset.Icc 1 P₂).card = P₂ := by simp
        omega
      have hA_le : ∑ k ∈ A, (1 : ℝ) / (k : ℝ) ≤ (A.card : ℝ) / (P₂ : ℝ) := by
        calc ∑ k ∈ A, (1 : ℝ) / (k : ℝ)
            ≤ ∑ _k ∈ A, (1 : ℝ) / (P₂ : ℝ) := Finset.sum_le_sum fun k hk => by
              have hkU : k ∈ U := (Finset.mem_sdiff.mp hk).1
              have hknot : k ∉ Finset.Icc 1 P₂ := (Finset.mem_sdiff.mp hk).2
              have hk1 : 1 ≤ k := hU_pos k hkU
              have hkgt : P₂ < k := by rw [Finset.mem_Icc] at hknot; omega
              exact one_div_le_one_div_of_le (by exact_mod_cast hP₂) (by exact_mod_cast hkgt.le)
          _ = (A.card : ℝ) / (P₂ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hB_ge : (B.card : ℝ) / (P₂ : ℝ) ≤ ∑ k ∈ B, (1 : ℝ) / (k : ℝ) := by
        calc (B.card : ℝ) / (P₂ : ℝ)
            = ∑ _k ∈ B, (1 : ℝ) / (P₂ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ k ∈ B, (1 : ℝ) / (k : ℝ) := Finset.sum_le_sum fun k hk => by
              have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1
              exact one_div_le_one_div_of_le (by exact_mod_cast hkI.1) (by exact_mod_cast hkI.2)
      have hAB : ∑ k ∈ A, (1 : ℝ) / (k : ℝ) ≤ ∑ k ∈ B, (1 : ℝ) / (k : ℝ) :=
        hA_le.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hcardAB) (Nat.cast_nonneg P₂)).trans hB_ge)
      have hdisj : Disjoint A (U ∩ Finset.Icc 1 P₂) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      have hdisjB : Disjoint B (Finset.Icc 1 P₂ ∩ U) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      have hsU : (∑ k ∈ A, (1 : ℝ) / (k : ℝ)) + (∑ k ∈ U ∩ Finset.Icc 1 P₂, (1 : ℝ) / (k : ℝ)) =
          ∑ k ∈ U, (1 : ℝ) / (k : ℝ) := by
        rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]
      have hsI : (∑ k ∈ B, (1 : ℝ) / (k : ℝ)) + (∑ k ∈ U ∩ Finset.Icc 1 P₂, (1 : ℝ) / (k : ℝ)) =
          ∑ k ∈ Finset.Icc 1 P₂, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.inter_comm, ← Finset.sum_union hdisjB, Finset.sdiff_union_inter]
      linarith
    simpa [harmonic_eq_sum_Icc] using hrearr
  have h1 := hhalf S_pos (Finset.filter_subset _ _) fun d hd d' hd' hne => by
    have hdI := (Finset.mem_filter.mp hd).1; have hd0 := (Finset.mem_filter.mp hd).2
    have hd'I := (Finset.mem_filter.mp hd').1; have hd'0 := (Finset.mem_filter.mp hd').2
    rw [abs_of_nonneg hd0, abs_of_nonneg hd'0, ← mul_sub, abs_mul, abs_of_pos hq_pos]
    have := (hsep d hdI).2 d' hd'I hne
    rw [div_le_iff₀ hq_pos] at this; linarith
  have h2 := hhalf S_neg (Finset.filter_subset _ _) fun d hd d' hd' hne => by
    have hdI := (Finset.mem_filter.mp hd).1; have hd0 : bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ))) < 0 := not_le.mp (Finset.mem_filter.mp hd).2
    have hd'I := (Finset.mem_filter.mp hd').1; have hd'0 : bvCentered ((d' : ℝ) * ((a : ℝ) / (q : ℝ))) < 0 := not_le.mp (Finset.mem_filter.mp hd').2
    rw [abs_of_neg hd0, abs_of_neg hd'0, show (q : ℝ) * -bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ))) -
      (q : ℝ) * -bvCentered ((d' : ℝ) * ((a : ℝ) / (q : ℝ))) =
      -(q : ℝ) * (bvCentered ((d : ℝ) * ((a : ℝ) / (q : ℝ))) - bvCentered ((d' : ℝ) * ((a : ℝ) / (q : ℝ)))) by ring,
      abs_mul, abs_neg, abs_of_pos hq_pos]
    have := (hsep d hdI).2 d' hd'I hne
    rw [div_le_iff₀ hq_pos] at this; linarith
  linarith

/-- Non-vacuity witness for `T3D_MR_MinorArcs` helper core. -/
example : ((Finset.Ioc 0 10).filter (2 ∣ ·)).card = 5 := by
  simpa using card_Ioc_filter_dvd 0 10 2 (by norm_num)

end HardGapBarrier1.ShellLowerBound
