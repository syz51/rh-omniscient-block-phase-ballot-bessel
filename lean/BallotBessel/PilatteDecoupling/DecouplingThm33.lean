/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteDecoupling.CRTShiftAndQuadForm
import BallotBessel.PilatteDecoupling.SpectralRadiusProp34
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte Decoupling Inequality (`TT25` §3.1, Theorem 3.3 Eq. (3.7))

Pure-Mathlib (`Bucket B = 0`) unconditional formalization of Tao–Teräväinen (`arXiv:2512.01739`)
Theorem 3.3 / Pilatte (`arXiv:2310.19357`) Theorem 2.4 & §3.2 on the symmetric real/complex
1-bounded slice (`g₁ = g₂`, in particular `μ(h n + a)`):
- `tt25_pilatte_decoupling_exp` (`0 < ε₁ ≤ 1/2000`): `≤ 2 * exp(12 * J') * V_bd ^ (J' / 2) * N`.
- `tt25_pilatte_decoupling_thm33` (`0 < ε₁ ≤ exp(-1201)`): `≤ 2 * V_bd ^ ((51 / 100) * J') * N`.
- Convenience forms: `tt25_pilatte_decoupling_thm33_piFinset`, `tt25_pilatte_decoupling_thm33_zero_shift`,
  and complex `1`-bounded `tt25_pilatte_decoupling_thm33_complex`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical Matrix
open Finset Matrix Real BallotBessel.PilatteWalks BallotBessel.PilatteTrace

noncomputable section

/-! ## Part 3: Headline Theorems (`TT25` Theorem 3.3 Eq. (3.7)) -/

/-- Splitting a symmetric quadratic form over `I'` into `X × X` and off-`X` row sums for `|g'| ≤ 1`. -/
private lemma quadForm_offX_bound {I' X : Finset ℤ} (hXI : X ⊆ I')
    {w : ℤ → ℤ → ℝ} (hw_symm : ∀ m n, w m n = w n m)
    {g' : ℤ → ℝ} (hg' : ∀ m, |g' m| ≤ 1) :
    let g'I : {x // x ∈ I'} → ℝ := fun x => g' x.1
    let AZ := adjMatrix I' w
    let g'X : {x // x ∈ X} → ℝ := fun x => g' x.1
    let fXI : {x // x ∈ X} → {x // x ∈ I'} := fun x => ⟨x.1, hXI x.2⟩
    |(g'I ⬝ᵥ (AZ *ᵥ g'I)) - (g'X ⬝ᵥ ((AZ.submatrix fXI fXI) *ᵥ g'X))| ≤
      2 * ∑ m ∈ I' \ X, ∑ n ∈ I', |w m n| := by
  intro g'I AZ g'X fXI
  have hqI : g'I ⬝ᵥ (AZ *ᵥ g'I) = ∑ m ∈ I', ∑ n ∈ I', g' m * g' n * w m n := by
    simp only [dotProduct, Matrix.mulVec, g'I, AZ, adjMatrix, Finset.mul_sum]
    rw [Finset.sum_coe_sort I' (fun m => ∑ y : ↥I', g' m * (w m ↑y * g' ↑y))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_coe_sort I' (fun n => g' m * (w m n * g' n))]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hqX : g'X ⬝ᵥ ((AZ.submatrix fXI fXI) *ᵥ g'X) = ∑ m ∈ X, ∑ n ∈ X, g' m * g' n * w m n := by
    simp only [dotProduct, Matrix.mulVec, g'X, AZ, fXI, adjMatrix, Matrix.submatrix_apply, Finset.mul_sum]
    rw [Finset.sum_coe_sort X (fun m => ∑ y : ↥X, g' m * (w m ↑y * g' ↑y))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_coe_sort X (fun n => g' m * (w m n * g' n))]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hqI, hqX]
  have hpart_I : ∀ f : ℤ → ℝ, ∑ m ∈ I', f m = ∑ m ∈ X, f m + ∑ m ∈ I' \ X, f m := fun f => by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hXI]
  have hdiff : (∑ m ∈ I', ∑ n ∈ I', g' m * g' n * w m n) -
      (∑ m ∈ X, ∑ n ∈ X, g' m * g' n * w m n) =
      (∑ m ∈ I' \ X, ∑ n ∈ I', g' m * g' n * w m n) +
      (∑ m ∈ X, ∑ n ∈ I' \ X, g' m * g' n * w m n) := by
    rw [hpart_I (fun m => ∑ n ∈ I', g' m * g' n * w m n)]
    have hinner : ∑ m ∈ X, ∑ n ∈ I', g' m * g' n * w m n =
        (∑ m ∈ X, ∑ n ∈ X, g' m * g' n * w m n) +
        (∑ m ∈ X, ∑ n ∈ I' \ X, g' m * g' n * w m n) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => hpart_I (fun n => g' m * g' n * w m n)
    linarith
  rw [hdiff]
  have hbd1 : |∑ m ∈ I' \ X, ∑ n ∈ I', g' m * g' n * w m n| ≤
      ∑ m ∈ I' \ X, ∑ n ∈ I', |w m n| := by
    calc _ ≤ ∑ m ∈ I' \ X, |∑ n ∈ I', g' m * g' n * w m n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ I' \ X, ∑ n ∈ I', |g' m * g' n * w m n| :=
          Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ I' \ X, ∑ n ∈ I', |w m n| :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => by
            rw [abs_mul, abs_mul]
            have h12 : |g' m| * |g' n| ≤ 1 := by nlinarith [hg' m, hg' n, abs_nonneg (g' m), abs_nonneg (g' n)]
            nlinarith [abs_nonneg (w m n)]
  have hbd2 : |∑ m ∈ X, ∑ n ∈ I' \ X, g' m * g' n * w m n| ≤
      ∑ m ∈ I' \ X, ∑ n ∈ I', |w m n| := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ n ∈ I' \ X, |∑ m ∈ X, g' m * g' n * w m n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ I' \ X, ∑ m ∈ X, |g' m * g' n * w m n| :=
          Finset.sum_le_sum fun n _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ I' \ X, ∑ m ∈ X, |w n m| :=
          Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => by
            rw [abs_mul, abs_mul, hw_symm]
            have h12 : |g' m| * |g' n| ≤ 1 := by nlinarith [hg' m, hg' n, abs_nonneg (g' m), abs_nonneg (g' n)]
            nlinarith [abs_nonneg (w n m)]
      _ ≤ ∑ n ∈ I' \ X, ∑ m ∈ I', |w n m| :=
          Finset.sum_le_sum fun n _ => Finset.sum_le_sum_of_subset_of_nonneg hXI (fun _ _ _ => abs_nonneg _)
  calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ _ + _ := add_le_add hbd1 hbd2
    _ = 2 * _ := by ring

/-- Off-`X` row sum bound via Cauchy–Schwarz and Norton moment bound (`≤ 6 * N`). -/
private lemma offX_row_sum_bound {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {a' b' : ℤ} (hN' : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a' b').card : ℝ))
    {X : Finset ℤ}
    (hX_dens : (((Finset.Icc a' b' \ X).card : ℝ) ≤
      7 * Real.exp (-((J' : ℝ) * pilatteVMax ε₁ H J) / 3) * ((Finset.Icc a' b').card : ℝ))) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    ∑ m ∈ Finset.Icc a' b' \ X, ∑ n ∈ Finset.Icc a' b', |centeredWeight c P Set.univ (Finset.Icc a' b') m n| ≤
      6 * ((Finset.Icc a' b').card : ℝ) := by
  dsimp only
  set P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
  set V₀ : ℝ := pilatteVMax ε₁ H J
  set I' := Finset.Icc a' b'
  have hP := pilatte_subselection_primeFamily hε (by linarith) (pilatte_H_ge_200 hε hε_le hH)
    hJ0 hJ idx hidx
  have hV := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV999 := pilatte_V_ge_999 hε hε_le hH hJ0 hJ
  have hV_pos : 0 < V₀ := lt_of_lt_of_le zero_lt_one hV.1
  have hrow_all : ∑ m ∈ I' \ X, ∑ n ∈ I', |centeredWeight c P Set.univ I' m n| ≤
      2 * V₀ ^ J' * ∑ m ∈ I' \ X, (((omegaP P m : ℝ) / V₀ + (J' : ℝ)) / (J' : ℝ)) ^ J' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h1 := row_sum_abs_centeredWeight_le hJ'0 hP hc Set.univ I' m
    have hrew : ((omegaP P m : ℝ) / (J' : ℝ) + V₀) ^ J' =
        V₀ ^ J' * (((omegaP P m : ℝ) / V₀ + (J' : ℝ)) / (J' : ℝ)) ^ J' := by
      rw [← mul_pow]; congr 1
      have hJ'_ne : (J' : ℝ) ≠ 0 := by positivity
      field_simp [hV_pos.ne', hJ'_ne]
    rw [hrew] at h1; linarith only [h1]
  set F : ℤ → ℝ := fun m => (((omegaP P m : ℝ) / V₀ + (J' : ℝ)) / (J' : ℝ)) ^ J'
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (I' \ X) (fun _ => (1 : ℝ)) F
  have hcs_sq : (∑ m ∈ I' \ X, F m) ^ 2 ≤ ((I' \ X).card : ℝ) * ∑ m ∈ I', (F m) ^ 2 := by
    have h1 : (∑ m ∈ I' \ X, (1 : ℝ) * F m) ^ 2 = (∑ m ∈ I' \ X, F m) ^ 2 := by simp
    have h2 : ∑ _m ∈ I' \ X, (1 : ℝ) ^ 2 = ((I' \ X).card : ℝ) := by simp
    rw [h1, h2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _))
      (Nat.cast_nonneg _))
  have hF2 : ∑ m ∈ I', (F m) ^ 2 ≤ Real.exp (5 * (J' : ℝ)) * (I'.card : ℝ) := by
    have heq : ∀ m : ℤ, (F m) ^ 2 = (((omegaP P m : ℝ) / V₀ + (J' : ℝ)) / (J' : ℝ)) ^ (2 * J') := fun m => by
      dsimp only [F]; rw [← pow_mul, mul_comm]
    simp_rw [heq]
    exact norton_omegaP_moment_bound hε hε_le hH hJ0 hJ hJ'0 hidx hN'
  have habsorb : V₀ ^ (2 * J') * (Real.exp (-((J' : ℝ) * V₀) / 3) * Real.exp (5 * (J' : ℝ))) ≤ 1 := by
    have hV_exp : V₀ ≤ Real.exp (V₀ / 12) := by
      have h9 : (9 : ℝ) ≤ V₀ / 12 := by linarith only [hV999]
      have hsq := sq_le_exp_of_ge_nine h9
      nlinarith only [hV999, hsq]
    have h1 : V₀ ^ 2 * Real.exp (5 - V₀ / 3) ≤ 1 := by
      calc V₀ ^ 2 * Real.exp (5 - V₀ / 3)
          ≤ Real.exp (V₀ / 12) ^ 2 * Real.exp (5 - V₀ / 3) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hV_pos.le hV_exp 2) (Real.exp_pos _).le
        _ = Real.exp (5 - V₀ / 6) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hV999])
        _ = 1 := Real.exp_zero
    have hrew : V₀ ^ (2 * J') * (Real.exp (-((J' : ℝ) * V₀) / 3) * Real.exp (5 * (J' : ℝ))) =
        (V₀ ^ 2 * Real.exp (5 - V₀ / 3)) ^ J' := by
      rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; congr 1; ring
    rw [hrew]
    exact pow_le_one₀ (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) h1
  have h4V_nn : 0 ≤ 4 * V₀ ^ (2 * J') := mul_nonneg (by norm_num) (pow_nonneg hV_pos.le _)
  have h7e_nn : 0 ≤ 7 * Real.exp (-((J' : ℝ) * V₀) / 3) * (I'.card : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have hsq_final : (2 * V₀ ^ J' * ∑ m ∈ I' \ X, F m) ^ 2 ≤ (6 * (I'.card : ℝ)) ^ 2 := by
    calc (2 * V₀ ^ J' * ∑ m ∈ I' \ X, F m) ^ 2
        = 4 * V₀ ^ (2 * J') * (∑ m ∈ I' \ X, F m) ^ 2 := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm J' 2]; ring
      _ ≤ 4 * V₀ ^ (2 * J') * (((I' \ X).card : ℝ) * ∑ m ∈ I', (F m) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_sq h4V_nn
      _ ≤ 4 * V₀ ^ (2 * J') * ((7 * Real.exp (-((J' : ℝ) * V₀) / 3) * (I'.card : ℝ)) *
            (Real.exp (5 * (J' : ℝ)) * (I'.card : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hX_dens hF2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) h7e_nn)
            h4V_nn
      _ = 28 * (V₀ ^ (2 * J') * (Real.exp (-((J' : ℝ) * V₀) / 3) * Real.exp (5 * (J' : ℝ)))) *
            (I'.card : ℝ) ^ 2 := by ring
      _ ≤ 28 * 1 * (I'.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habsorb (by norm_num)) (sq_nonneg _)
      _ ≤ (6 * (I'.card : ℝ)) ^ 2 := by nlinarith only [sq_nonneg (I'.card : ℝ)]
  have hnn_lhs : 0 ≤ 2 * V₀ ^ J' * ∑ m ∈ I' \ X, F m :=
    mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hV_pos.le _))
      (Finset.sum_nonneg fun m _ =>
        pow_nonneg (div_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) hV_pos.le)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) _)
  have hnn_rhs : 0 ≤ 6 * (I'.card : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hlin : 2 * V₀ ^ J' * ∑ m ∈ I' \ X, F m ≤ 6 * (I'.card : ℝ) := by
    nlinarith only [hsq_final, hnn_lhs, hnn_rhs]
  exact hrow_all.trans hlin

/-- **Pilatte Decoupling Inequality (Exponential Form, `0 < ε₁ ≤ 1/2000`):**
For real `1`-bounded `g : ℤ → ℝ`, arbitrary residue shifts `b_res`, arbitrary edge signs
`|c d| ≤ 1`, `σ ∈ {-1, +1}`, arbitrary interval `I = Finset.Icc a b` of length
`N ≥ exp((log H)^{201/100})`, and any `V_bd ≥ pilatteVMax ε₁ H J`:
`|∑_{d ∈ D} c_d ∑_{n ∈ I} g(n) g(n + σ d) ∏_k (1_{n ≡ b_{p_k} (mod p_k)} - 1/p_k)| ≤
  2 * exp(12 * J') * V_bd ^ (J' / 2) * N`. -/
theorem tt25_pilatte_decoupling_exp {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {V_bd : ℝ} (hV_bd : pilatteVMax ε₁ H J ≤ V_bd)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {g : ℤ → ℝ} (hg : ∀ n, |g n| ≤ 1)
    (b_res : ℕ → ℤ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    |∑ d ∈ primeProducts P, c d *
      ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
        ∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n| ≤
      2 * Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2) * ((Finset.Icc a b).card : ℝ) := by
  dsimp only
  set P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
  set V₀ : ℝ := pilatteVMax ε₁ H J
  have hP := pilatte_subselection_primeFamily hε (by linarith) (pilatte_H_ge_200 hε hε_le hH)
    hJ0 hJ idx hidx
  -- Step 1: CRT shift eliminates `b_res` by shifting `I` to `I' = Finset.Icc (a - B) (b - B)`
  have hQ_prime : ∀ p ∈ primeUnion P, p.Prime := fun p hp => by
    obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp; exact (hP.1 k p hpk).1
  obtain ⟨B, hB⟩ := exists_crt_residue_shift hQ_prime b_res
  set I' := Finset.Icc (a - B) (b - B)
  let g' : ℤ → ℝ := fun m => g (m + B)
  have hg' : ∀ m, |g' m| ≤ 1 := fun m => hg (m + B)
  have hI'_card : I'.card = (Finset.Icc a b).card := by
    dsimp only [I']; rw [Int.card_Icc, Int.card_Icc]; congr 1; ring
  have hN' : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ (I'.card : ℝ) := by
    rwa [hI'_card]
  have hshift_eq :
      (∑ d ∈ primeProducts P, c d *
        ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
          ∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n) =
      ∑ d ∈ primeProducts P, c d *
        ∑ m ∈ I', g' m * g' (m + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) m := by
    refine Finset.sum_congr rfl fun d hd => ?_
    congr 1
    have hd_s : (d : ℤ) ∈ signedPrimeProducts P := by rwa [mem_signedPrimeProducts_iff, Int.natAbs_natCast]
    refine Finset.sum_bij (fun n _ => n - B)
      (fun n hn => Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hn).1],
        by linarith [(Finset.mem_Icc.mp hn).2]⟩)
      (fun _ _ _ _ h => by linarith)
      (fun m hm => ⟨m + B, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hm).1],
        by linarith [(Finset.mem_Icc.mp hm).2]⟩, by ring⟩)
      (fun n _ => ?_)
    have hg1 : g n = g' (n - B) := by simp [g']
    have hg2 : g (n + σ * (d : ℤ)) = g' (n - B + σ * (d : ℤ)) := by
      dsimp only [g']; congr 1; ring
    rw [hg1, hg2]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    set p := dPrime P (d : ℤ) k
    have hp_mem : p ∈ primeUnion P := dPrime_mem_primeUnion hP hd_s k
    have hp_B : (p : ℤ) ∣ B - b_res p := hB p hp_mem
    have hiff : (p : ℤ) ∣ n - b_res p ↔ (p : ℤ) ∣ n - B := by
      have hrew : n - b_res p = (n - B) + (B - b_res p) := by ring
      rw [hrew]
      exact ⟨fun h => by simpa using dvd_sub h hp_B, fun h => dvd_add h hp_B⟩
    simp [centeredShiftFactor, centeredFactor, hiff]
  rw [hshift_eq, ← hI'_card]
  -- Step 2: Approximate by `(1 / 2) * (g'I ⬝ᵥ (AZ *ᵥ g'I))` with error `≤ H²`
  have hHmax := pilatte_primeProducts_le_H hε hε_le hH hJ0 hJ hidx
  have happrox := decoupling_sum_approx_quad_form hP hHmax hc hg' hσ (a - B) (b - B)
  -- Step 3: Apply Proposition 3.4 on `I'`
  obtain ⟨X, hXI, hX_dens, hX_eigs⟩ := pilatte_prop_3_4 hε hε_le hH hJ0 hJ hJ'0 hidx hc hN'
  set R : ℝ := Real.exp (12 * (J' : ℝ)) * V₀ ^ ((J' : ℝ) / 2)
  have hV := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV_pos : 0 < V₀ := lt_of_lt_of_le zero_lt_one hV.1
  -- Split `g'I ⬝ᵥ (AZ *ᵥ g'I)` into `X × X` main term and off-`X` error term
  let g'I : {x // x ∈ I'} → ℝ := fun x => g' x.1
  let AZ := adjMatrix I' (centeredWeight c P Set.univ I')
  let g'X : {x // x ∈ X} → ℝ := fun x => g' x.1
  let fXI : {x // x ∈ X} → {x // x ∈ I'} := fun x => ⟨x.1, hXI x.2⟩
  let AZX := AZ.submatrix fXI fXI
  have hmain_le : |g'X ⬝ᵥ (AZX *ᵥ g'X)| ≤ 2 * R * (I'.card : ℝ) := by
    have hray := abs_dotProduct_mulVec_le_of_eigs_le
      (isHermitian_submatrix (adjMatrix_centeredWeight_isHermitian c P Set.univ I') fXI)
      (fun j => by simpa only [R, mul_assoc] using hX_eigs j) g'X
    have hnorm_le : g'X ⬝ᵥ g'X ≤ (I'.card : ℝ) := by
      calc g'X ⬝ᵥ g'X = ∑ x : {x // x ∈ X}, (g' x.1) ^ 2 := by simp [dotProduct, g'X, sq]
        _ ≤ ∑ _x : {x // x ∈ X}, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            nlinarith [hg' x.1, sq_abs (g' x.1), abs_nonneg (g' x.1)]
        _ = (X.card : ℝ) := by simp
        _ ≤ (I'.card : ℝ) := by exact_mod_cast Finset.card_le_card hXI
    have hR_nn : 0 ≤ 2 * R := mul_nonneg zero_le_two
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hV_pos.le _))
    exact hray.trans (mul_le_mul_of_nonneg_left hnorm_le hR_nn)
  have hoff_split : |(g'I ⬝ᵥ (AZ *ᵥ g'I)) - (g'X ⬝ᵥ (AZX *ᵥ g'X))| ≤
      2 * ∑ m ∈ I' \ X, ∑ n ∈ I', |centeredWeight c P Set.univ I' m n| :=
    quadForm_offX_bound hXI (centeredWeight_symm c P Set.univ I') hg'
  have hoff_bound : ∑ m ∈ I' \ X, ∑ n ∈ I', |centeredWeight c P Set.univ I' m n| ≤ 6 * (I'.card : ℝ) :=
    offX_row_sum_bound hε hε_le hH hJ0 hJ hJ'0 hidx hc hN' hX_dens
  -- Step 4: Combine main term (`≤ R * N`), off-`X` error (`≤ 6 * N`), and boundary error (`H² ≤ N`)
  have hH2_le_N : (H : ℝ) ^ 2 ≤ (I'.card : ℝ) := by
    have h2 : ((2 : ℕ) : ℝ) ≤ (Real.log (H : ℝ)) ^ (101 / 100 : ℝ) :=
      le_trans (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 20)
        (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num))
    exact pilatte_H_pow_le_N hε hε_le hH hN' h2
  have h7_le_R : (7 : ℝ) ≤ R := by
    have hJ'1 : (1 : ℝ) ≤ (J' : ℝ) := by exact_mod_cast hJ'0
    have he12 : (7 : ℝ) ≤ Real.exp (12 * (J' : ℝ)) := by
      linarith only [hJ'1, Real.add_one_le_exp (12 * (J' : ℝ))]
    have hVpow : (1 : ℝ) ≤ V₀ ^ ((J' : ℝ) / 2) := Real.one_le_rpow hV.1 (by positivity)
    dsimp only [R]; nlinarith only [he12, hVpow]
  have hR_le_bd : R ≤ Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2) := by
    dsimp only [R]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hV_pos.le hV_bd (by positivity)) (Real.exp_pos _).le
  have hquad_bound : |(1 / 2 : ℝ) * (g'I ⬝ᵥ (AZ *ᵥ g'I))| ≤ R * (I'.card : ℝ) + 6 * (I'.card : ℝ) := by
    have htri : |g'I ⬝ᵥ (AZ *ᵥ g'I)| ≤ |g'X ⬝ᵥ (AZX *ᵥ g'X)| + |(g'I ⬝ᵥ (AZ *ᵥ g'I)) - (g'X ⬝ᵥ (AZX *ᵥ g'X))| := by
      have := abs_add_le (g'X ⬝ᵥ (AZX *ᵥ g'X)) ((g'I ⬝ᵥ (AZ *ᵥ g'I)) - (g'X ⬝ᵥ (AZX *ᵥ g'X)))
      simpa using this
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [htri, hmain_le, hoff_split, hoff_bound]
  have htotal : |∑ d ∈ primeProducts P, c d *
      ∑ m ∈ I', g' m * g' (m + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) m| ≤
      R * (I'.card : ℝ) + 6 * (I'.card : ℝ) + (H : ℝ) ^ 2 := by
    have happrox' : |∑ d ∈ primeProducts P, c d *
        ∑ m ∈ I', g' m * g' (m + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) m -
        (1 / 2 : ℝ) * (g'I ⬝ᵥ (AZ *ᵥ g'I))| ≤ (H : ℝ) ^ 2 := happrox
    have htri := abs_add_le
      ((1 / 2 : ℝ) * (g'I ⬝ᵥ (AZ *ᵥ g'I)))
      ((∑ d ∈ primeProducts P, c d *
          ∑ m ∈ I', g' m * g' (m + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) m) -
        (1 / 2 : ℝ) * (g'I ⬝ᵥ (AZ *ᵥ g'I)))
    rw [add_sub_cancel] at htri
    exact htri.trans (add_le_add hquad_bound happrox')
  have hN_nn : (0 : ℝ) ≤ (I'.card : ℝ) := Nat.cast_nonneg _
  calc _ ≤ R * (I'.card : ℝ) + 6 * (I'.card : ℝ) + (I'.card : ℝ) :=
        htotal.trans (add_le_add le_rfl hH2_le_N)
    _ = (R + 7) * (I'.card : ℝ) := by ring
    _ ≤ (2 * R) * (I'.card : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [h7_le_R]) hN_nn
    _ ≤ (2 * (Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2))) * (I'.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hR_le_bd]) hN_nn
    _ = 2 * Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2) * (I'.card : ℝ) := by ring

/-- **Headline Theorem — Pilatte Decoupling Inequality (`tt25_pilatte_decoupling_thm33`,
`TT25` Theorem 3.3 Eq. (3.7)):**
For any sufficiently small `ε₁` (`0 < ε₁ ≤ exp(-1201)`), `exp(exp(1000 / ε₁²)) ≤ H`,
`1 ≤ J ≤ ε₁² log log H`, `1 ≤ J'`, `StrictMono idx : Fin J' → Fin J`, `pilatteVMax ε₁ H J ≤ V_bd`,
arbitrary edge signs `|c d| ≤ 1`, arbitrary real `1`-bounded `g : ℤ → ℝ`, arbitrary residue shifts
`b_res : ℕ → ℤ`, `σ ∈ {-1, +1}`, and any interval `I = Finset.Icc a b` of length
`N ≥ exp((log H)^{201/100})`:
`|∑_{d ∈ D} c_d ∑_{n ∈ I} g(n) g(n + σ d) ∏_k (1_{n ≡ b_{p_k} (mod p_k)} - 1/p_k)| ≤
  2 * V_bd ^ ((51 / 100) * J') * N`. -/
theorem tt25_pilatte_decoupling_thm33 {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_small : ε₁ ≤ Real.exp (-1201))
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {V_bd : ℝ} (hV_bd : pilatteVMax ε₁ H J ≤ V_bd)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {g : ℤ → ℝ} (hg : ∀ n, |g n| ≤ 1)
    (b_res : ℕ → ℤ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    |∑ d ∈ primeProducts P, c d *
      ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
        ∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n| ≤
      2 * V_bd ^ ((51 / 100 : ℝ) * (J' : ℝ)) * ((Finset.Icc a b).card : ℝ) := by
  dsimp only
  have hε_le : ε₁ ≤ 1 / 2000 := by
    have he1201 : (2000 : ℝ) ≤ Real.exp 1201 := by
      have h1 : (2000 : ℝ) ≤ 1 + 1201 * 2 := by norm_num
      have h2 := sq_le_exp_of_ge_nine (by norm_num : (9 : ℝ) ≤ 1201)
      nlinarith
    have hinv : Real.exp (-1201) ≤ 1 / 2000 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) he1201
    exact hε_small.trans hinv
  have hexp := tt25_pilatte_decoupling_exp hε hε_le hH hJ0 hJ hJ'0 hidx hV_bd hc hg b_res hσ hN
  -- Show `exp 1200 ≤ pilatteVMax ε₁ H J ≤ V_bd`, hence `exp(12 J') ≤ V_bd ^ (J' / 100)`
  have hV_big : Real.exp 1200 ≤ V_bd := by
    have hVlo := pilatte_V_ge_inv_eps hε hε_le hH hJ0 hJ
    have hinv_ge : Real.exp 1201 / 2 ≤ 1 / (2 * ε₁) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h1 : Real.exp 1201 * ε₁ ≤ 1 := by
        calc Real.exp 1201 * ε₁ ≤ Real.exp 1201 * Real.exp (-1201) :=
              mul_le_mul_of_nonneg_left hε_small (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      linarith
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have h1200 : Real.exp 1200 + 1 ≤ Real.exp 1201 / 2 := by
      have hmul : Real.exp 1201 = Real.exp 1 * Real.exp 1200 := by rw [← Real.exp_add]; norm_num
      have hge4 : (4 : ℝ) ≤ Real.exp 1200 := by linarith [Real.add_one_le_exp (1200 : ℝ)]
      rw [hmul]; nlinarith
    linarith
  have hVbd_pos : 0 < V_bd := lt_of_lt_of_le (Real.exp_pos _) hV_big
  have habs_exp : Real.exp (12 * (J' : ℝ)) ≤ V_bd ^ ((1 / 100 : ℝ) * (J' : ℝ)) := by
    calc Real.exp (12 * (J' : ℝ))
        = (Real.exp 1200) ^ ((1 / 100 : ℝ) * (J' : ℝ)) := by
          rw [← Real.exp_mul]; congr 1; ring
      _ ≤ V_bd ^ ((1 / 100 : ℝ) * (J' : ℝ)) :=
          Real.rpow_le_rpow (Real.exp_pos _).le hV_big (by positivity)
  have hprod_le : Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2) ≤
      V_bd ^ ((51 / 100 : ℝ) * (J' : ℝ)) := by
    calc Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2)
        ≤ V_bd ^ ((1 / 100 : ℝ) * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right habs_exp (Real.rpow_nonneg hVbd_pos.le _)
      _ = V_bd ^ ((1 / 100 : ℝ) * (J' : ℝ) + (J' : ℝ) / 2) := (Real.rpow_add hVbd_pos _ _).symm
      _ = V_bd ^ ((51 / 100 : ℝ) * (J' : ℝ)) := by congr 1; ring
  have hN_nn : (0 : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := Nat.cast_nonneg _
  exact hexp.trans (by
    calc 2 * Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2) * ((Finset.Icc a b).card : ℝ)
        = 2 * (Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2)) * ((Finset.Icc a b).card : ℝ) := by ring
      _ ≤ 2 * V_bd ^ ((51 / 100 : ℝ) * (J' : ℝ)) * ((Finset.Icc a b).card : ℝ) := by gcongr)

/-- Product-tuple (`Fintype.piFinset P`) form of `tt25_pilatte_decoupling_thm33` on the symmetric
real `1`-bounded single-function slice (`g₁ = g₂ = g : ℤ → ℝ`) of `TT25` Theorem 3.3 Eq. (3.7). -/
theorem tt25_pilatte_decoupling_thm33_piFinset {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_small : ε₁ ≤ Real.exp (-1201))
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {V_bd : ℝ} (hV_bd : pilatteVMax ε₁ H J ≤ V_bd)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {g : ℤ → ℝ} (hg : ∀ n, |g n| ≤ 1)
    (b_res : ℕ → ℤ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    |∑ f ∈ Fintype.piFinset P, c (∏ k : Fin J', f k) *
      ∑ n ∈ Finset.Icc a b, g n * g (n + σ * ((∏ k : Fin J', f k : ℕ) : ℤ)) *
        ∏ k : Fin J', centeredShiftFactor (f k) (b_res (f k)) n| ≤
      2 * V_bd ^ ((51 / 100 : ℝ) * (J' : ℝ)) * ((Finset.Icc a b).card : ℝ) := by
  dsimp only
  set P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
  have hε_le : ε₁ ≤ 1 / 2000 := hε_small.trans (by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      have h2 := sq_le_exp_of_ge_nine (by norm_num : (9 : ℝ) ≤ 1201); nlinarith))
  have hP := pilatte_subselection_primeFamily hε (by linarith) (pilatte_H_ge_200 hε hε_le hH)
    hJ0 hJ idx hidx
  have hbij :
      (∑ f ∈ Fintype.piFinset P, c (∏ k : Fin J', f k) *
        ∑ n ∈ Finset.Icc a b, g n * g (n + σ * ((∏ k : Fin J', f k : ℕ) : ℤ)) *
          ∏ k : Fin J', centeredShiftFactor (f k) (b_res (f k)) n) =
      ∑ d ∈ primeProducts P, c d *
        ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
          ∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n := by
    refine Finset.sum_bij (fun f _ => ∏ k : Fin J', f k)
      (fun f hf => mem_primeProducts_iff.mpr ⟨f, Fintype.mem_piFinset.mp hf, rfl⟩)
      (fun f₁ hf₁ f₂ hf₂ heq => by
        have hd : ((∏ k : Fin J', f₁ k : ℕ) : ℤ) ∈ signedPrimeProducts P := by
          rw [mem_signedPrimeProducts_iff, Int.natAbs_natCast]
          exact mem_primeProducts_iff.mpr ⟨f₁, Fintype.mem_piFinset.mp hf₁, rfl⟩
        funext k
        have h1 := (prime_dvd_natAbs_unique hP hd k).2.2 (f₁ k) (Fintype.mem_piFinset.mp hf₁ k)
          (by rw [Int.natAbs_natCast]; exact Finset.dvd_prod_of_mem f₁ (Finset.mem_univ k))
        have h2 := (prime_dvd_natAbs_unique hP hd k).2.2 (f₂ k) (Fintype.mem_piFinset.mp hf₂ k)
          (by rw [Int.natAbs_natCast, heq]; exact Finset.dvd_prod_of_mem f₂ (Finset.mem_univ k))
        exact h1.trans h2.symm)
      (fun d hd => by obtain ⟨f, hf, rfl⟩ := mem_primeProducts_iff.mp hd; exact ⟨f, Fintype.mem_piFinset.mpr hf, rfl⟩)
      (fun f hf => by
        have hd : ((∏ k : Fin J', f k : ℕ) : ℤ) ∈ signedPrimeProducts P := by
          rw [mem_signedPrimeProducts_iff, Int.natAbs_natCast]
          exact mem_primeProducts_iff.mpr ⟨f, Fintype.mem_piFinset.mp hf, rfl⟩
        have hfk : ∀ k : Fin J', f k = dPrime P ((∏ j : Fin J', f j : ℕ) : ℤ) k := fun k =>
          (prime_dvd_natAbs_unique hP hd k).2.2 (f k) (Fintype.mem_piFinset.mp hf k)
            (by rw [Int.natAbs_natCast]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ k))
        exact congrArg (c (∏ k : Fin J', f k) * ·)
          (Finset.sum_congr rfl fun n _ =>
            congrArg (g n * g (n + σ * ((∏ k : Fin J', f k : ℕ) : ℤ)) * ·)
              (Finset.prod_congr rfl fun k _ => by rw [hfk k])))
  rw [hbij]
  exact tt25_pilatte_decoupling_thm33 hε hε_small hH hJ0 hJ hJ'0 hidx hV_bd hc hg b_res hσ hN

/-- Convenience form for `b_res = 0`, `σ = 1`. -/
theorem tt25_pilatte_decoupling_thm33_zero_shift {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_small : ε₁ ≤ Real.exp (-1201))
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {V_bd : ℝ} (hV_bd : pilatteVMax ε₁ H J ≤ V_bd)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {g : ℤ → ℝ} (hg : ∀ n, |g n| ≤ 1)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    |∑ d ∈ primeProducts P, c d *
      ∑ n ∈ Finset.Icc a b, g n * g (n + (d : ℤ)) *
        ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n| ≤
      2 * V_bd ^ ((51 / 100 : ℝ) * (J' : ℝ)) * ((Finset.Icc a b).card : ℝ) := by
  simpa [centeredShiftFactor_zero] using
    tt25_pilatte_decoupling_thm33 hε hε_small hH hJ0 hJ hJ'0 hidx hV_bd hc hg (fun _ => 0) (Or.inl rfl) hN

/-- Complex `1`-bounded convenience form (`g : ℤ → ℂ`, `∀ n, ‖g n‖ ≤ 1`) via exact polarization:
`g(n) g(m) = (u(n)u(m) - v(n)v(m)) + i * (2 ((u+v)/2)(n)((u+v)/2)(m) - 2 ((u-v)/2)(n)((u-v)/2)(m))`. -/
theorem tt25_pilatte_decoupling_thm33_complex {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_small : ε₁ ≤ Real.exp (-1201))
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {V_bd : ℝ} (hV_bd : pilatteVMax ε₁ H J ≤ V_bd)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {g : ℤ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    (b_res : ℕ → ℤ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    ‖∑ d ∈ primeProducts P, (c d : ℂ) *
      ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
        ((∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n : ℝ) : ℂ)‖ ≤
      12 * V_bd ^ ((51 / 100 : ℝ) * (J' : ℝ)) * ((Finset.Icc a b).card : ℝ) := by
  dsimp only
  set P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
  let u : ℤ → ℝ := fun n => (g n).re
  let v : ℤ → ℝ := fun n => (g n).im
  let s : ℤ → ℝ := fun n => (u n + v n) / 2
  let t : ℤ → ℝ := fun n => (u n - v n) / 2
  have hu : ∀ n, |u n| ≤ 1 := fun n => (Complex.abs_re_le_norm (g n)).trans (hg n)
  have hv : ∀ n, |v n| ≤ 1 := fun n => (Complex.abs_im_le_norm (g n)).trans (hg n)
  have hs : ∀ n, |s n| ≤ 1 := fun n => by
    dsimp only [s]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]
    exact (abs_add_le (u n) (v n)).trans (by linarith [hu n, hv n])
  have ht : ∀ n, |t n| ≤ 1 := fun n => by
    dsimp only [t]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]
    exact (abs_sub (u n) (v n)).trans (by linarith [hu n, hv n])
  set Z : ℂ := ∑ d ∈ primeProducts P, (c d : ℂ) *
      ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
        ((∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n : ℝ) : ℂ)
  let S : (ℤ → ℝ) → ℝ := fun f =>
    ∑ d ∈ primeProducts P, c d *
      ∑ n ∈ Finset.Icc a b, f n * f (n + σ * (d : ℤ)) *
        ∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n
  have hRe : Z.re = S u - S v := by
    dsimp only [Z, S]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [u, v]; ring
  have hIm : Z.im = 2 * S s - 2 * S t := by
    dsimp only [Z, S]
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [s, t, u, v]; ring
  have hZ_le : ‖Z‖ ≤ |Z.re| + |Z.im| := Complex.norm_le_abs_re_add_abs_im Z
  have hBu := tt25_pilatte_decoupling_thm33 hε hε_small hH hJ0 hJ hJ'0 hidx hV_bd hc hu b_res hσ hN
  have hBv := tt25_pilatte_decoupling_thm33 hε hε_small hH hJ0 hJ hJ'0 hidx hV_bd hc hv b_res hσ hN
  have hBs := tt25_pilatte_decoupling_thm33 hε hε_small hH hJ0 hJ hJ'0 hidx hV_bd hc hs b_res hσ hN
  have hBt := tt25_pilatte_decoupling_thm33 hε hε_small hH hJ0 hJ hJ'0 hidx hV_bd hc ht b_res hσ hN
  have h1 : |Z.re| ≤ |S u| + |S v| := by rw [hRe]; exact abs_sub _ _
  have h2 : |Z.im| ≤ 2 * |S s| + 2 * |S t| := by
    rw [hIm]
    calc |2 * S s - 2 * S t| ≤ |2 * S s| + |2 * S t| := abs_sub _ _
      _ = 2 * |S s| + 2 * |S t| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Concrete non-vacuity witness for `tt25_pilatte_decoupling_thm33_zero_shift` instantiating
`J = J' = 1`, `idx = id`, `c = 1`, `g = 1` at `ε₁ = exp (-1201)`. -/
example {H : ℕ} {a b : ℤ}
    (hH : Real.exp (Real.exp (1000 / (Real.exp (-1201)) ^ 2)) ≤ (H : ℝ))
    (hJ : (1 : ℝ) ≤ (Real.exp (-1201)) ^ 2 * Real.log (Real.log (H : ℝ)))
    (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin 1 → Finset ℕ := fun k => pilattePrimeSet (Real.exp (-1201)) H 1 k.1
    |∑ d ∈ primeProducts P, (1 : ℝ) *
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) * (1 : ℝ) *
        ∏ k : Fin 1, centeredFactor (dPrime P (d : ℤ) k) n| ≤
      2 * (pilatteVMax (Real.exp (-1201)) H 1) ^ ((51 / 100 : ℝ) * (1 : ℝ)) *
        ((Finset.Icc a b).card : ℝ) :=
  tt25_pilatte_decoupling_thm33_zero_shift (Real.exp_pos _) le_rfl hH le_rfl hJ le_rfl
    strictMono_id le_rfl (fun _ => by norm_num) (fun _ => by norm_num) hN

end

end BallotBessel.PilatteDecoupling
