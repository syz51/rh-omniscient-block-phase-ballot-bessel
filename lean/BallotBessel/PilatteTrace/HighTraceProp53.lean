/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteTrace.AsymptoticBounds
import BallotBessel.PilatteTrace.UnpredictableWalks
import BallotBessel.PilatteWalks.ProhibitedDensity
import BallotBessel.PilatteWalks.SingleLitUnlit
import BallotBessel.PilatteWalks.UnlitWalkBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §13.3: Proposition 12.1 (Asymptotic) & Proposition 5.3 (High-Trace Bound)

Completes Pilatte's High-Trace Method (`arXiv:2310.19357`, §13.3 & Prop. 5.3) at `Bucket B = 0`
for arbitrary edge signs `|c d| ≤ 1`, arbitrary interval `I = Finset.Icc a b` of length
`N ≥ exp((log H)^(201/100))`, and arbitrary prime-block sub-selection `StrictMono idx : Fin J' → Fin J`:
- `pilatte_prop_12_1`: asymptotic unpredictable-walk sum `∑_{d ∈ Unp_SLr} ∏_{p ∈ d*} 1/p ≤ 1`;
- `pilatte_E_SLUr_bound`: unified `E_{S,L,U,r} ≤ exp(12 J' K) V^{J' K} N` across all `(S, Lset, U, r)`;
- `pilatte_high_trace_bound_exp`: typical-set density `|I \ Y_L| ≤ H₀^{-1/3} N` and Pilatte Eq. (25)
  `Tr((M_{Y_L}^K)ᵀ M_{Y_L}^K) ≤ exp(20 J' K) V^{J' K} N`;
- `pilatte_high_trace_bound`: spectral-ready `H^{-3}` form
  `Tr((M_{Y_L}^K)ᵀ M_{Y_L}^K) ≤ N * (exp(12 J') V_bd^{J'/2})^(2 K) * H^{-3}`
  wired directly for downstream `TT25-D` (`standalone-formalization`).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open scoped BigOperators
open Finset Matrix Real BallotBessel.PilatteWalks

noncomputable section

/-! ### 1. Pilatte Proposition 12.1 (Asymptotic `≤ 1` Form) -/

/-- **Pilatte Proposition 12.1 (asymptotic `≤ 1` form in Pilatte's regime):**
For any prime-block sub-selection `StrictMono idx : Fin J' → Fin J`, any partition
`S ⊔ Lset ⊔ U = Fin (2 * K) × Fin J'` with `U.card ≤ pilatteUCut ε₁ H`, and any `r ≤ K`,
the unpredictable walk reciprocal-prime sum is at most `1`. -/
theorem pilatte_prop_12_1 {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {S Lset U : Finset (Fin (2 * pilatteK H) × Fin J')} (hpart : IsPartition3 S Lset U)
    {r : ℕ} (hr : r ≤ pilatteK H) (hU : U.card ≤ pilatteUCut ε₁ H) :
    ∑ d ∈ Unp_SLr (fun k => pilattePrimeSet ε₁ H J (idx k).1)
          (pilatteL ε₁ H) (pilatteK H) S Lset r (pilatteTPred H),
      ∏ p ∈ dStarSet (fun k => pilattePrimeSet ε₁ H J (idx k).1) d, (1 / (p : ℝ)) ≤ 1 := by
  have hP := pilatte_subselection_primeFamily hε (by linarith) (pilatte_H_ge_200 hε hε_le hH) hJ0 hJ idx hidx
  have hH0 := pilatte_H0_ge_one hε hε_le hH
  have hHmax := pilatte_primeProducts_le_H hε hε_le hH hJ0 hJ hidx
  have hpar := pilatte_unp_params_valid hε hε_le hH
  have hexp := pilatte_prop_12_1_explicit hP hH0.1 hH0.2.1 hHmax hH0.2.2.1 hpart hr hU
    hpar.1 hpar.2.1 hpar.2.2.1 hpar.2.2.2.1 hpar.2.2.2.2
  exact le_trans hexp (pilatte_unp_rhs_le_one hε hε_le hH hJ0 hJ hJ'0 (pilatte_J'_le_J hidx))

/-! ### 2. Unified `E_{S,L,U,r}` Bound Across All `(S, Lset, U, r)` -/

/-- **Unified Pilatte §8–§12 `E_{S,L,U,r}` Bound:**
Combines `pilatte_lemma_8_7` (`U.card > U_cut`), `pilatte_prop_9_1` (`U.card ≤ U_cut ∧ S.card > J' L T_cut`),
`pilatte_predictable_E_bound` + `pilatte_unpredictable_E_bound` (`U.card ≤ U_cut ∧ S.card ≤ J' L T_cut`)
into one uniform bound valid for every 3-partition `(S, Lset, U)` and every `r ≤ K`. -/
theorem pilatte_E_SLUr_bound {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ))
    {S Lset U : Finset (Fin (2 * pilatteK H) × Fin J')} (hpart : IsPartition3 S Lset U)
    {r : ℕ} (hr : r ≤ pilatteK H) :
    E_SLUr (fun k => pilattePrimeSet ε₁ H J (idx k).1) (pilatteL ε₁ H) a b S Lset U r ≤
      Real.exp (12 * ((J' * pilatteK H : ℕ) : ℝ)) *
        (pilatteVMax ε₁ H J) ^ (J' * pilatteK H) * ((Finset.Icc a b).card : ℝ) := by
  let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
  let K := pilatteK H
  let L := pilatteL ε₁ H
  let U_cut := pilatteUCut ε₁ H
  let T_cut := pilatteTCut ε₁ H
  let t_pred := pilatteTPred H
  let V := pilatteVMax ε₁ H J
  let N := (Finset.Icc a b).card
  have hJ'le : J' ≤ J := pilatte_J'_le_J hidx
  have hP := pilatte_subselection_primeFamily hε (by linarith) (pilatte_H_ge_200 hε hε_le hH) hJ0 hJ idx hidx
  have hH0 := pilatte_H0_ge_one hε hε_le hH
  have hV := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hK := pilatte_K_bounds hε hε_le hH
  have hJK_pos : 1 ≤ J' * K := Nat.mul_pos hJ'0 hK.2.2.2
  have hpart_card : S.card + Lset.card + U.card = 2 * K * J' := by
    have hdisj1 := hpart.1
    have hdisj2 : Disjoint (S ∪ Lset) U := Finset.disjoint_union_left.mpr ⟨hpart.2.1, hpart.2.2.1⟩
    calc S.card + Lset.card + U.card
        = (S ∪ Lset).card + U.card := by rw [Finset.card_union_of_disjoint hdisj1]
      _ = (S ∪ Lset ∪ U).card := (Finset.card_union_of_disjoint hdisj2).symm
      _ = (Finset.univ : Finset (Fin (2 * K) × Fin J')).card := by rw [hpart.2.2.2]
      _ = 2 * K * J' := by simp
  have hS_le_2KJ : S.card ≤ 2 * K * J' := by omega
  have hVpow_ge1 : 1 ≤ V ^ (J' * K) := one_le_pow₀ hV.1
  have hE12_ge2 : (2 : ℝ) ≤ Real.exp (12 * ((J' * K : ℕ) : ℝ)) := by
    have : (1 : ℝ) ≤ ((J' * K : ℕ) : ℝ) := by exact_mod_cast hJK_pos
    linarith [Real.add_one_le_exp (12 * ((J' * K : ℕ) : ℝ))]
  have hN_ge_dStar : ∀ d ∈ D_SLr P L K S Lset r, ∏ p ∈ dStarSet P d, p ≤ N := fun d hd => by
    have hdin := (mem_D_SLr_iff P L K S Lset r d).mp hd
    have h1 := pilatte_prod_dStarSet_le_H_pow hP hH0.2.1 hdin.1
    have hM := (pilatte_prop91_params hε hε_le hH hJ hJ'le (Nat.zero_le _)).2.2
    have h2 : ((2 * K * J' : ℕ) : ℝ) ≤ (Real.log (H : ℝ)) ^ (101 / 100 : ℝ) :=
      le_trans (by exact_mod_cast Nat.le_trans (Nat.mul_le_mul_right J' (by omega : 2 * K ≤ 4 * K)) (Nat.le_add_right _ _)) hM
    exact_mod_cast le_trans h1 (pilatte_H_pow_le_N hε hε_le hH hN h2)
  by_cases hU : U_cut < U.card
  · -- Case 1: Many unlit indices (`U.card > U_cut`) → `pilatte_lemma_8_7`
    have h87 := pilatte_lemma_8_7 hP hH0.1 L a b hpart r hN_ge_dStar
    have hfac := pilatte_unlit_factor_le_one hε hε_le hH hJ0 hJ hJ'0 hJ'le hS_le_2KJ hU
    have hleN : E_SLUr P L a b S Lset U r ≤ (N : ℝ) := by
      have hre : 2 * (N : ℝ) * (2 : ℝ) ^ S.card * (2 : ℝ) ^ (2 * K) *
          ((2 * K * J' : ℕ) : ℝ) ^ (2 * K * J') * (max 1 V) ^ (2 * K * J') *
          (pilatteH0 ε₁ H) ^ (-(U.card : ℝ) / 2) =
          (N : ℝ) * (2 * (2 : ℝ) ^ S.card * (2 : ℝ) ^ (2 * K) *
            ((2 * K * J' : ℕ) : ℝ) ^ (2 * K * J') * (max 1 V) ^ (2 * K * J') *
            (pilatteH0 ε₁ H) ^ (-(U.card : ℝ) / 2)) := by ring
      rw [hre] at h87
      have := mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg (α := ℝ) N)
      linarith
    have h1 : (1 : ℝ) ≤ Real.exp (12 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · push Not at hU
    by_cases hS : J' * L * T_cut < S.card
    · -- Case 2: Few unlit indices, many single indices (`S.card > J' * L * T_cut`) → `pilatte_prop_9_1`
      have hp91 := pilatte_prop91_params hε hε_le hH hJ hJ'le hU
      have h91 := pilatte_prop_9_1 (r := r) hP hH0.1 hH0.2.1 hH0.2.2.2 hpart hp91.1 hp91.2.1 hS a b
        (pilatte_H_pow_le_N hε hε_le hH hN hp91.2.2)
      have hmain := pilatte_prop91_main_le_N hε hε_le hH hJ hJ'0 hJ'le hN
      have hrem := pilatte_prop91_rem_le_one hε hε_le hH hJ0 hJ hJ'0 hJ'le hS_le_2KJ
      have hle2N : E_SLUr P L a b S Lset U r ≤ 2 * (N : ℝ) := by
        have hre : (3 : ℝ) ^ (2 * K * J' + J' * L * (T_cut + 1)) * (2 : ℝ) ^ (S.card + 1) *
            (N : ℝ) * sieveRemainderBound J' K L T_cut (pilatteH0 ε₁ H) (H : ℝ) V =
            (N : ℝ) * ((3 : ℝ) ^ (2 * K * J' + J' * L * (T_cut + 1)) * (2 : ℝ) ^ (S.card + 1) *
              sieveRemainderBound J' K L T_cut (pilatteH0 ε₁ H) (H : ℝ) V) := by ring
        rw [hre] at h91
        have := mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg (α := ℝ) N)
        linarith
      have h2 : (2 : ℝ) ≤ Real.exp (12 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    · -- Case 3: Few unlit & few single indices → split `D_SLr = Prd_SLr ⊔ Unp_SLr`
      push Not at hS
      have hsub : Prd_SLr P L K S Lset r t_pred ⊆ D_SLr P L K S Lset r := fun d hd =>
        (mem_D_SLr_iff P L K S Lset r d).mpr ((mem_Prd_SLr_iff P L K S Lset r t_pred d).mp hd).1
      have hsplit : E_SLUr P L a b S Lset U r =
          (∑ d ∈ Prd_SLr P L K S Lset r t_pred, |innerSumSLU P L a b Lset U d|) +
          (∑ d ∈ Unp_SLr P L K S Lset r t_pred, |innerSumSLU P L a b Lset U d|) := by
        unfold E_SLUr Unp_SLr
        rw [add_comm, Finset.sum_sdiff hsub]
      rw [hsplit]
      have ht_pos : 1 ≤ t_pred := by
        have hpar := pilatte_unp_params_valid hε hε_le hH; omega
      have hprd_base := pilatte_predictable_E_bound hP hH0.1 hpart hr ht_pos
        (fun d hd => hN_ge_dStar d (hsub hd))
      have hprd_fac := pilatte_pred_factor_le_exp hε hε_le hH hJ0 hJ hJ'0 hJ'le hpart_card hS
      have hprd : ∑ d ∈ Prd_SLr P L K S Lset r t_pred, |innerSumSLU P L a b Lset U d| ≤
          Real.exp (11 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ) := by
        have hre : 2 * (2 : ℝ) ^ S.card * (N : ℝ) *
            ((2 : ℝ) ^ (2 * K) * (((2 : ℝ) ^ (4 * K) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 *
              ((max 1 (2 * K) : ℕ) : ℝ) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2))) ^ J') *
              (max 1 V) ^ (S.card + (Lset.card + U.card) / 2)) =
            (2 * (2 : ℝ) ^ S.card * ((2 : ℝ) ^ (2 * K) *
              (((2 : ℝ) ^ (4 * K) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 *
                ((max 1 (2 * K) : ℕ) : ℝ) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2))) ^ J') *
              (max 1 V) ^ (S.card + (Lset.card + U.card) / 2))) * (N : ℝ) := by ring
        rw [hre] at hprd_base
        exact le_trans hprd_base (mul_le_mul_of_nonneg_right hprd_fac (Nat.cast_nonneg _))
      have hpar := pilatte_unp_params_valid hε hε_le hH
      have hHmax := pilatte_primeProducts_le_H hε hε_le hH hJ0 hJ hidx
      have hunp_base := pilatte_unpredictable_E_bound hP hH0.1 hH0.2.1 hHmax hH0.2.2.1 hpart hr hU
        hpar.1 hpar.2.1 hpar.2.2.1 hpar.2.2.2.1 hpar.2.2.2.2
        (fun d hd => hN_ge_dStar d (Finset.mem_sdiff.mp hd).1)
      have hunp_rhs := pilatte_unp_rhs_le_one hε hε_le hH hJ0 hJ hJ'0 hJ'le
      have hunp : ∑ d ∈ Unp_SLr P L K S Lset r t_pred, |innerSumSLU P L a b Lset U d| ≤
          Real.exp (11 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ) := by
        have hstep1 : ∑ d ∈ Unp_SLr P L K S Lset r t_pred, |innerSumSLU P L a b Lset U d| ≤
            2 * (2 : ℝ) ^ S.card * (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left hunp_rhs (show 0 ≤ 2 * (2 : ℝ) ^ S.card * (N : ℝ) by positivity)
          linarith
        have h2S : 2 * (2 : ℝ) ^ S.card ≤ Real.exp (11 * ((J' * K : ℕ) : ℝ)) := by
          have hcomb : 2 * (2 : ℝ) ^ S.card = (2 : ℝ) ^ (S.card + 1) := by rw [pow_succ']
          rw [hcomb]
          refine pow_le_exp_of_log_le (by norm_num) ?_
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have h1le : (1 : ℝ) ≤ ((J' * K : ℕ) : ℝ) := by exact_mod_cast hJK_pos
          have hS' : (S.card : ℝ) ≤ 2 * ((J' * K : ℕ) : ℝ) := by
            have : S.card ≤ 2 * (J' * K) := by
              have hcomm : 2 * K * J' = 2 * (J' * K) := by ring
              omega
            exact_mod_cast this
          have hcast : ((S.card + 1 : ℕ) : ℝ) = (S.card : ℝ) + 1 := by push_cast; ring
          rw [hcast]; nlinarith only [hlog2, hlog2_nn, h1le, hS']
        have h2SV : 2 * (2 : ℝ) ^ S.card ≤ Real.exp (11 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) := by
          have hexp_nn : 0 ≤ Real.exp (11 * ((J' * K : ℕ) : ℝ)) := by positivity
          nlinarith only [h2S, hVpow_ge1, hexp_nn]
        exact le_trans hstep1 (mul_le_mul_of_nonneg_right h2SV (Nat.cast_nonneg _))
      have h2exp : 2 * Real.exp (11 * ((J' * K : ℕ) : ℝ)) ≤ Real.exp (12 * ((J' * K : ℕ) : ℝ)) := by
        have h1 : (2 : ℝ) ≤ Real.exp ((J' * K : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((J' * K : ℕ) : ℝ) := by exact_mod_cast hJK_pos
          linarith [Real.add_one_le_exp ((J' * K : ℕ) : ℝ)]
        calc 2 * Real.exp (11 * ((J' * K : ℕ) : ℝ))
            ≤ Real.exp ((J' * K : ℕ) : ℝ) * Real.exp (11 * ((J' * K : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = Real.exp (12 * ((J' * K : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      have hnn : 0 ≤ V ^ (J' * K) * (N : ℝ) := mul_nonneg (by linarith [hVpow_ge1]) (Nat.cast_nonneg _)
      calc _ ≤ Real.exp (11 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ) +
                Real.exp (11 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ) := add_le_add hprd hunp
        _ = (2 * Real.exp (11 * ((J' * K : ℕ) : ℝ))) * (V ^ (J' * K) * (N : ℝ)) := by ring
        _ ≤ Real.exp (12 * ((J' * K : ℕ) : ℝ)) * (V ^ (J' * K) * (N : ℝ)) := mul_le_mul_of_nonneg_right h2exp hnn
        _ = Real.exp (12 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ) := by ring

/-! ### 3. Pilatte Proposition 5.3 (`pilatte_high_trace_bound_exp` & `pilatte_high_trace_bound`) -/

/-- **Pilatte Proposition 5.3 (Eq. (25) exponential form + typical set `Y_L` density):**
Unconditionally at `Bucket B = 0` for arbitrary edge signs `|c d| ≤ 1`, arbitrary interval
`I = Finset.Icc a b` with `N ≥ exp((log H)^(201/100))`, and arbitrary prime-block sub-selection
`StrictMono idx : Fin J' → Fin J`:
1. `|I \ Y_L| ≤ H₀^{-1/3} * N`;
2. `Tr((M_{Y_L}^K)ᵀ M_{Y_L}^K) ≤ exp(20 * J' * K) * V^{J' * K} * N`. -/
theorem pilatte_high_trace_bound_exp {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    let K : ℕ := pilatteK H
    let L : ℕ := pilatteL ε₁ H
    let Y : Set ℤ := typicalSetYL P L
    (((Finset.Icc a b).filter (fun n => n ∉ Y)).card : ℝ) ≤
      (pilatteH0 ε₁ H) ^ (-(1 / 3 : ℝ)) * ((Finset.Icc a b).card : ℝ) ∧
    Matrix.trace ((nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight c P Y (Finset.Icc a b)) ^ K)ᵀ *
      (nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight c P Y (Finset.Icc a b)) ^ K)) ≤
      Real.exp (20 * ((J' * K : ℕ) : ℝ)) *
        (pilatteVMax ε₁ H J) ^ (J' * K) * ((Finset.Icc a b).card : ℝ) := by
  dsimp only
  set P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
  set K := pilatteK H
  set L := pilatteL ε₁ H
  set V := pilatteVMax ε₁ H J
  set N := (Finset.Icc a b).card
  have hJ'le : J' ≤ J := pilatte_J'_le_J hidx
  have hP := pilatte_subselection_primeFamily hε (by linarith) (pilatte_H_ge_200 hε hε_le hH) hJ0 hJ idx hidx
  have hH0 := pilatte_H0_ge_one hε hε_le hH
  have hK := pilatte_K_bounds hε hε_le hH
  have hV := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV_nn : 0 ≤ V := by linarith [hV.1]
  have hHmax := pilatte_primeProducts_le_H hε hε_le hH hJ0 hJ hidx
  have hcardD : ((signedPrimeProducts P).card : ℝ) ≤ 2 * (H : ℝ) := by
    exact_mod_cast pilatte_signedPrimeProducts_card_le hP hHmax
  have hmod_le : ∀ Q ∈ prohibitedProgs P L, Q.2 ≤ N := fun Q hQ => by
    obtain ⟨ℓ, hℓ, d, hd, rfl⟩ := (mem_prohibitedProgs_iff P L Q).mp hQ
    obtain ⟨hd_mem, hd_prim⟩ := (mem_primProhibitedOfLen_iff P L ℓ d).mp hd
    have hspec := prohibitedAP_spec hP hd_mem hd_prim.1.2.2.2.2.1
    rw [hspec.2.1]
    have h1 := pilatte_prod_dStarSet_le_H_pow hP hH0.2.1 hd_mem
    have hp91 := (pilatte_prop91_params hε hε_le hH hJ hJ'le (Nat.zero_le _)).2.2
    have hℓ_le : ℓ * J' ≤ 4 * K * J' + J' * L * (pilatteTCut ε₁ H + 1) := by
      have hℓL : ℓ ≤ L := (Finset.mem_Ioc.mp hℓ).2
      calc ℓ * J' ≤ L * J' := Nat.mul_le_mul_right J' hℓL
        _ = J' * L := Nat.mul_comm _ _
        _ ≤ J' * L * (pilatteTCut ε₁ H + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        _ ≤ 4 * K * J' + J' * L * (pilatteTCut ε₁ H + 1) := Nat.le_add_left _ _
    exact_mod_cast le_trans h1 (pilatte_H_pow_le_N hε hε_le hH hN
      (le_trans (by exact_mod_cast hℓ_le) hp91))
  refine ⟨pilatte_lemma_13_2_H0_third hP hJ'0 hH0.1 hH0.2.1 hH0.2.2.2 a b hmod_le
    (pilatte_density_dom_bound hε hε_le hH hJ0 hJ hJ'0 hJ'le), ?_⟩
  have h86 := pilatte_lemma_8_6 hP hHmax hc L a b hK.2.2.2
  have htag_part : ∀ tag : Fin (2 * K) × Fin J' → Fin 3,
      IsPartition3 (Finset.univ.filter fun ij => tag ij = 0)
        (Finset.univ.filter fun ij => tag ij = 1)
        (Finset.univ.filter fun ij => tag ij = 2) := fun tag => by
    refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2, ?_⟩
    ext ij; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases tag ij with ⟨v, hv⟩
    match v with
    | 0 => left; left; rfl
    | 1 => left; right; rfl
    | 2 => right; rfl
    | _ + 3 => omega
  have hsum_le : ∑ tag : Fin (2 * K) × Fin J' → Fin 3, ∑ r ∈ Finset.Icc 1 K,
      E_SLUr P L a b (Finset.univ.filter fun ij => tag ij = 0)
        (Finset.univ.filter fun ij => tag ij = 1)
        (Finset.univ.filter fun ij => tag ij = 2) r ≤
      ((3 : ℝ) ^ (2 * K * J') * (K : ℝ)) *
        (Real.exp (12 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ)) := by
    calc _ ≤ ∑ _tag : Fin (2 * K) × Fin J' → Fin 3, ∑ _r ∈ Finset.Icc 1 K,
              (Real.exp (12 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ)) :=
          Finset.sum_le_sum fun tag _ => Finset.sum_le_sum fun r hr =>
            pilatte_E_SLUr_bound hε hε_le hH hJ0 hJ hJ'0 hidx hN (htag_part tag) (Finset.mem_Icc.mp hr).2
      _ = ((3 : ℝ) ^ (2 * K * J') * (K : ℝ)) *
            (Real.exp (12 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
            Fintype.card_fin, Nat.card_Icc, nsmul_eq_mul]
          have hKsub : K + 1 - 1 = K := by omega
          rw [hKsub]; push_cast; ring
  have hass := pilatte_trace_assembly_bounds hε hε_le hH hJ'0 hN
  have hterm1 : ((signedPrimeProducts P).card : ℝ) *
      (∑ tag : Fin (2 * K) × Fin J' → Fin 3, ∑ r ∈ Finset.Icc 1 K,
        E_SLUr P L a b (Finset.univ.filter fun ij => tag ij = 0)
          (Finset.univ.filter fun ij => tag ij = 1)
          (Finset.univ.filter fun ij => tag ij = 2) r) ≤
      Real.exp (18 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ) := by
    calc _ ≤ (2 * (H : ℝ)) * (((3 : ℝ) ^ (2 * K * J') * (K : ℝ)) *
              (Real.exp (12 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ))) :=
            mul_le_mul hcardD hsum_le
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = ((2 * (H : ℝ)) * ((3 : ℝ) ^ (2 * K * J') * (K : ℝ))) *
            (Real.exp (12 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ)) := by ring
      _ ≤ Real.exp (6 * ((J' * K : ℕ) : ℝ)) *
            (Real.exp (12 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hass.1 (by positivity)
      _ = Real.exp (18 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ) := by
            rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]; congr 3; ring
  have hterm2 : 4 * ((2 * K + 1 : ℕ) : ℝ) * (H : ℝ) * ((signedPrimeProducts P).card : ℝ) ^ (2 * K + 1) ≤
      Real.exp (18 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ) := by
    have hleN : 4 * ((2 * K + 1 : ℕ) : ℝ) * (H : ℝ) * ((signedPrimeProducts P).card : ℝ) ^ (2 * K + 1) ≤ (N : ℝ) :=
      le_trans (by gcongr) hass.2.1
    have hge1 : (1 : ℝ) ≤ Real.exp (18 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) := by
      have : (1 : ℝ) ≤ Real.exp (18 * ((J' * K : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
      have : (1 : ℝ) ≤ V ^ (J' * K) := one_le_pow₀ hV.1
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have h2exp : 2 * Real.exp (18 * ((J' * K : ℕ) : ℝ)) ≤ Real.exp (20 * ((J' * K : ℕ) : ℝ)) := by
    have hJK1 : (1 : ℝ) ≤ ((J' * K : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hJ'0 hK.2.2.2
    have h2le : (2 : ℝ) ≤ Real.exp (2 * ((J' * K : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (2 * ((J' * K : ℕ) : ℝ))]
    calc 2 * Real.exp (18 * ((J' * K : ℕ) : ℝ))
        ≤ Real.exp (2 * ((J' * K : ℕ) : ℝ)) * Real.exp (18 * ((J' * K : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h2le (by positivity)
      _ = Real.exp (20 * ((J' * K : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  calc Matrix.trace _ ≤ _ := h86
    _ ≤ Real.exp (18 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ) +
        Real.exp (18 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ) := add_le_add hterm1 hterm2
    _ = (2 * Real.exp (18 * ((J' * K : ℕ) : ℝ))) * (V ^ (J' * K) * (N : ℝ)) := by ring
    _ ≤ Real.exp (20 * ((J' * K : ℕ) : ℝ)) * (V ^ (J' * K) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right h2exp (by positivity)
    _ = Real.exp (20 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * (N : ℝ) := by ring

/-- **Pilatte Proposition 5.3 (spectral-ready `H^{-3}` form for `TT25-D`):**
For any `V_bd ≥ pilatteVMax ε₁ H J`, arbitrary edge signs `|c d| ≤ 1`, arbitrary interval
`I = Finset.Icc a b` of length `N ≥ exp((log H)^(201/100))`, and arbitrary prime-block
sub-selection `StrictMono idx : Fin J' → Fin J`:
1. `|I \ Y_L| ≤ H₀^{-1/3} * N`;
2. `Tr((M_{Y_L}^K)ᵀ M_{Y_L}^K) ≤ N * (exp(12 * J') * V_bd^{J'/2})^(2 * K) * H^{-3}`. -/
theorem pilatte_high_trace_bound {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {V_bd : ℝ} (hV_bd : pilatteVMax ε₁ H J ≤ V_bd)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    let K : ℕ := pilatteK H
    let L : ℕ := pilatteL ε₁ H
    let Y : Set ℤ := typicalSetYL P L
    (((Finset.Icc a b).filter (fun n => n ∉ Y)).card : ℝ) ≤
      (pilatteH0 ε₁ H) ^ (-(1 / 3 : ℝ)) * ((Finset.Icc a b).card : ℝ) ∧
    Matrix.trace ((nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight c P Y (Finset.Icc a b)) ^ K)ᵀ *
      (nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight c P Y (Finset.Icc a b)) ^ K)) ≤
      ((Finset.Icc a b).card : ℝ) *
        (Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2)) ^ (2 * K) *
        (H : ℝ) ^ (-(3 : ℝ)) := by
  dsimp only
  obtain ⟨hdens, htr⟩ := pilatte_high_trace_bound_exp hε hε_le hH hJ0 hJ hJ'0 hidx hc hN
  refine ⟨hdens, le_trans htr ?_⟩
  set K := pilatteK H
  set V := pilatteVMax ε₁ H J
  have hV := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV_nn : 0 ≤ V := by linarith [hV.1]
  have hVbd_pos : 0 < V_bd := lt_of_lt_of_le (by linarith [hV.1]) hV_bd
  have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH
  have hH3 := (pilatte_trace_assembly_bounds hε hε_le hH hJ'0 hN).2.2
  have hH3_inv : Real.exp (20 * ((J' * K : ℕ) : ℝ)) ≤
      Real.exp (24 * ((J' * K : ℕ) : ℝ)) * (H : ℝ) ^ (-(3 : ℝ)) := by
    have hmul : Real.exp (20 * ((J' * K : ℕ) : ℝ)) * (H : ℝ) ^ (3 : ℝ) ≤ Real.exp (24 * ((J' * K : ℕ) : ℝ)) := by
      calc _ ≤ Real.exp (20 * ((J' * K : ℕ) : ℝ)) * Real.exp (4 * ((J' * K : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hH3 (by positivity)
        _ = Real.exp (24 * ((J' * K : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hinv : (H : ℝ) ^ (-(3 : ℝ)) = ((H : ℝ) ^ (3 : ℝ))⁻¹ := Real.rpow_neg hH_pos.le 3
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hH_pos 3)]
    exact hmul
  have hV_pow : V ^ (J' * K) ≤ V_bd ^ (J' * K) := pow_le_pow_left₀ (by linarith [hV.1]) hV_bd (J' * K)
  have hrhs_eq : (Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2)) ^ (2 * K) =
      Real.exp (24 * ((J' * K : ℕ) : ℝ)) * V_bd ^ (J' * K) := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (V_bd ^ ((J' : ℝ) / 2)),
      ← Real.rpow_mul hVbd_pos.le]
    congr 1
    · congr 1; push_cast; ring
    · rw [← Real.rpow_natCast V_bd (J' * K)]; congr 1; push_cast; ring
  rw [hrhs_eq]
  have hN_nn : (0 : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := Nat.cast_nonneg _
  have hH_nn : 0 ≤ (H : ℝ) ^ (-(3 : ℝ)) := Real.rpow_nonneg hH_pos.le _
  calc Real.exp (20 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) * ((Finset.Icc a b).card : ℝ)
      ≤ (Real.exp (24 * ((J' * K : ℕ) : ℝ)) * (H : ℝ) ^ (-(3 : ℝ))) * V_bd ^ (J' * K) *
          ((Finset.Icc a b).card : ℝ) := by gcongr
    _ = ((Finset.Icc a b).card : ℝ) * (Real.exp (24 * ((J' * K : ℕ) : ℝ)) * V_bd ^ (J' * K)) *
          (H : ℝ) ^ (-(3 : ℝ)) := by ring

/-- Concrete non-vacuity witness instantiating `pilatte_high_trace_bound` at
`ε₁ = 1 / 2000`, `J = J' = 1`, `idx = id`, and constant sign `c = 1`. -/
example {H : ℕ} {a b : ℤ}
    (hH : Real.exp (Real.exp (1000 / (1 / 2000 : ℝ) ^ 2)) ≤ (H : ℝ))
    (hJ : (1 : ℝ) ≤ (1 / 2000 : ℝ) ^ 2 * Real.log (Real.log (H : ℝ)))
    (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin 1 → Finset ℕ := fun k => pilattePrimeSet (1 / 2000) H 1 k.1
    Matrix.trace ((nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight (fun _ => 1) P (typicalSetYL P (pilatteL (1 / 2000) H)) (Finset.Icc a b)) ^
          pilatteK H)ᵀ *
      (nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight (fun _ => 1) P (typicalSetYL P (pilatteL (1 / 2000) H)) (Finset.Icc a b)) ^
          pilatteK H)) ≤
      ((Finset.Icc a b).card : ℝ) *
        (Real.exp (12 * (1 : ℝ)) * (pilatteVMax (1 / 2000) H 1) ^ ((1 : ℝ) / 2)) ^ (2 * pilatteK H) *
        (H : ℝ) ^ (-(3 : ℝ)) :=
  (pilatte_high_trace_bound (by norm_num) le_rfl hH le_rfl hJ le_rfl strictMono_id le_rfl
    (fun _ => by norm_num) hN).2

end

end BallotBessel.PilatteTrace
