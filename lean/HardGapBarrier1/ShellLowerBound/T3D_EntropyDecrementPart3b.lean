/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_EntropyDecrementPart3a

set_option autoImplicit false

/-!
# Track 3D — Entropy Decrement Part 3b: Tao15 Lemma 3.2 Iteration (`T3D_EntropyDecrementPart3b`)

Proves Tao15 Lemma 3.2 (`tao15_lemma32_entropy_decrement`) without triple logs:
1. `taoHSeq H₀ δ_I j`: `H_{j+1} = (⌈16 log H_j / δ_I⌉₊ + 1) * H_j`.
2. `sum_inv_nlogn_ge`: elementary double-dyadic bound `∑_{j < 2^(2^R)} 1 / ((j+2) log(j+2)) ≥ (R - 1) / 4`.
3. `log_taoHSeq_le`: `log H_j ≤ B * (j + 2) * log (j + 2)`.
4. `tao15_lemma32_entropy_decrement`: produces `j < 2 ^ (2 ^ R)` with
   `finMutualInfo (logRange X ω) (logPMF X ω) ... (muBlock H_j) (modProd (δ j) H_j) ≤ δ_I * H_j / log H_j`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real

/-- Recursive Tao15 scale sequence `taoHSeq H₀ δ_I j` with `H_{j+1} = (⌈16 log H_j / δ_I⌉₊ + 1) * H_j`. -/
noncomputable def taoHSeq (H₀ : ℕ) (δ_I : ℝ) : ℕ → ℕ
  | 0 => H₀
  | j + 1 => (⌈16 * Real.log (taoHSeq H₀ δ_I j : ℝ) / δ_I⌉₊ + 1) * taoHSeq H₀ δ_I j

lemma taoHSeq_ge (H₀ : ℕ) (δ_I : ℝ) (j : ℕ) : H₀ ≤ taoHSeq H₀ δ_I j := by
  induction j with
  | zero => exact le_rfl
  | succ k ih =>
    unfold taoHSeq
    exact ih.trans (Nat.le_mul_of_pos_left _ (by omega))

/-- Elementary divergence of `∑_{j < 2 ^ (2 ^ R)} 1 / ((j + 2) log (j + 2)) ≥ (R - 1) / 4`. -/
lemma sum_inv_nlogn_ge (R : ℕ) (_hR : 1 ≤ R) :
    ((R - 1 : ℕ) : ℝ) / 4 ≤
      ∑ j ∈ Finset.range (2 ^ (2 ^ R)), (1 : ℝ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := by
  have hdyad1 : ∀ m : ℕ, 1 ≤ m →
      (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.Ico (2 ^ m - 2) (2 ^ (m + 1) - 2),
          (1 : ℝ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := fun m hm => by
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have hcard : (Finset.Ico (2 ^ m - 2) (2 ^ (m + 1) - 2)).card = 2 ^ m := by
      rw [Nat.card_Ico, pow_succ]; omega
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
      rwa [Real.log_exp] at this
    calc (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))
        = ((2 ^ m : ℕ) : ℝ) * (1 / (((2 ^ (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
            push_cast; rw [pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0), (by positivity : (m : ℝ) + 1 ≠ 0)]
      _ = ∑ _j ∈ Finset.Ico (2 ^ m - 2) (2 ^ (m + 1) - 2),
            (1 : ℝ) / (((2 ^ (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico (2 ^ m - 2) (2 ^ (m + 1) - 2),
            (1 : ℝ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hI := Finset.mem_Ico.mp hj
            have hj_le : j + 2 ≤ 2 ^ (m + 1) := by omega
            have hj_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
            have hlog_pos : 0 < Real.log ((j + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < j + 2))
            have hlog_le : Real.log ((j + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
              calc Real.log ((j + 2 : ℕ) : ℝ) ≤ Real.log ((2 ^ (m + 1) : ℕ) : ℝ) :=
                    Real.log_le_log hj_pos (by exact_mod_cast hj_le)
                _ = ((m + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
                _ ≤ ((m + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
                _ = ((m + 1 : ℕ) : ℝ) := mul_one _
            refine one_div_le_one_div_of_le (mul_pos hj_pos hlog_pos) ?_
            exact mul_le_mul (by exact_mod_cast hj_le) hlog_le hlog_pos.le (by positivity)
  have hsum_m : ∑ m ∈ Finset.Ico 1 (2 ^ R), (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.range (2 ^ (2 ^ R)), (1 : ℝ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := by
    have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 (2 ^ R) : Set ℕ) (fun m => Finset.Ico (2 ^ m - 2) (2 ^ (m + 1) - 2)) := by
      intro m₁ h1 m₂ h2 hne
      simp only [Finset.mem_coe, Finset.mem_Ico] at h1 h2
      refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
      simp only [Finset.mem_Ico] at hj1 hj2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt; omega
      · have hle : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hgt; omega
    have hsub : (Finset.Ico 1 (2 ^ R)).biUnion (fun m => Finset.Ico (2 ^ m - 2) (2 ^ (m + 1) - 2)) ⊆
        Finset.range (2 ^ (2 ^ R)) := fun j hj => by
      obtain ⟨m, hm, hjI⟩ := Finset.mem_biUnion.mp hj
      have hm_lt : m + 1 ≤ 2 ^ R := (Finset.mem_Ico.mp hm).2
      have hpow : 2 ^ (m + 1) ≤ 2 ^ (2 ^ R) := Nat.pow_le_pow_right (by norm_num) hm_lt
      have hj_lt : j < 2 ^ (m + 1) - 2 := (Finset.mem_Ico.mp hjI).2
      exact Finset.mem_range.mpr (by omega)
    calc ∑ m ∈ Finset.Ico 1 (2 ^ R), (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))
        ≤ ∑ m ∈ Finset.Ico 1 (2 ^ R), ∑ j ∈ Finset.Ico (2 ^ m - 2) (2 ^ (m + 1) - 2),
            (1 : ℝ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun m hm => hdyad1 m (Finset.mem_Ico.mp hm).1
      _ = ∑ j ∈ (Finset.Ico 1 (2 ^ R)).biUnion (fun m => Finset.Ico (2 ^ m - 2) (2 ^ (m + 1) - 2)),
            (1 : ℝ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := (Finset.sum_biUnion hdisj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
          div_nonneg zero_le_one (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + 2))))
  have hsum_r : ((R - 1 : ℕ) : ℝ) / 4 ≤ ∑ m ∈ Finset.Ico 1 (2 ^ R), (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
    have hdisj2 : Set.PairwiseDisjoint (Finset.Ico 1 R : Set ℕ) (fun r => Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1)) := by
      intro r₁ h1 r₂ h2 hne
      simp only [Finset.mem_coe, Finset.mem_Ico] at h1 h2
      refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
      simp only [Finset.mem_Ico] at hm1 hm2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ (r₁ + 1) ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by norm_num) hlt; omega
      · have hle : 2 ^ (r₂ + 1) ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by norm_num) hgt; omega
    have hsub2 : (Finset.Ico 1 R).biUnion (fun r => Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1)) ⊆ Finset.Ico 1 (2 ^ R) := fun m hm => by
      obtain ⟨r, hr, hmI⟩ := Finset.mem_biUnion.mp hm
      have hrI := Finset.mem_Ico.mp hr
      have h2r : 2 ≤ 2 ^ r := by calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hrI.1
      have hpow : 2 ^ (r + 1) ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hrI.2
      have hm_in := Finset.mem_Ico.mp hmI
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    calc ((R - 1 : ℕ) : ℝ) / 4
        = ∑ _r ∈ Finset.Ico 1 R, (1 / 4 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1),
            (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
            have h2r : 2 ≤ 2 ^ r := by calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
            have hcard : (Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1)).card = 2 ^ r := by
              rw [Nat.card_Ico, pow_succ]; omega
            calc (1 / 4 : ℝ)
                = ((2 ^ r : ℕ) : ℝ) * (1 / (2 * ((2 ^ (r + 1) : ℕ) : ℝ))) := by
                    push_cast; rw [pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0)]; ring
              _ = ∑ _m ∈ Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1), (1 : ℝ) / (2 * ((2 ^ (r + 1) : ℕ) : ℝ)) := by
                    rw [Finset.sum_const, hcard, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum fun m hm =>
                    one_div_le_one_div_of_le (by positivity)
                      (mul_le_mul_of_nonneg_left (by exact_mod_cast (by have := (Finset.mem_Ico.mp hm).2; omega : m + 1 ≤ 2 ^ (r + 1))) (by norm_num))
      _ = ∑ m ∈ (Finset.Ico 1 R).biUnion (fun r => Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1)),
            (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := (Finset.sum_biUnion hdisj2).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity
  linarith

/-- Growth bound `log (taoHSeq H₀ δ_I j) ≤ B * (j + 2) * log (j + 2)` where `B = 8 * log (32 / δ_I + 2) + 32 + 2 * log H₀`. -/
lemma log_taoHSeq_le {H₀ : ℕ} {δ_I : ℝ} (hH₀ : 16 ≤ H₀) (hδI : 0 < δ_I) (j : ℕ) :
    Real.log (taoHSeq H₀ δ_I j : ℝ) ≤
      (8 * Real.log (32 / δ_I + 2) + 32 + 2 * Real.log (H₀ : ℝ)) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) := by
  set B : ℝ := 8 * Real.log (32 / δ_I + 2) + 32 + 2 * Real.log (H₀ : ℝ)
  have hlogH₀ : 1 ≤ Real.log (H₀ : ℝ) := by
    have h1 : Real.log 4 ≤ Real.log (H₀ : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ H₀))
    have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_gt_d9]
  have hlog32 : 0 ≤ Real.log (32 / δ_I + 2) := Real.log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 32) hδI])
  have hB_ge : 32 ≤ B := by dsimp only [B]; linarith
  have hlogB : Real.log B ≤ B / 4 := by
    have h1 : Real.log (B / 16) ≤ B / 16 := by
      have := Real.log_le_log (by linarith) (show B / 16 ≤ Real.exp (B / 16) by linarith [Real.add_one_le_exp (B / 16)])
      rwa [Real.log_exp] at this
    have h16 : Real.log 16 ≤ 4 := by
      have h4 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    have hsplit : Real.log B = Real.log 16 + Real.log (B / 16) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
    linarith
  induction j with
  | zero =>
    unfold taoHSeq
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    have hB_geH : Real.log (H₀ : ℝ) ≤ B := by dsimp only [B]; linarith
    calc Real.log (H₀ : ℝ) = Real.log (H₀ : ℝ) * 1 := (mul_one _).symm
      _ ≤ B * (2 * Real.log 2) := mul_le_mul hB_geH h2log2 (by norm_num) (by linarith)
      _ = B * ((0 + 2 : ℕ) : ℝ) * Real.log ((0 + 2 : ℕ) : ℝ) := by push_cast; ring
  | succ k ih =>
    set Hk : ℕ := taoHSeq H₀ δ_I k
    have hHk_ge : 16 ≤ Hk := hH₀.trans (taoHSeq_ge H₀ δ_I k)
    have hHk_pos : (0 : ℝ) < (Hk : ℝ) := by exact_mod_cast (by omega : 0 < Hk)
    have hlogHk_ge1 : 1 ≤ Real.log (Hk : ℝ) := by
      have h1 : Real.log (H₀ : ℝ) ≤ Real.log (Hk : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast (taoHSeq_ge H₀ δ_I k))
      linarith
    have hstep_eq : (taoHSeq H₀ δ_I (k + 1) : ℝ) =
        ((⌈16 * Real.log (Hk : ℝ) / δ_I⌉₊ + 1 : ℕ) : ℝ) * (Hk : ℝ) := by
      unfold taoHSeq; push_cast; rfl
    have hk_le : ((⌈16 * Real.log (Hk : ℝ) / δ_I⌉₊ + 1 : ℕ) : ℝ) ≤ (32 / δ_I + 2) * Real.log (Hk : ℝ) := by
      have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 16 * Real.log (Hk : ℝ) / δ_I by positivity)).le
      have h2 : 16 * Real.log (Hk : ℝ) / δ_I = (16 / δ_I) * Real.log (Hk : ℝ) := by ring
      have h32 : 32 / δ_I = 2 * (16 / δ_I) := by ring
      have h16_pos : 0 < 16 / δ_I := by positivity
      push_cast; nlinarith only [hlogHk_ge1, h1, h2, h32, h16_pos]
    have hlog_step : Real.log (taoHSeq H₀ δ_I (k + 1) : ℝ) ≤
        Real.log (Hk : ℝ) + Real.log (32 / δ_I + 2) + Real.log (Real.log (Hk : ℝ)) := by
      rw [hstep_eq, Real.log_mul (by positivity) hHk_pos.ne']
      have h1 : Real.log ((⌈16 * Real.log (Hk : ℝ) / δ_I⌉₊ + 1 : ℕ) : ℝ) ≤
          Real.log ((32 / δ_I + 2) * Real.log (Hk : ℝ)) := Real.log_le_log (by positivity) hk_le
      rw [Real.log_mul (by positivity) (by linarith)] at h1; linarith
    have hloglog : Real.log (Real.log (Hk : ℝ)) ≤ Real.log B + 2 * Real.log ((k + 2 : ℕ) : ℝ) := by
      have h1 : Real.log (Hk : ℝ) ≤ B * ((k + 2 : ℕ) : ℝ) ^ 2 := by
        have hlt : Real.log ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
          have := Real.log_le_log (by positivity) (show ((k + 2 : ℕ) : ℝ) ≤ Real.exp ((k + 2 : ℕ) : ℝ) by linarith [Real.add_one_le_exp ((k + 2 : ℕ) : ℝ)])
          rwa [Real.log_exp] at this
        calc Real.log (Hk : ℝ) ≤ B * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) := ih
          _ ≤ B * ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hlt (by positivity)
          _ = B * ((k + 2 : ℕ) : ℝ) ^ 2 := by ring
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h2; simpa using h2
    have hlogk2_ge : (1 / 2 : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) := by
      have h1 : Real.log 2 ≤ Real.log ((k + 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k + 2))
      linarith [Real.log_two_gt_d9]
    have hlogk_mono : Real.log ((k + 2 : ℕ) : ℝ) ≤ Real.log ((k + 1 + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ k + 1 + 2))
    have hB_inc : Real.log (32 / δ_I + 2) + Real.log B + 2 * Real.log ((k + 2 : ℕ) : ℝ) ≤
        B * Real.log ((k + 2 : ℕ) : ℝ) := by
      have h1 : Real.log (32 / δ_I + 2) ≤ B / 8 := by dsimp only [B]; linarith
      nlinarith
    have hstep_sum : B * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) + B * Real.log ((k + 2 : ℕ) : ℝ) =
        B * ((k + 1 + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    have hfinal : B * ((k + 1 + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) ≤
        B * ((k + 1 + 2 : ℕ) : ℝ) * Real.log ((k + 1 + 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlogk_mono (by positivity)
    linarith

/-- **Tao15 Lemma 3.2 (Zero-Triple-Log Entropy Decrement, `tao15_lemma32_entropy_decrement`):**
Given `H₀ ≥ 16`, `δ_I > 0`, and any scale sequence `δ : ℕ → ℝ` with `0 < δ j ≤ 1 / 2`,
let `B = 8 * log (32 / δ_I + 2) + 32 + 2 * log H₀`, `R = ⌈16 * B / δ_I⌉₊ + 2`, `J = 2 ^ (2 ^ R)`.
For any `ω ≥ 4` and any `X` large enough so all `j < J` satisfy the tiny shift-error bound,
there exists `j < J` such that `finMutualInfo (logRange X ω) (logPMF X ω) ... (muBlock (H_j)) (modProd (δ j) (H_j)) ≤ δ_I * H_j / log H_j`. -/
theorem tao15_lemma32_entropy_decrement {H₀ : ℕ} {δ_I : ℝ} (hH₀ : 16 ≤ H₀) (hδI : 0 < δ_I)
    (δ : ℕ → ℝ) (hδ_pos : ∀ j, 0 < δ j) (hδ_le : ∀ j, δ j ≤ 1 / 2) :
    let B := 8 * Real.log (32 / δ_I + 2) + 32 + 2 * Real.log (H₀ : ℝ)
    let R := ⌈16 * B / δ_I⌉₊ + 2
    let J := 2 ^ (2 ^ R)
    ∀ {X ω : ℝ}, 4 ≤ ω → 16 * ω ≤ X →
      (∀ j < J,
        let Hj := taoHSeq H₀ δ_I j
        let kj := ⌈16 * Real.log (Hj : ℝ) / δ_I⌉₊ + 1
        16 * ((3 : ℝ) ^ Hj + 1) * ((primeProd (δ j) Hj : ℝ) + 1) *
          Real.sqrt (((kj * Hj : ℕ) : ℝ) / (X / ω)) / (Hj : ℝ) ≤ δ_I / (4 * Real.log (Hj : ℝ))) →
      ∃ j < J,
        let Hj := taoHSeq H₀ δ_I j
        finMutualInfo (logRange X ω) (logPMF X ω) Finset.univ (Finset.range (primeProd (δ j) Hj))
          (muBlock Hj) (modProd (δ j) Hj) ≤ δ_I * (Hj : ℝ) / Real.log (Hj : ℝ) := by
  intro B R J X ω hω hX herr
  have hpmf := logPMF_isFinPMF hω hX
  have hlogH₀ : 1 ≤ Real.log (H₀ : ℝ) := by
    have h1 : Real.log 4 ≤ Real.log (H₀ : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ H₀))
    have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_gt_d9]
  have hB_pos : 0 < B := by
    dsimp only [B]
    have : 0 ≤ Real.log (32 / δ_I + 2) := Real.log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 32) hδI])
    linarith
  by_contra hnone; push Not at hnone
  let fH : ℕ → ℝ := fun j =>
    finEntropy Finset.univ (pushPMF (logRange X ω) (logPMF X ω) (muBlock (taoHSeq H₀ δ_I j))) /
      (taoHSeq H₀ δ_I j : ℝ)
  have htele : ∀ m ≤ J, fH m + (δ_I / 2) * ∑ j ∈ Finset.range m, (1 : ℝ) / Real.log (taoHSeq H₀ δ_I j : ℝ) ≤ fH 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      have hkJ : k < J := by omega
      have hIH := ih (by omega)
      set Hk : ℕ := taoHSeq H₀ δ_I k
      set kk : ℕ := ⌈16 * Real.log (Hk : ℝ) / δ_I⌉₊ + 1
      have hHk_ge : 16 ≤ Hk := hH₀.trans (taoHSeq_ge H₀ δ_I k)
      have hHk_pos : (0 : ℝ) < (Hk : ℝ) := by exact_mod_cast (by omega : 0 < Hk)
      have hlogHk_pos : 0 < Real.log (Hk : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Hk))
      have hstep := entropy_block_mul_step hω hX (H := Hk) (k := kk) (by omega) (by omega) (hδ_pos k) (hδ_le k)
      have hMI_gt : δ_I * (Hk : ℝ) / Real.log (Hk : ℝ) <
          finMutualInfo (logRange X ω) (logPMF X ω) Finset.univ (Finset.range (primeProd (δ k) Hk))
            (muBlock Hk) (modProd (δ k) Hk) := by
        have h := hnone k hkJ; dsimp only at h; exact not_le.mp h
      have hMI_div : δ_I / Real.log (Hk : ℝ) <
          finMutualInfo (logRange X ω) (logPMF X ω) Finset.univ (Finset.range (primeProd (δ k) Hk))
            (muBlock Hk) (modProd (δ k) Hk) / (Hk : ℝ) := by
        rw [lt_div_iff₀ hHk_pos]
        calc δ_I / Real.log (Hk : ℝ) * (Hk : ℝ) = δ_I * (Hk : ℝ) / Real.log (Hk : ℝ) := by ring
          _ < _ := hMI_gt
      have h4k : 4 / (kk : ℝ) ≤ δ_I / (4 * Real.log (Hk : ℝ)) := by
        have hkk_ge : 16 * Real.log (Hk : ℝ) / δ_I ≤ (kk : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)
        have hkk_pos : (0 : ℝ) < (kk : ℝ) := by exact_mod_cast (by omega : 0 < kk)
        rw [div_le_div_iff₀ hkk_pos (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hkk_ge hδI.le
        have hcancel : δ_I * (16 * Real.log (Hk : ℝ) / δ_I) = 16 * Real.log (Hk : ℝ) := by
          field_simp [hδI.ne']
        linarith
      have herr_k := herr k hkJ
      have hfH_succ : fH (k + 1) =
          finEntropy Finset.univ (pushPMF (logRange X ω) (logPMF X ω) (muBlock (kk * Hk))) / ((kk * Hk : ℕ) : ℝ) := rfl
      rw [Finset.sum_range_succ, mul_add]
      have hstep_dec : fH (k + 1) + (δ_I / 2) * (1 / Real.log (Hk : ℝ)) ≤ fH k := by
        rw [hfH_succ]
        change _ ≤ finEntropy Finset.univ (pushPMF (logRange X ω) (logPMF X ω) (muBlock Hk)) / (Hk : ℝ)
        have hdiv_eq : (δ_I / 2) * (1 / Real.log (Hk : ℝ)) = δ_I / (2 * Real.log (Hk : ℝ)) := by ring
        have hq : δ_I / Real.log (Hk : ℝ) - δ_I / (4 * Real.log (Hk : ℝ)) - δ_I / (4 * Real.log (Hk : ℝ)) =
            δ_I / (2 * Real.log (Hk : ℝ)) := by ring
        linarith
      linarith
  have htot := htele J le_rfl
  have hfH0_le : fH 0 ≤ 2 := by
    dsimp only [fH, taoHSeq]
    have hH0_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
    have h1 := finEntropy_le_log_card (hpmf.push (f := muBlock H₀) (fun _ _ => Finset.mem_univ _))
      ⟨muBlock H₀ 0, Finset.mem_univ _⟩
    have hcard0 : ((Finset.univ : Finset (Fin H₀ → Fin 3)).card : ℝ) = (3 : ℝ) ^ H₀ := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
    rw [hcard0, Real.log_pow] at h1
    have hlog3 : Real.log 3 ≤ 2 := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have h1' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
    rw [div_le_iff₀ hH0_pos]
    exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hlog3 hH0_pos.le)
  have hfHJ_nn : 0 ≤ fH J :=
    div_nonneg (finEntropy_nonneg (hpmf.push (fun _ _ => Finset.mem_univ _))) (Nat.cast_nonneg _)
  have hsum_ge : ((R - 1 : ℕ) : ℝ) / (4 * B) ≤ ∑ j ∈ Finset.range J, (1 : ℝ) / Real.log (taoHSeq H₀ δ_I j : ℝ) := by
    have hdiv_ge := sum_inv_nlogn_ge R (by omega)
    calc ((R - 1 : ℕ) : ℝ) / (4 * B) = (1 / B) * (((R - 1 : ℕ) : ℝ) / 4) := by ring
      _ ≤ (1 / B) * ∑ j ∈ Finset.range J, (1 : ℝ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
      _ = ∑ j ∈ Finset.range J, (1 : ℝ) / (B * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.range J, (1 : ℝ) / Real.log (taoHSeq H₀ δ_I j : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hlog_pos : 0 < Real.log (taoHSeq H₀ δ_I j : ℝ) :=
            Real.log_pos (by exact_mod_cast (by have := taoHSeq_ge H₀ δ_I j; omega : 1 < taoHSeq H₀ δ_I j))
          exact one_div_le_one_div_of_le hlog_pos (log_taoHSeq_le hH₀ hδI j)
  have hR_ge : 16 * B / δ_I + 1 ≤ ((R - 1 : ℕ) : ℝ) := by
    dsimp only [R]
    have heq : (⌈16 * B / δ_I⌉₊ + 2) - 1 = ⌈16 * B / δ_I⌉₊ + 1 := by omega
    rw [heq]; push_cast; linarith [Nat.le_ceil (16 * B / δ_I)]
  have hcontra : 2 < (δ_I / 2) * ∑ j ∈ Finset.range J, (1 : ℝ) / Real.log (taoHSeq H₀ δ_I j : ℝ) := by
    have h1 : (δ_I / 2) * ((16 * B / δ_I + 1) / (4 * B)) ≤
        (δ_I / 2) * ∑ j ∈ Finset.range J, (1 : ℝ) / Real.log (taoHSeq H₀ δ_I j : ℝ) :=
      mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hR_ge (by positivity)).trans hsum_ge) (by positivity)
    have h2 : (δ_I / 2) * ((16 * B / δ_I + 1) / (4 * B)) = 2 + δ_I / (8 * B) := by
      field_simp [hδI.ne', hB_pos.ne']; ring
    have h3 : 0 < δ_I / (8 * B) := by positivity
    linarith
  linarith

/-- Non-vacuity witness for `T3D_EntropyDecrementPart3b`. -/
example : 16 ≤ taoHSeq 16 1 3 :=
  taoHSeq_ge 16 1 3

end HardGapBarrier1.ShellLowerBound
