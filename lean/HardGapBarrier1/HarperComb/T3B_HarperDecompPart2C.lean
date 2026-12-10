/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart2B

/-!
# Track 3B — Unweighted Functional Constructor `HarperMeasureModel.ofUnweighted` (`T3B_HarperDecompPart2C`)

Derives all 4 weighted Harper moment fields (`eval_exp_poly`, `eval_exp_sq_poly`,
`eval_exp_bad_poly`, `eval_exp_bad_sq_poly`) from a single `2k`-recursion unweighted moment bound,
unifying the continuous `L²` integral and the discrete RH zero-sum models.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

lemma sqShell_diag_hom_le {k C_sl C_maj T₀ α : ℝ}
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (ℓ m r : ℕ) :
    dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ r)
        (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) r (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α)) ≤
      (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ r := by
  have hPsq : ∀ p ∈ sqShell (harperCutoff T₀ ℓ) m, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hXsq : ∀ q, isSmoothOn (sqShell (harperCutoff T₀ ℓ) m) q → q.primeFactorsList.length ≤ r →
      q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r := fun q hsm hlen_q => by
    have hbd : ∀ p ∈ sqShell (harperCutoff T₀ ℓ) m, p ≤ 2 ^ (m + 1) := fun p hp =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _)
    have hq := smooth_len_le_pow hbd (Nat.one_le_pow _ _ (by norm_num)) hsm hlen_q
    calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = (2 ^ (2 * (m + 1))) ^ r := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hsq_le := sqShell_diag_le (hL.hcutoff_ge2 ℓ) hα0 m
  simp_rw [Nat.cast_pow] at hsq_le
  exact (dirichletPolyDiag_sqHom_le hPsq r _ _ hXsq).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
      hsq_le _) (by positivity))

lemma badBlock_diag_hom_le {k C_sl C_maj T₀ α : ℝ}
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) {j ℓ_bad : ℕ}
    (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ_bad) (m : ℕ) :
    dirichletPolyDiag (⌊harperCutoff T₀ j⌋₊ ^ m)
        (blockHomCoeff (harperBlock T₀ j) m (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)) ≤
      (Nat.factorial m : ℝ) * (10 : ℝ) ^ m := by
  have hXhom : ∀ n, isSmoothOn (harperBlock T₀ j) n → n.primeFactorsList.length ≤ m →
      n ≤ ⌊harperCutoff T₀ j⌋₊ ^ m := fun n hsm hlen_n => by
    have hbd : ∀ p ∈ harperBlock T₀ j, p ≤ ⌊harperCutoff T₀ j⌋₊ := fun p hp => by
      cases j with | zero => omega | succ j' => exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have h1 : 1 ≤ ⌊harperCutoff T₀ j⌋₊ := Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 j])
    exact smooth_len_le_pow hbd h1 hsm hlen_n
  exact (dirichletPolyDiag_blockHom_le (harperBlock_prime T₀ j) m _ _ hXhom).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
      (harper_block_diag_single_le hL.hT_ee1 hL.hx0_e8 hα0 hj1 hjℓ) _) (by positivity))

lemma nat_mul_ge2 {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) : 2 ≤ a * b := by nlinarith
lemma nat_mul3_ge2 {a b c : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) : 2 ≤ a * b * c :=
  nat_mul_ge2 (nat_mul_ge2 ha hb) hc
lemma nat_cast_mul3 (a b c : ℕ) : ((a * b * c : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) * (c : ℝ) := by
  push_cast; ring

/-- Construct a `HarperMeasureModel` from a single unweighted functional (`eval = eval_unw`,
`W = W_unw`) obeying the `2k`-Harper prime-power recursion bound (covers continuous & discrete!). -/
def HarperMeasureModel.ofUnweighted {k C_sl C_maj T₀ : ℝ}
    (hk : 0 < k) (hL : HarperLargeT k C_sl C_maj T₀)
    (eval : (ℝ → ℝ) → ℝ) (W C_mom : ℝ) (hW : 0 < W) (hC : 0 < C_mom)
    (h_nonneg : ∀ f : ℝ → ℝ, Continuous f → (∀ t, 0 ≤ f t) → 0 ≤ eval f)
    (h_mono : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → (∀ t, f t ≤ g t) → eval f ≤ eval g)
    (h_add : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → eval (fun t => f t + g t) ≤ eval f + eval g)
    (h_smul : ∀ (c : ℝ) (f : ℝ → ℝ), 0 ≤ c → Continuous f → eval (fun t => c * f t) ≤ c * eval f)
    (h_cs : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → (∀ t, 0 ≤ f t) → (∀ t, 0 ≤ g t) →
      eval (fun t => f t * g t) ≤ Real.sqrt (eval (fun t => (f t) ^ 2)) * Real.sqrt (eval (fun t => (g t) ^ 2)))
    (h_poly : ∀ (X : ℕ) (a : ℕ → ℂ), 2 ≤ X → (X : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) →
      (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) → a n = 0) →
      (∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
        ‖a (p ^ r * n)‖ ≤ (2 * k) ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
      eval (fun t => ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C_mom * W * dirichletPolyDiag X a) :
    HarperMeasureModel k C_sl T₀ where
  eval := eval
  eval_unw := eval
  W := W
  hW_pos := hW
  W_unw := W
  hW_unw_pos := hW
  hW_le := le_rfl
  C_mom := C_mom
  hC_mom_pos := hC
  eval_nonneg := h_nonneg
  eval_unw_nonneg := h_nonneg
  eval_mono := h_mono
  eval_add := h_add
  eval_smul := h_smul
  eval_le_log_unw := fun f hf hfn => by
    have hlog1 : 1 ≤ Real.log T₀ := by
      have : Real.exp 1 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hL.hT_ee1.le
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
    have h0 := h_nonneg f hf hfn
    nlinarith
  eval_unw_cs := h_cs
  eval_unw_poly := h_poly
  eval_exp_poly := fun α hα0 hα_half ℓ hℓ => by
    have hT := hL.hT_ee1
    have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
    have hXlen : (harperExpTotalLen k T₀ ℓ : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) :=
      (harper_multiExpLen_le hk hT hL.hbm_ll hℓ).trans (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
    have h1 := h_poly (harperExpTotalLen k T₀ ℓ) (harperExpCoeff k T₀ α ℓ)
      (harperExpTotalLen_ge2 hL k ℓ) hXlen
      (harper_subblock_multiExp_smooth_T hk hL hℓ fun _ => Subset.rfl)
      (harper_subblock_multiExp_rec hL hα0 hk.le (by linarith) ℓ fun _ => Subset.rfl)
    have hdiag := harper_subblock_multiExp_diag_le hk hL hα0 hα_half hℓ (k' := k) fun _ => Subset.rfl
    exact h1.trans (mul_le_mul_of_nonneg_left hdiag (by positivity))
  eval_exp_sq_poly := fun α hα0 hα_half ℓ hℓ m hm_lo hm_hi => by
    have hT := hL.hT_ee1
    have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
    have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
    have hm_split : m ≤ sqSplitIdx T₀ := hm_hi.trans (min_le_left _ _)
    have hm8 : 8 ≤ m := le_trans (le_max_left _ _) hm_lo
    let X₁ := harperExpTotalLen k T₀ ℓ
    let X₂ := (2 ^ (2 * (m + 1))) ^ sqSmallR m
    have hX12 : 2 ≤ X₁ * X₂ := nat_mul_ge2 (harperExpTotalLen_ge2 hL k ℓ)
      (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num)))
    have hlen : ((X₁ * X₂ : ℕ) : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) := by
      rw [Nat.cast_mul]
      calc (X₁ : ℝ) * (X₂ : ℝ)
          ≤ T₀ ^ (1 / 100 : ℝ) * T₀ ^ (1 / 25 : ℝ) :=
            mul_le_mul (harper_multiExpLen_le hk hT hL.hbm_ll hℓ)
              (sqSmallLen_le hT hL.hll3_logT hm8 (pow_two_le_ll_sq_of_le_split hL hm_split))
              (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
        _ = T₀ ^ ((1 / 100 : ℝ) + 1 / 25) := (Real.rpow_add hT_pos _ _).symm
        _ ≤ T₀ ^ (3 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    have hBsub : ∀ i, harperBlockAbove T₀ (2 ^ (m + 1)) i ⊆ harperBlock T₀ i := fun _ => Finset.filter_subset _ _
    have hdj := harperBlockAbove_disjoint_sqShell T₀ (harperCutoff T₀ ℓ) ℓ m
    have hsm1 : ∀ n, ¬isSmoothOn ((Finset.range (ℓ + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1)))) n →
        harperExpAboveCoeff k T₀ α ℓ m n = 0 :=
      multiExpCoeff_smooth (harperBlockAbove T₀ (2 ^ (m + 1))) k (harperR k T₀)
        (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1)
    have hsm2 := sqHomCoeff_smooth (sqShell (harperCutoff T₀ ℓ) m) (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α)
    have hsmT : ∀ n, (∃ p, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) →
        dirichletConv (harperExpAboveCoeff k T₀ α ℓ m)
          (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α)) n = 0 := by
      rintro n ⟨p, hp, hpn, hpT⟩
      refine dirichletConv_smooth hsm1 hsm2 n fun hsm => ?_
      have hp_u := hsm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := hsm.1; omega⟩)
      rcases Finset.mem_union.mp hp_u with h1 | h2
      · obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp h1
        have hp_in : p ∈ (Finset.range (ℓ + 1)).biUnion (harperBlock T₀) :=
          Finset.mem_biUnion.mpr ⟨i, hi, hBsub i hpi⟩
        rw [harperBlock_biUnion_eq hT ℓ] at hp_in
        have hple : (p : ℝ) ≤ harperCutoff T₀ ℓ :=
          (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_in).1).2 : (p : ℝ) ≤ _).trans
            (Nat.floor_le (by linarith [hL.hcutoff_ge2 ℓ]))
        linarith [hL.hcutoff_le_T hk hℓ]
      · have hp_sq : p ≤ ⌊Real.sqrt (harperCutoff T₀ ℓ)⌋₊ :=
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).2.trans (min_le_right _ _)
        have hx2 := hL.hcutoff_ge2 ℓ
        have hsqrt_le : Real.sqrt (harperCutoff T₀ ℓ) ≤ harperCutoff T₀ ℓ := by
          have : (1 : ℝ) ≤ Real.sqrt (harperCutoff T₀ ℓ) := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ harperCutoff T₀ ℓ)]
        have hp_le : (p : ℝ) ≤ harperCutoff T₀ ℓ :=
          ((by exact_mod_cast hp_sq : (p : ℝ) ≤ _).trans (Nat.floor_le (Real.sqrt_nonneg _))).trans hsqrt_le
        linarith [hL.hcutoff_le_T hk hℓ]
    have hrec := dirichletConv_prime_pow_rec hdj (by positivity : 0 ≤ 2 * k) hsm1 hsm2
      (harper_subblock_multiExp_rec hL hα0 hk.le (by linarith) ℓ hBsub)
      (fun p r n hp hr hn han => by rw [sqHomCoeff_prime_pow_zero p r n hp hr hn han, norm_zero]; positivity)
    have h1 := h_poly (X₁ * X₂) _ hX12 hlen hsmT hrec
    have htr1 : ∀ n, X₁ < n → harperExpAboveCoeff k T₀ α ℓ m n = 0 :=
      harper_subblock_multiExp_trunc hL k α ℓ hBsub
    have htr2 := harper_sqShell_trunc (harperCutoff T₀ ℓ) m (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α)
    have hdiag_eq := dirichletPolyDiag_dirichletConv hdj (le_rfl : X₁ * X₂ ≤ X₁ * X₂) hsm1 hsm2 htr1 htr2
    have hd1 : dirichletPolyDiag X₁ (harperExpAboveCoeff k T₀ α ℓ m) ≤
        Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) :=
      harper_subblock_multiExp_diag_le hk hL hα0 hα_half hℓ (k' := k) hBsub
    have hd2 := sqShell_diag_hom_le hL hα0 ℓ m (sqSmallR m)
    calc eval _ ≤ C_mom * W * dirichletPolyDiag (X₁ * X₂) _ := h1
      _ = C_mom * W * (dirichletPolyDiag X₁ _ * dirichletPolyDiag X₂ _) := by rw [hdiag_eq]
      _ ≤ C_mom * W * (Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
            ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hd1 hd2 (dirichletPolyDiag_nonneg _ _) (Real.exp_pos _).le)
            (by positivity)
      _ = _ := by ring
  eval_exp_bad_poly := fun α hα0 hα_half j ℓ_bad hj1 hjℓ hℓ_bad => by
    have hT := hL.hT_ee1
    have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
    have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
    have hj_lt : j < harperI (harperBetaMax k C_sl) T₀ := lt_of_le_of_lt hjℓ hℓ_bad
    have hjm1_lt : j - 1 < harperI (harperBetaMax k C_sl) T₀ := lt_of_le_of_lt (Nat.sub_le j 1) hj_lt
    let X₁ := harperExpTotalLen k T₀ (j - 1)
    let X₂ := ⌊harperCutoff T₀ j⌋₊ ^ harperM T₀ j
    have hX12 : 2 ≤ X₁ * X₂ := nat_mul_ge2 (harperExpTotalLen_ge2 hL k (j - 1))
      (Nat.one_le_pow _ _ (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 j])))
    have hlen : ((X₁ * X₂ : ℕ) : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) := by
      rw [Nat.cast_mul]
      calc (X₁ : ℝ) * (X₂ : ℝ)
          ≤ T₀ ^ (1 / 100 : ℝ) * T₀ ^ (1 / 20 : ℝ) :=
            mul_le_mul (harper_multiExpLen_le hk hT hL.hbm_ll hjm1_lt)
              (harper_badBlock_len_le hT j (hL.hcutoff_ge2 j))
              (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
        _ = T₀ ^ ((1 / 100 : ℝ) + 1 / 20) := (Real.rpow_add hT_pos _ _).symm
        _ ≤ T₀ ^ (3 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    have hjm1_add : j - 1 + 1 = j := by omega
    have hdj : Disjoint ((Finset.range (j - 1 + 1)).biUnion (harperBlock T₀)) (harperBlock T₀ j) := by
      rw [hjm1_add]; exact harper_prev_disjoint_block hL hj1
    have hsm1 : ∀ n, ¬isSmoothOn ((Finset.range (j - 1 + 1)).biUnion (harperBlock T₀)) n →
        harperExpCoeff k T₀ α (j - 1) n = 0 :=
      multiExpCoeff_smooth (harperBlock T₀) k (harperR k T₀) (ccPrimeCoeff (harperCutoff T₀ (j - 1)) α) (j - 1 + 1)
    have hsm2 := blockHomCoeff_smooth (harperBlock T₀ j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)
    have hsmT : ∀ n, (∃ p, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) →
        dirichletConv (harperExpCoeff k T₀ α (j - 1))
          (blockHomCoeff (harperBlock T₀ j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)) n = 0 := by
      rintro n ⟨p, hp, hpn, hpT⟩
      refine dirichletConv_smooth hsm1 hsm2 n fun hsm => ?_
      have hp_u := hsm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := hsm.1; omega⟩)
      have hp_in : p ∈ (Finset.range (j + 1)).biUnion (harperBlock T₀) := by
        rcases Finset.mem_union.mp hp_u with h1 | h2
        · obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp h1
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), hpi⟩
        · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), h2⟩
      rw [harperBlock_biUnion_eq hT j] at hp_in
      have hple : (p : ℝ) ≤ harperCutoff T₀ j :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_in).1).2 : (p : ℝ) ≤ _).trans
          (Nat.floor_le (by linarith [hL.hcutoff_ge2 j]))
      linarith [hL.hcutoff_le_T hk hj_lt]
    have hrec := dirichletConv_prime_pow_rec hdj (by positivity : 0 ≤ 2 * k) hsm1 hsm2
      (harper_subblock_multiExp_rec hL hα0 hk.le (by linarith) (j - 1) fun _ => Subset.rfl)
      (fun p r n hp hr hn han => by rw [blockHomCoeff_prime_pow_zero p r n hp hr hn han, norm_zero]; positivity)
    have h1 := h_poly (X₁ * X₂) _ hX12 hlen hsmT hrec
    have htr1 : ∀ n, X₁ < n → harperExpCoeff k T₀ α (j - 1) n = 0 :=
      harper_subblock_multiExp_trunc hL k α (j - 1) fun _ => Subset.rfl
    have htr2 := harper_badBlock_trunc j (hL.hcutoff_ge2 j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)
    have hdiag_eq := dirichletPolyDiag_dirichletConv hdj (le_rfl : X₁ * X₂ ≤ X₁ * X₂) hsm1 hsm2 htr1 htr2
    have hd1 : dirichletPolyDiag X₁ (harperExpCoeff k T₀ α (j - 1)) ≤
        Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) :=
      harper_subblock_multiExp_diag_le hk hL hα0 hα_half hjm1_lt (k' := k) fun _ => Subset.rfl
    have hd2 := badBlock_diag_hom_le hL hα0 hj1 hjℓ (harperM T₀ j)
    calc eval _ ≤ C_mom * W * dirichletPolyDiag (X₁ * X₂) _ := h1
      _ = C_mom * W * (dirichletPolyDiag X₁ _ * dirichletPolyDiag X₂ _) := by rw [hdiag_eq]
      _ ≤ C_mom * W * (Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
            ((Nat.factorial (harperM T₀ j) : ℝ) * (10 : ℝ) ^ harperM T₀ j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hd1 hd2 (dirichletPolyDiag_nonneg _ _) (Real.exp_pos _).le)
            (by positivity)
      _ = _ := by ring
  eval_exp_bad_sq_poly := fun α hα0 hα_half j ℓ_bad hj1 hjℓ hℓ_bad m hm_lo hm_hi => by
    have hT := hL.hT_ee1
    have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
    have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
    have hj_lt : j < harperI (harperBetaMax k C_sl) T₀ := lt_of_le_of_lt hjℓ hℓ_bad
    have hjm1_lt : j - 1 < harperI (harperBetaMax k C_sl) T₀ := lt_of_le_of_lt (Nat.sub_le j 1) hj_lt
    have hm_split : m ≤ sqSplitIdx T₀ := hm_hi.trans (min_le_left _ _)
    have hm8 : 8 ≤ m := le_trans (le_max_left _ _) hm_lo
    let X₁ := harperExpTotalLen k T₀ (j - 1)
    let X₂ := (2 ^ (2 * (m + 1))) ^ sqSmallR m
    let X₃ := ⌊harperCutoff T₀ j⌋₊ ^ harperM T₀ j
    have hX123 : 2 ≤ X₁ * X₂ * X₃ := nat_mul3_ge2 (harperExpTotalLen_ge2 hL k (j - 1))
      (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num)))
      (Nat.one_le_pow _ _ (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 j])))
    have hlen : ((X₁ * X₂ * X₃ : ℕ) : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) := by
      rw [nat_cast_mul3]
      calc (X₁ : ℝ) * (X₂ : ℝ) * (X₃ : ℝ)
          ≤ (T₀ ^ (1 / 100 : ℝ) * T₀ ^ (1 / 25 : ℝ)) * T₀ ^ (1 / 20 : ℝ) :=
            mul_le_mul (mul_le_mul (harper_multiExpLen_le hk hT hL.hbm_ll hjm1_lt)
              (sqSmallLen_le hT hL.hll3_logT hm8 (pow_two_le_ll_sq_of_le_split hL hm_split))
              (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _))
              (harper_badBlock_len_le hT j (hL.hcutoff_ge2 j))
              (Nat.cast_nonneg _) (by positivity)
        _ = T₀ ^ (((1 / 100 : ℝ) + 1 / 25) + 1 / 20) := by
            rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
        _ ≤ T₀ ^ (3 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    have hBsub : ∀ i, harperBlockAbove T₀ (2 ^ (m + 1)) i ⊆ harperBlock T₀ i := fun _ => Finset.filter_subset _ _
    have hdj12 := harperBlockAbove_disjoint_sqShell T₀ (harperCutoff T₀ (j - 1)) (j - 1) m
    have hjm1_add : j - 1 + 1 = j := by omega
    have hdj13 : Disjoint ((Finset.range (j - 1 + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1)))) (harperBlock T₀ j) := by
      rw [hjm1_add]
      refine Disjoint.mono_left ?_ (harper_prev_disjoint_block hL hj1)
      intro p hp; obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨i, hi, hBsub i hpi⟩
    have hdj123 : Disjoint (((Finset.range (j - 1 + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1)))) ∪
        sqShell (harperCutoff T₀ (j - 1)) m) (harperBlock T₀ j) :=
      Finset.disjoint_union_left.mpr ⟨hdj13, harper_sqShell_disjoint_block hL hj1 hm_split _⟩
    have hsm1 : ∀ n, ¬isSmoothOn ((Finset.range (j - 1 + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1)))) n →
        harperExpAboveCoeff k T₀ α (j - 1) m n = 0 :=
      multiExpCoeff_smooth (harperBlockAbove T₀ (2 ^ (m + 1))) k (harperR k T₀)
        (ccPrimeCoeff (harperCutoff T₀ (j - 1)) α) (j - 1 + 1)
    have hsm2 := sqHomCoeff_smooth (sqShell (harperCutoff T₀ (j - 1)) m) (sqSmallR m)
      (ccPrimeSqCoeff (harperCutoff T₀ (j - 1)) α)
    have hsm12 := dirichletConv_smooth hsm1 hsm2
    have hsm3 := blockHomCoeff_smooth (harperBlock T₀ j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)
    have hsmT : ∀ n, (∃ p, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) →
        dirichletConv (dirichletConv (harperExpAboveCoeff k T₀ α (j - 1) m)
          (sqHomCoeff (sqShell (harperCutoff T₀ (j - 1)) m) (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ (j - 1)) α)))
          (blockHomCoeff (harperBlock T₀ j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)) n = 0 := by
      rintro n ⟨p, hp, hpn, hpT⟩
      refine dirichletConv_smooth hsm12 hsm3 n fun hsm => ?_
      have hp_u := hsm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := hsm.1; omega⟩)
      have hp_le : (p : ℝ) ≤ harperCutoff T₀ j := by
        rcases Finset.mem_union.mp hp_u with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp h1
            have hp_in : p ∈ (Finset.range (j + 1)).biUnion (harperBlock T₀) :=
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), hBsub i hpi⟩
            rw [harperBlock_biUnion_eq hT j] at hp_in
            exact (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_in).1).2 : (p : ℝ) ≤ _).trans
              (Nat.floor_le (by linarith [hL.hcutoff_ge2 j]))
          · have hp_sq : p ≤ ⌊Real.sqrt (harperCutoff T₀ (j - 1))⌋₊ :=
              (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).2.trans (min_le_right _ _)
            have hx2 := hL.hcutoff_ge2 (j - 1)
            have hsqrt_le : Real.sqrt (harperCutoff T₀ (j - 1)) ≤ harperCutoff T₀ (j - 1) := by
              have : (1 : ℝ) ≤ Real.sqrt (harperCutoff T₀ (j - 1)) := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
              nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ harperCutoff T₀ (j - 1))]
            exact (((by exact_mod_cast hp_sq : (p : ℝ) ≤ _).trans (Nat.floor_le (Real.sqrt_nonneg _))).trans
              hsqrt_le).trans (harperCutoff_mono hT (Nat.sub_le j 1))
        · have hp_in : p ∈ (Finset.range (j + 1)).biUnion (harperBlock T₀) :=
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), h3⟩
          rw [harperBlock_biUnion_eq hT j] at hp_in
          exact (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_in).1).2 : (p : ℝ) ≤ _).trans
            (Nat.floor_le (by linarith [hL.hcutoff_ge2 j]))
      linarith [hL.hcutoff_le_T hk hj_lt]
    have hrec12 := dirichletConv_prime_pow_rec hdj12 (by positivity : 0 ≤ 2 * k) hsm1 hsm2
      (harper_subblock_multiExp_rec hL hα0 hk.le (by linarith) (j - 1) hBsub)
      (fun p r n hp hr hn han => by rw [sqHomCoeff_prime_pow_zero p r n hp hr hn han, norm_zero]; positivity)
    have hrec123 := dirichletConv_prime_pow_rec hdj123 (by positivity : 0 ≤ 2 * k) hsm12 hsm3 hrec12
      (fun p r n hp hr hn han => by rw [blockHomCoeff_prime_pow_zero p r n hp hr hn han, norm_zero]; positivity)
    have h1 := h_poly (X₁ * X₂ * X₃) _ hX123 hlen hsmT hrec123
    have htr1 : ∀ n, X₁ < n → harperExpAboveCoeff k T₀ α (j - 1) m n = 0 :=
      harper_subblock_multiExp_trunc hL k α (j - 1) hBsub
    have htr2 := harper_sqShell_trunc (harperCutoff T₀ (j - 1)) m (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ (j - 1)) α)
    have htr3 := harper_badBlock_trunc j (hL.hcutoff_ge2 j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)
    have hdiag123 := dirichletPolyDiag_dirichletConv hdj123 (le_rfl : (X₁ * X₂) * X₃ ≤ (X₁ * X₂) * X₃)
      hsm12 hsm3 (dirichletConv_trunc htr1 htr2) htr3
    have hdiag12 := dirichletPolyDiag_dirichletConv hdj12 (le_rfl : X₁ * X₂ ≤ X₁ * X₂) hsm1 hsm2 htr1 htr2
    have hd1 : dirichletPolyDiag X₁ (harperExpAboveCoeff k T₀ α (j - 1) m) ≤
        Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) :=
      harper_subblock_multiExp_diag_le hk hL hα0 hα_half hjm1_lt (k' := k) hBsub
    have hd2 := sqShell_diag_hom_le hL hα0 (j - 1) m (sqSmallR m)
    have hd3 := badBlock_diag_hom_le hL hα0 hj1 hjℓ (harperM T₀ j)
    have hprod12 : dirichletPolyDiag X₁ _ * dirichletPolyDiag X₂ _ ≤
        Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
          ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m) :=
      mul_le_mul hd1 hd2 (dirichletPolyDiag_nonneg _ _) (Real.exp_pos _).le
    calc eval _ ≤ C_mom * W * dirichletPolyDiag (X₁ * X₂ * X₃) _ := h1
      _ = C_mom * W * ((dirichletPolyDiag X₁ _ * dirichletPolyDiag X₂ _) * dirichletPolyDiag X₃ _) := by
          rw [hdiag123, hdiag12]
      _ ≤ C_mom * W * ((Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
            ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) *
            ((Nat.factorial (harperM T₀ j) : ℝ) * (10 : ℝ) ^ harperM T₀ j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hprod12 hd3 (dirichletPolyDiag_nonneg _ _) (by positivity))
            (by positivity)
      _ = _ := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: zero functional `eval = 0` builds a valid `HarperMeasureModel` via `ofUnweighted`. -/
example {T₀ : ℝ} (hL : HarperLargeT 1 1 1 T₀) : HarperMeasureModel 1 1 T₀ :=
  HarperMeasureModel.ofUnweighted one_pos hL (fun _ => 0) 1 1 one_pos one_pos
    (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ => by norm_num)
    (fun _ _ _ _ => by norm_num) (fun _ _ _ _ _ _ => by positivity)
    (fun X a _ _ _ _ => by have := dirichletPolyDiag_nonneg X a; positivity)

end HardGapBarrier1.HarperComb
