/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.ShiftKernelIBP
import HardGapBarrier1.HadamardBFH.T2A_FarZeros

/-!
# Paper B2-5 Multi-Scale Bulk — Near-Window & Medium-Shell Zero-Sum Bounds (`WindowShellBounds`)

Pure-Mathlib tiling bounds on the two non-Stieltjes interior radial shells of `H_shift T b ρ₀`:
1. `near_window_sum_le`: local-`BLD(M₀)` tiling on `(γ₀ - H, γ₀ + H]` yielding `≤ M₀ π b + 4 M₀ log(1 + b)`.
2. `medium_shell_sum_le`: unit-interval tiling on `(T/2 - 1, 3T] \ (γ₀ - 1, γ₀ + 1]` via
   `Zeta23.RvM.zeta_local_zero_count` yielding `≤ C_med * (b / L_2 T)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open HardGapBarrier1.HadamardBFH

namespace MultiscaleBulk.Bulk

noncomputable section

/-- Nonnegative finite-union subadditivity for `Finset.sum`. -/
lemma finset_sum_union_le {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι} {f : ι → ℝ}
    (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

/-- Nonnegative finite-biUnion subadditivity for `Finset.sum`. -/
lemma finset_sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le fun x _ => hf x).trans (add_le_add le_rfl ih)

/-- Monotonicity of `Zeta23.Ncount` under interval inclusion `(a, b] ⊆ (c, d]`. -/
lemma Ncount_mono {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) :
    Zeta23.Ncount a b ≤ Zeta23.Ncount c d := by
  unfold Zeta23.Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite a b),
      finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite c d)]
  refine Finset.sum_le_sum_of_subset fun ρ hρ => ?_
  rw [Set.Finite.mem_toFinset] at hρ ⊢
  exact ⟨hρ.1, lt_of_le_of_lt hca hρ.2.1, le_trans hρ.2.2 hbd⟩

/-- Near-window `BLD(M₀)` tiling bound on `(γ₀ - H, γ₀ + H]`:
`∑_{γ₀ - H < γ ≤ γ₀ + H} m_ρ φ_b((γ - γ₀) / α) ≤ M₀ * π * b + 4 * M₀ * log (1 + b)`. -/
lemma near_window_sum_le {T M₀ H b : ℝ} {ρ₀ : ℂ} (hT : 1000 ≤ T) (hM₀ : 0 ≤ M₀)
    (hH : 2 * alpha0 T ≤ H) (hb : 0 ≤ b) (hbld : IsLocalBLD T M₀ H ρ₀) :
    (∑ ρ ∈ (Zeta23.zerosIn_finite (ρ₀.im - H) (ρ₀.im + H)).toFinset,
      (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - ρ₀.im) / alpha0 T)) ≤
      M₀ * Real.pi * b + 4 * M₀ * Real.log (1 + b) := by
  set α : ℝ := alpha0 T
  set γ₀ : ℝ := ρ₀.im
  have hα : 0 < α := alpha0_pos (by linarith [Real.pi_lt_four])
  set K : ℕ := ⌊H / α⌋₊
  have hH_div_ge2 : (2 : ℝ) ≤ H / α := (le_div_iff₀ hα).mpr (by linarith)
  have hK2 : 2 ≤ K := Nat.le_floor hH_div_ge2
  have hKα_le : (K : ℝ) * α ≤ H := (le_div_iff₀ hα).mp (Nat.floor_le (by linarith))
  have hH_lt : H < ((K : ℝ) + 1) * α := (div_lt_iff₀ hα).mp (Nat.lt_floor_add_one (H / α))
  have hring : ∀ (a c M : ℝ), γ₀ - H ≤ a → a + α ≤ γ₀ + H →
      (∀ ρ ∈ (Zeta23.zerosIn_finite a c).toFinset, shiftKernel b ((ρ.im - γ₀) / α) ≤ M) →
      c ≤ a + α → 0 ≤ M →
      (∑ ρ ∈ (Zeta23.zerosIn_finite a c).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α)) ≤ M₀ * M := by
    intro a c M ha1 ha2 hbd hca hM_nn
    calc ∑ ρ ∈ (Zeta23.zerosIn_finite a c).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α)
        ≤ ∑ ρ ∈ (Zeta23.zerosIn_finite a c).toFinset, (Zeta23.zeroMult ρ : ℝ) * M :=
          Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hbd ρ hρ) (Nat.cast_nonneg _)
      _ = (Zeta23.Ncount a c : ℝ) * M := by
          rw [← Finset.sum_mul, ← Nat.cast_sum]; congr 2
          unfold Zeta23.Ncount; rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite a c)]
      _ ≤ (Zeta23.Ncount a (a + α) : ℝ) * M :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Ncount_mono le_rfl hca) hM_nn
      _ ≤ M₀ * M := mul_le_mul_of_nonneg_right (hbld a ha1 ha2) hM_nn
  have hphi_le0 : ∀ u : ℝ, shiftKernel b u ≤ Real.log (1 + b) := fun u => by
    have h1 : shiftKernel b u = shiftKernel b |u| := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, shiftKernel_even]
    rw [h1, ← shiftKernel_zero hb]
    exact shiftKernel_antitoneOn hb (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg u)) (abs_nonneg u)
  let f : ℂ → ℝ := fun ρ => (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α)
  have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ => mul_nonneg (Nat.cast_nonneg _) (shiftKernel_nonneg hb _)
  let Slcap := (Zeta23.zerosIn_finite (γ₀ - H) (γ₀ - K * α)).toFinset
  let Srcap := (Zeta23.zerosIn_finite (γ₀ + K * α) (γ₀ + H)).toFinset
  let Sl : ℕ → Finset ℂ := fun k => (Zeta23.zerosIn_finite (γ₀ - (k + 1 : ℝ) * α) (γ₀ - (k : ℝ) * α)).toFinset
  let Sr : ℕ → Finset ℂ := fun k => (Zeta23.zerosIn_finite (γ₀ + (k : ℝ) * α) (γ₀ + (k + 1 : ℝ) * α)).toFinset
  have hcover : (Zeta23.zerosIn_finite (γ₀ - H) (γ₀ + H)).toFinset ⊆
      Slcap ∪ Srcap ∪ (Finset.range K).biUnion Sl ∪ (Finset.range K).biUnion Sr := by
    intro ρ hρ
    have hm := (Zeta23.zerosIn_finite (γ₀ - H) (γ₀ + H)).mem_toFinset.mp hρ
    by_cases hle : ρ.im ≤ γ₀ - K * α
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        ((Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, hm.2.1, hle⟩)))
    · by_cases hgt : γ₀ + K * α < ρ.im
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          ((Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, hgt, hm.2.2⟩)))
      · push Not at hle hgt
        by_cases hmid : ρ.im ≤ γ₀
        · set k : ℕ := ⌊(γ₀ - ρ.im) / α⌋₊
          have hk_lt : k < K := (Nat.floor_lt (div_nonneg (by linarith) hα.le)).mpr ((div_lt_iff₀ hα).mpr (by linarith))
          have hmem_k : ρ ∈ Sl k := by
            refine (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, ?_, ?_⟩
            · have := (div_lt_iff₀ hα).mp (Nat.lt_floor_add_one ((γ₀ - ρ.im) / α))
              linarith
            · have := (le_div_iff₀ hα).mp (Nat.floor_le (a := (γ₀ - ρ.im) / α) (div_nonneg (by linarith) hα.le))
              linarith
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, hmem_k⟩))
        · push Not at hmid
          set x : ℝ := (ρ.im - γ₀) / α
          have hx_pos : 0 < x := div_pos (by linarith) hα
          have hx_le : x ≤ K := (div_le_iff₀ hα).mpr (by linarith)
          set m : ℕ := ⌈x⌉₊
          have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
          have hm_le : m ≤ K := Nat.ceil_le.mpr hx_le
          set k : ℕ := m - 1
          have hk_lt : k < K := by omega
          have hk1 : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
          have hk_lt_x : (k : ℝ) < x := by
            by_contra hge; push Not at hge
            have hcm : m ≤ k := Nat.ceil_le.mpr hge
            omega
          have hx_le_k1 : x ≤ (k : ℝ) + 1 := by rw [hk1]; exact Nat.le_ceil x
          have hmem_k : ρ ∈ Sr k := by
            refine (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, ?_, ?_⟩
            · linarith [(lt_div_iff₀ hα).mp hk_lt_x]
            · linarith [(div_le_iff₀ hα).mp hx_le_k1]
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, hmem_k⟩)
  have hsum_le : ∑ ρ ∈ (Zeta23.zerosIn_finite (γ₀ - H) (γ₀ + H)).toFinset, f ρ ≤
      (∑ ρ ∈ Slcap, f ρ) + (∑ ρ ∈ Srcap, f ρ) +
      (∑ k ∈ Finset.range K, ∑ ρ ∈ Sl k, f ρ) + (∑ k ∈ Finset.range K, ∑ ρ ∈ Sr k, f ρ) := by
    calc ∑ ρ ∈ (Zeta23.zerosIn_finite (γ₀ - H) (γ₀ + H)).toFinset, f ρ
        ≤ ∑ ρ ∈ Slcap ∪ Srcap ∪ (Finset.range K).biUnion Sl ∪ (Finset.range K).biUnion Sr, f ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun ρ _ _ => hf_nn ρ)
      _ ≤ (∑ ρ ∈ Slcap ∪ Srcap ∪ (Finset.range K).biUnion Sl, f ρ) +
          ∑ ρ ∈ (Finset.range K).biUnion Sr, f ρ := finset_sum_union_le (fun ρ _ => hf_nn ρ)
      _ ≤ (∑ ρ ∈ Slcap ∪ Srcap, f ρ) + (∑ ρ ∈ (Finset.range K).biUnion Sl, f ρ) +
          ∑ ρ ∈ (Finset.range K).biUnion Sr, f ρ := by
            linarith [finset_sum_union_le (s₁ := Slcap ∪ Srcap) (s₂ := (Finset.range K).biUnion Sl)
              (fun ρ _ => hf_nn ρ)]
      _ ≤ (∑ ρ ∈ Slcap, f ρ) + (∑ ρ ∈ Srcap, f ρ) +
          (∑ k ∈ Finset.range K, ∑ ρ ∈ Sl k, f ρ) + (∑ k ∈ Finset.range K, ∑ ρ ∈ Sr k, f ρ) := by
            have h1 := finset_sum_union_le (s₁ := Slcap) (s₂ := Srcap) (fun ρ _ => hf_nn ρ)
            have h2 := finset_sum_biUnion_le (Finset.range K) Sl hf_nn
            have h3 := finset_sum_biUnion_le (Finset.range K) Sr hf_nn
            linarith
  have hlog_nn : 0 ≤ Real.log (1 + b) := Real.log_nonneg (by linarith)
  have hlcap : ∑ ρ ∈ Slcap, f ρ ≤ M₀ * Real.log (1 + b) :=
    hring (γ₀ - H) (γ₀ - K * α) (Real.log (1 + b)) le_rfl (by linarith) (fun ρ _ => hphi_le0 _)
      (by linarith) hlog_nn
  have hrcap : ∑ ρ ∈ Srcap, f ρ ≤ M₀ * Real.log (1 + b) := by
    have hsub : Srcap ⊆ (Zeta23.zerosIn_finite (γ₀ + H - α) (γ₀ + H)).toFinset := fun ρ hρ => by
      have hm := (Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ
      exact (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, by linarith [hm.2.1], hm.2.2⟩
    calc ∑ ρ ∈ Srcap, f ρ ≤ ∑ ρ ∈ (Zeta23.zerosIn_finite (γ₀ + H - α) (γ₀ + H)).toFinset, f ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => hf_nn ρ)
      _ ≤ M₀ * Real.log (1 + b) :=
          hring (γ₀ + H - α) (γ₀ + H) (Real.log (1 + b)) (by linarith) (by linarith)
            (fun ρ _ => hphi_le0 _) (by linarith) hlog_nn
  have hring_step : ∀ k ∈ Finset.range K,
      (∑ ρ ∈ Sl k, f ρ) ≤ M₀ * (if k = 0 then Real.log (1 + b) else ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), shiftKernel b u) ∧
      (∑ ρ ∈ Sr k, f ρ) ≤ M₀ * (if k = 0 then Real.log (1 + b) else ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), shiftKernel b u) := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hk1_le : ((k : ℝ) + 1) * α ≤ H := by
      have hle : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt
      push_cast at hle; nlinarith
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * α := mul_nonneg (Nat.cast_nonneg k) hα.le
    by_cases hk0 : k = 0
    · subst hk0; simp only [ite_true]
      refine ⟨hring _ _ _ (by simp; linarith) (by simp; linarith) (fun ρ _ => hphi_le0 _) (by simp) hlog_nn,
              hring _ _ _ (by simp; linarith) (by simp; linarith) (fun ρ _ => hphi_le0 _) (by simp) hlog_nn⟩
    · simp only [hk0, ite_false]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hkm1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
      have hphi_int : shiftKernel b (k : ℝ) ≤ ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), shiftKernel b u := by
        have hle1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by linarith
        have hconst : shiftKernel b (k : ℝ) = ∫ _ in ((k - 1 : ℕ) : ℝ)..(k : ℝ), shiftKernel b (k : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
              show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by linarith, one_mul]
        rw [hconst]
        refine intervalIntegral.integral_mono_on hle1 intervalIntegrable_const
          ((continuous_shiftKernel hb).intervalIntegrable _ _) fun u hu => ?_
        exact shiftKernel_antitoneOn hb (Set.mem_Ici.mpr (le_trans (Nat.cast_nonneg _) hu.1))
          (Set.mem_Ici.mpr (Nat.cast_nonneg _)) hu.2
      have hint_nn : 0 ≤ ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), shiftKernel b u :=
        le_trans (shiftKernel_nonneg hb _) hphi_int
      constructor
      · refine hring _ _ _ (by linarith) (by linarith) (fun ρ hρ => ?_) (by linarith) hint_nn
        have hm := (Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ
        have hu : (k : ℝ) ≤ (γ₀ - ρ.im) / α := (le_div_iff₀ hα).mpr (by linarith [hm.2.2])
        rw [show (ρ.im - γ₀) / α = -((γ₀ - ρ.im) / α) by ring, shiftKernel_even]
        exact (shiftKernel_antitoneOn hb (Set.mem_Ici.mpr (Nat.cast_nonneg _))
          (Set.mem_Ici.mpr (le_trans (Nat.cast_nonneg _) hu)) hu).trans hphi_int
      · refine hring _ _ _ (by linarith) (by linarith) (fun ρ hρ => ?_) (by linarith) hint_nn
        have hm := (Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ
        have hu : (k : ℝ) ≤ (ρ.im - γ₀) / α := (le_div_iff₀ hα).mpr (by linarith [hm.2.1])
        exact (shiftKernel_antitoneOn hb (Set.mem_Ici.mpr (Nat.cast_nonneg _))
          (Set.mem_Ici.mpr (le_trans (Nat.cast_nonneg _) hu)) hu).trans hphi_int
  have htelesc : ∑ k ∈ Finset.range K,
      (if k = 0 then Real.log (1 + b) else ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), shiftKernel b u) ≤
      Real.log (1 + b) + (Real.pi / 2) * b := by
    have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have hsplit : ∑ k ∈ Finset.range K,
        (if k = 0 then Real.log (1 + b) else ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), shiftKernel b u) =
        Real.log (1 + b) + ∑ j ∈ Finset.range (K - 1), ∫ u in (j : ℝ)..((j + 1 : ℕ) : ℝ), shiftKernel b u := by
      conv_lhs => rw [hK_eq]
      rw [Finset.sum_range_succ']
      simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, add_comm]
    rw [hsplit]
    have hsum_int : ∑ j ∈ Finset.range (K - 1), ∫ u in (j : ℝ)..((j + 1 : ℕ) : ℝ), shiftKernel b u =
        ∫ u in (0 : ℝ)..((K - 1 : ℕ) : ℝ), shiftKernel b u := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (f := shiftKernel b) (a := fun j : ℕ => (j : ℝ)) (n := K - 1)
        (fun j _ => (continuous_shiftKernel hb).intervalIntegrable (μ := volume) _ _)
      simpa using h
    rw [hsum_int]
    linarith [integral_shiftKernel_le_half_pi_mul hb (Nat.cast_nonneg (K - 1))]
  have hSl_le : ∑ k ∈ Finset.range K, ∑ ρ ∈ Sl k, f ρ ≤ M₀ * (Real.log (1 + b) + (Real.pi / 2) * b) := by
    calc ∑ k ∈ Finset.range K, ∑ ρ ∈ Sl k, f ρ
        ≤ ∑ k ∈ Finset.range K, M₀ *
            (if k = 0 then Real.log (1 + b) else ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), shiftKernel b u) :=
          Finset.sum_le_sum fun k hk => (hring_step k hk).1
      _ = M₀ * ∑ k ∈ Finset.range K,
            (if k = 0 then Real.log (1 + b) else ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), shiftKernel b u) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ M₀ * (Real.log (1 + b) + (Real.pi / 2) * b) := mul_le_mul_of_nonneg_left htelesc hM₀
  have hSr_le : ∑ k ∈ Finset.range K, ∑ ρ ∈ Sr k, f ρ ≤ M₀ * (Real.log (1 + b) + (Real.pi / 2) * b) := by
    calc ∑ k ∈ Finset.range K, ∑ ρ ∈ Sr k, f ρ
        ≤ ∑ k ∈ Finset.range K, M₀ *
            (if k = 0 then Real.log (1 + b) else ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), shiftKernel b u) :=
          Finset.sum_le_sum fun k hk => (hring_step k hk).2
      _ = M₀ * ∑ k ∈ Finset.range K,
            (if k = 0 then Real.log (1 + b) else ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), shiftKernel b u) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ M₀ * (Real.log (1 + b) + (Real.pi / 2) * b) := mul_le_mul_of_nonneg_left htelesc hM₀
  linarith

/-- Medium-far shell bound on `(T/2 - 1, 3T] \ (γ₀ - 1, γ₀ + 1]` for `T < γ₀ ≤ 2T`, `1 ≤ b ≤ b_max T`:
contributes `≤ C_med * (b / L_2 T)`. -/
lemma medium_shell_sum_le :
    ∃ C_med : ℝ, 0 < C_med ∧
      ∀ {T b : ℝ} {ρ₀ : ℂ}, 1000 ≤ T → T < ρ₀.im → ρ₀.im ≤ 2 * T →
        1 ≤ b → b ≤ b_max T →
        (∑ ρ ∈ ((Zeta23.zerosIn_finite (T / 2 - 1) (3 * T)).toFinset).filter
            (fun ρ => ρ₀.im + 1 < ρ.im ∨ ρ.im ≤ ρ₀.im - 1),
          (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - ρ₀.im) / alpha0 T)) ≤
          C_med * (b / L_2 T) := by
  obtain ⟨A₀, hA₀, hcnt⟩ := Zeta23.RvM.zeta_local_zero_count
  refine ⟨128 * Real.pi * A₀, by positivity, fun {T b} {ρ₀} hT hγ1 hγ2 hb1 hbm => ?_⟩
  set α : ℝ := alpha0 T
  set γ₀ : ℝ := ρ₀.im
  have hα : 0 < α := alpha0_pos (by linarith [Real.pi_lt_four])
  have hLT_pos : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2_pos : 0 < L_2 T := L_2_pos (by linarith)
  set N : ℕ := ⌈2 * T⌉₊ + 2
  let f : ℂ → ℝ := fun ρ => (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α)
  have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ => mul_nonneg (Nat.cast_nonneg _) (shiftKernel_nonneg (by linarith) _)
  let Sr : ℕ → Finset ℂ := fun m => (Zeta23.zerosIn_finite (γ₀ + m) (γ₀ + m + 1)).toFinset
  let Sl : ℕ → Finset ℂ := fun m => (Zeta23.zerosIn_finite (γ₀ - m - 1) (γ₀ - m)).toFinset
  have hcover : ((Zeta23.zerosIn_finite (T / 2 - 1) (3 * T)).toFinset).filter
      (fun ρ => γ₀ + 1 < ρ.im ∨ ρ.im ≤ γ₀ - 1) ⊆
      (Finset.Icc 1 N).biUnion Sr ∪ (Finset.Icc 1 N).biUnion Sl := by
    intro ρ hρ
    obtain ⟨hmem, hout⟩ := Finset.mem_filter.mp hρ
    have hm := (Zeta23.zerosIn_finite (T / 2 - 1) (3 * T)).mem_toFinset.mp hmem
    rcases hout with hpos | hneg
    · set m : ℕ := ⌈ρ.im - γ₀⌉₊ - 1
      have hceil_ge2 : 2 ≤ ⌈ρ.im - γ₀⌉₊ := by
        by_contra hlt; push Not at hlt
        have h1 : ⌈ρ.im - γ₀⌉₊ ≤ 1 := by omega
        have h2 : ρ.im - γ₀ ≤ ((1 : ℕ) : ℝ) := Nat.ceil_le.mp h1
        norm_num at h2; linarith
      have hm1 : 1 ≤ m := by omega
      have hmN : m ≤ N := by
        have h1 : ρ.im - γ₀ ≤ 2 * T := by linarith [hm.2.2]
        have h2 : ⌈ρ.im - γ₀⌉₊ ≤ ⌈2 * T⌉₊ := Nat.ceil_le.mpr (le_trans h1 (Nat.le_ceil (2 * T)))
        omega
      have hm_lt : (m : ℝ) < ρ.im - γ₀ := by
        by_contra hge; push Not at hge
        have : ⌈ρ.im - γ₀⌉₊ ≤ m := Nat.ceil_le.mpr hge
        omega
      have hle_m1 : ρ.im - γ₀ ≤ (m : ℝ) + 1 := by
        have hm1' : (m : ℝ) + 1 = (⌈ρ.im - γ₀⌉₊ : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ ⌈ρ.im - γ₀⌉₊)
        rw [hm1']; exact Nat.le_ceil _
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmN⟩,
        (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, by linarith, by linarith⟩⟩)
    · set m : ℕ := ⌊γ₀ - ρ.im⌋₊
      have hm1 : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
      have hmN : m ≤ N := by
        have h1 : γ₀ - ρ.im ≤ 2 * T + 1 := by linarith [hm.2.1]
        have h2 : (m : ℝ) ≤ 2 * T + 1 := le_trans (Nat.floor_le (by linarith)) h1
        have h3 : (m : ℝ) ≤ (⌈2 * T⌉₊ : ℝ) + 1 := le_trans h2 (by linarith [Nat.le_ceil (2 * T)])
        have h4 : m ≤ ⌈2 * T⌉₊ + 1 := by exact_mod_cast h3
        omega
      have hm_le : (m : ℝ) ≤ γ₀ - ρ.im := Nat.floor_le (by linarith)
      have hlt_m1 : γ₀ - ρ.im < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmN⟩,
        (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, by linarith, by linarith⟩⟩)
  have hlog_bd : ∀ t : ℝ, |t| ≤ 5 * T → (Zeta23.Ncount t (t + 1) : ℝ) ≤ 4 * A₀ * L_T T := by
    intro t ht
    have h1 := hcnt t
    have hlog_le : Real.log (|t| + 3) ≤ 4 * L_T T := by
      have hT3 : |t| + 3 ≤ T ^ 2 := by nlinarith
      have h2 := Real.log_le_log (by positivity) hT3
      rw [Real.log_pow, Nat.cast_ofNat] at h2
      linarith [half_log_le_L_T (by linarith : 100 ≤ T)]
    exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ A₀)])
  have hinv_sq_sum : ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
    have htele : ∀ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
      intro m hm
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [show (1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) by
        field_simp [(by linarith : (m : ℝ) - 1 ≠ 0), (by linarith : (m : ℝ) ≠ 0)]; ring]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) (by linarith)) (by nlinarith)
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hsum2 : ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 := by
      calc ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) ^ 2)
          ≤ ∑ m ∈ Finset.Icc 2 N, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := Finset.sum_le_sum htele
        _ = ∑ k ∈ Finset.range (N - 1), (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
            refine Finset.sum_bij (fun m _ => m - 2) (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ h => ?_)
              (fun k hk => ⟨k + 2, ?_, by omega⟩) (fun m hm => ?_)
            · simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
            · simp only [Finset.mem_Icc] at hm₁ hm₂; omega
            · simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
            · have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
              have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub hm2
              rw [hcast]; ring_nf
        _ = 1 - 1 / (((N - 1 : ℕ) : ℝ) + 1) := by
            have h := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) (N - 1)
            have hrew : ∑ k ∈ Finset.range (N - 1), ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
                ∑ k ∈ Finset.range (N - 1), ((1 : ℝ) / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := by
              refine Finset.sum_congr rfl fun k _ => by push_cast; ring_nf
            rw [hrew, h]; simp
        _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (((N - 1 : ℕ) : ℝ) + 1) by positivity]
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
    linarith
  have hring_m : ∀ m ∈ Finset.Icc 1 N,
      (∑ ρ ∈ Sr m, f ρ) ≤ (4 * A₀ * L_T T) * ((2 * b + b ^ 2) * α ^ 2 / 2) * (1 / (m : ℝ) ^ 2) ∧
      (∑ ρ ∈ Sl m, f ρ) ≤ (4 * A₀ * L_T T) * ((2 * b + b ^ 2) * α ^ 2 / 2) * (1 / (m : ℝ) ^ 2) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hmN : (m : ℝ) ≤ 2 * T + 3 := by
      have h1 : m ≤ N := (Finset.mem_Icc.mp hm).2
      have h2 : (⌈2 * T⌉₊ : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by linarith)
      have h3 : (m : ℝ) ≤ (⌈2 * T⌉₊ : ℝ) + 2 := by exact_mod_cast h1
      linarith
    have hphi_m : ∀ u : ℝ, (m : ℝ) / α ≤ |u| → shiftKernel b u ≤ ((2 * b + b ^ 2) * α ^ 2 / 2) * (1 / (m : ℝ) ^ 2) := by
      intro u hu
      have hsq : (m : ℝ) ^ 2 / α ^ 2 ≤ 1 + u ^ 2 := by
        have h1 : ((m : ℝ) / α) ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
        rw [div_pow, sq_abs] at h1; linarith
      calc shiftKernel b u ≤ (2 * b + b ^ 2) / (2 * (1 + u ^ 2)) := shiftKernel_le_quad (by linarith) u
        _ ≤ (2 * b + b ^ 2) / (2 * ((m : ℝ) ^ 2 / α ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = ((2 * b + b ^ 2) * α ^ 2 / 2) * (1 / (m : ℝ) ^ 2) := by
            field_simp [hα.ne', (by linarith : (m : ℝ) ≠ 0)]
    have hstep : ∀ (t : ℝ), |t| ≤ 5 * T →
        (∀ ρ ∈ (Zeta23.zerosIn_finite t (t + 1)).toFinset, (m : ℝ) / α ≤ |(ρ.im - γ₀) / α|) →
        ∑ ρ ∈ (Zeta23.zerosIn_finite t (t + 1)).toFinset, f ρ ≤
          (4 * A₀ * L_T T) * ((2 * b + b ^ 2) * α ^ 2 / 2) * (1 / (m : ℝ) ^ 2) := fun t ht hdist => by
      calc ∑ ρ ∈ (Zeta23.zerosIn_finite t (t + 1)).toFinset, f ρ
          ≤ ∑ ρ ∈ (Zeta23.zerosIn_finite t (t + 1)).toFinset,
              (Zeta23.zeroMult ρ : ℝ) * (((2 * b + b ^ 2) * α ^ 2 / 2) * (1 / (m : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hphi_m _ (hdist ρ hρ)) (Nat.cast_nonneg _)
        _ = (Zeta23.Ncount t (t + 1) : ℝ) * (((2 * b + b ^ 2) * α ^ 2 / 2) * (1 / (m : ℝ) ^ 2)) := by
            rw [← Finset.sum_mul, ← Nat.cast_sum]; congr 2
            unfold Zeta23.Ncount; rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite t (t + 1))]
        _ ≤ (4 * A₀ * L_T T) * (((2 * b + b ^ 2) * α ^ 2 / 2) * (1 / (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (hlog_bd t ht) (by positivity)
        _ = (4 * A₀ * L_T T) * ((2 * b + b ^ 2) * α ^ 2 / 2) * (1 / (m : ℝ) ^ 2) := by ring
    constructor
    · refine hstep (γ₀ + m) (abs_le.mpr ⟨by linarith, by linarith⟩) fun ρ hρ => ?_
      have hlo := ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ).2.1
      rw [abs_of_pos (div_pos (by linarith) hα)]
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    · have hSl_eq : Sl m = (Zeta23.zerosIn_finite (γ₀ - m - 1) ((γ₀ - m - 1) + 1)).toFinset := by
        ext ρ
        simp only [Sl, Set.Finite.mem_toFinset, Zeta23.zerosIn, Set.mem_ofPred_eq, sub_add_cancel]
      rw [hSl_eq]
      refine hstep (γ₀ - m - 1) (abs_le.mpr ⟨by linarith, by linarith⟩) fun ρ hρ => ?_
      have hhi := ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ).2.2
      rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith) hα), ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hα.le
  have htot : ∑ ρ ∈ ((Zeta23.zerosIn_finite (T / 2 - 1) (3 * T)).toFinset).filter
      (fun ρ => γ₀ + 1 < ρ.im ∨ ρ.im ≤ γ₀ - 1), f ρ ≤
      16 * A₀ * L_T T * ((2 * b + b ^ 2) * α ^ 2 / 2) := by
    calc ∑ ρ ∈ ((Zeta23.zerosIn_finite (T / 2 - 1) (3 * T)).toFinset).filter
          (fun ρ => γ₀ + 1 < ρ.im ∨ ρ.im ≤ γ₀ - 1), f ρ
        ≤ ∑ ρ ∈ (Finset.Icc 1 N).biUnion Sr ∪ (Finset.Icc 1 N).biUnion Sl, f ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun ρ _ _ => hf_nn ρ)
      _ ≤ (∑ ρ ∈ (Finset.Icc 1 N).biUnion Sr, f ρ) + ∑ ρ ∈ (Finset.Icc 1 N).biUnion Sl, f ρ :=
          finset_sum_union_le (fun ρ _ => hf_nn ρ)
      _ ≤ (∑ m ∈ Finset.Icc 1 N, ∑ ρ ∈ Sr m, f ρ) + ∑ m ∈ Finset.Icc 1 N, ∑ ρ ∈ Sl m, f ρ :=
          add_le_add (finset_sum_biUnion_le _ Sr hf_nn) (finset_sum_biUnion_le _ Sl hf_nn)
      _ ≤ (∑ m ∈ Finset.Icc 1 N, (4 * A₀ * L_T T) * ((2 * b + b ^ 2) * α ^ 2 / 2) * (1 / (m : ℝ) ^ 2)) +
          ∑ m ∈ Finset.Icc 1 N, (4 * A₀ * L_T T) * ((2 * b + b ^ 2) * α ^ 2 / 2) * (1 / (m : ℝ) ^ 2) :=
          add_le_add (Finset.sum_le_sum fun m hm => (hring_m m hm).1)
            (Finset.sum_le_sum fun m hm => (hring_m m hm).2)
      _ = 2 * ((4 * A₀ * L_T T) * ((2 * b + b ^ 2) * α ^ 2 / 2) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 2 * ((4 * A₀ * L_T T) * ((2 * b + b ^ 2) * α ^ 2 / 2) * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_sq_sum (by positivity)) (by norm_num)
      _ = 16 * A₀ * L_T T * ((2 * b + b ^ 2) * α ^ 2 / 2) := by ring
  have h2b : 2 + b ≤ 3 * b_max T := by linarith
  have hprod_eq : L_T T * α ^ 2 * b_max T = 2 * Real.pi / L_2 T := by
    dsimp only [α]; unfold alpha0 b_max
    field_simp [hLT_pos.ne', Real.pi_pos.ne', hL2_pos.ne']
  have htot' : 16 * A₀ * L_T T * ((2 * b + b ^ 2) * α ^ 2 / 2) = 8 * A₀ * b * (L_T T * α ^ 2 * (2 + b)) := by ring
  have hstep1 : 8 * A₀ * b * (L_T T * α ^ 2 * (2 + b)) ≤ 48 * Real.pi * A₀ * (b / L_2 T) := by
    calc 8 * A₀ * b * (L_T T * α ^ 2 * (2 + b))
        ≤ 8 * A₀ * b * (L_T T * α ^ 2 * (3 * b_max T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2b (by positivity)) (by positivity)
      _ = 24 * A₀ * b * (L_T T * α ^ 2 * b_max T) := by ring
      _ = 48 * Real.pi * A₀ * (b / L_2 T) := by rw [hprod_eq]; ring
  have hstep2 : 48 * Real.pi * A₀ * (b / L_2 T) ≤ 128 * Real.pi * A₀ * (b / L_2 T) := by
    have hpos : 0 ≤ Real.pi * A₀ := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [hpos]) (by positivity)
  linarith only [htot, htot', hstep1, hstep2]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `Ncount_mono` on `[1, 2] ⊆ [0, 3]` and `finset_sum_union_le` on `{1, 2}`. -/
example :
    Zeta23.Ncount 1 2 ≤ Zeta23.Ncount 0 3 ∧
    ∑ x ∈ ({1} : Finset ℕ) ∪ {2}, (x : ℝ) ≤ (∑ x ∈ ({1} : Finset ℕ), (x : ℝ)) + ∑ x ∈ ({2} : Finset ℕ), (x : ℝ) :=
  ⟨Ncount_mono zero_le_one (by norm_num), finset_sum_union_le fun x _ => Nat.cast_nonneg x⟩

end MultiscaleBulk.Bulk
