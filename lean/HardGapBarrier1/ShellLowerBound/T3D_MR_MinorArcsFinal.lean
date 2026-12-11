/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib
import HardGapBarrier1.ShellLowerBound.T3D_MR_MinorArcsMain

set_option autoImplicit false

/-!
# Track 3D — Headline Minor-Arc Short-Interval Bound for `μ` (`T3D_MR_MinorArcsFinal`)
Pure-Mathlib proof of `mrt_minor_arc_mu`: elementary averaged minor-arc bound for `μ`.
-/

namespace HardGapBarrier1.ShellLowerBound

open Complex Real
open OpenAI.PrimeGaps

/-- Unit-sign dual coefficient `c = conj Z / ‖Z‖` satisfies `‖c‖ ≤ 1` and `Z * c = ‖Z‖`. -/
lemma dual_unit_sign (Z : ℂ) :
    let c : ℂ := if Z = 0 then 0 else starRingEnd ℂ Z / (‖Z‖ : ℂ)
    ‖c‖ ≤ 1 ∧ Z * c = (‖Z‖ : ℂ) := by
  intro c
  by_cases hZ : Z = 0
  · subst hZ; simp [c]
  · simp only [c, hZ, ↓reduceIte]
    have hn_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
    constructor
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
        div_self hn_pos.ne']
    · rw [mul_div_assoc', mul_comm Z, Complex.conj_mul', ← Complex.ofReal_pow, sq,
        Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hn_pos.ne')]

/-- Sliding-window average over `n ∈ Ioc N₁ N₂` is bounded by the average over shifts `r ∈ range H`
of shifted block-weighted sums plus `4 * H` boundary terms. -/
lemma sliding_window_le_shifted_blocks {H N₁ N₂ : ℕ} (hH : 0 < H) (hN : N₁ + 2 * H ≤ N₂) (α : ℝ) :
    ∃ c : ℕ → ℕ → ℂ, (∀ r j, ‖c r j‖ ≤ 1) ∧
      ∑ n ∈ Finset.Ioc N₁ N₂, ‖∑ h ∈ Finset.Icc 1 H,
        (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
      (∑ r ∈ Finset.range H, ‖∑ m ∈ Finset.Ioc ((N₁ / H + 1) * H + r) ((N₂ / H) * H + r),
        (ArithmeticFunction.moebius m : ℂ) * c r ((m + (H - 1 - r)) / H) * bvExp ((m : ℝ) * α)‖) +
      (4 * H * H : ℝ) := by
  -- For each `r < H` and `j : ℕ`, let `Z r j := ∑ m ∈ Ioc (j * H + r) ((j + 1) * H + r), μ m * bvExp (m * α)`
  set Z : ℕ → ℕ → ℂ := fun r j =>
    ∑ m ∈ Finset.Ioc (j * H + r) ((j + 1) * H + r),
      (ArithmeticFunction.moebius m : ℂ) * bvExp ((m : ℝ) * α)
  set c : ℕ → ℕ → ℂ := fun r j' =>
    if j' = 0 then 0
    else if Z r (j' - 1) = 0 then 0
    else starRingEnd ℂ (Z r (j' - 1)) / (‖Z r (j' - 1)‖ : ℂ)
  refine ⟨c, fun r j' => ?_, ?_⟩
  · by_cases h0 : j' = 0
    · simp [c, h0]
    · simp only [c, h0, ↓reduceIte]
      exact (dual_unit_sign (Z r (j' - 1))).1
  -- Set `J₁ := N₁ / H + 1`, `J₂ := N₂ / H` (note `J₁ < J₂` since `N₁ + 2 * H ≤ N₂`)
  set J₁ : ℕ := N₁ / H + 1
  set J₂ : ℕ := N₂ / H
  have hJ12 : J₁ < J₂ := by
    dsimp only [J₁, J₂]
    have h1 : (N₁ / H + 1) * H ≤ N₁ + H := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self N₁ H) H
    have h2 : N₁ + 2 * H ≤ N₂ := hN
    have h3 : (N₁ / H + 2) * H ≤ N₂ := by
      have : (N₁ / H + 2) * H = (N₁ / H + 1) * H + H := by ring
      omega
    have h4 : N₁ / H + 2 ≤ N₂ / H := (Nat.le_div_iff_mul_le hH).mpr h3
    omega
  -- Every `r < H` gives exact block evaluation:
  -- `∑ j ∈ Ico J₁ J₂, ‖Z r j‖ = ‖∑ m ∈ Ioc (J₁ * H + r) (J₂ * H + r), μ m * c r ((m + (H - 1 - r)) / H) * bvExp (m * α)‖`
  have hblock_eval : ∀ r ∈ Finset.range H,
      ∑ j ∈ Finset.Ico J₁ J₂, ‖Z r j‖ ≤
      ‖∑ m ∈ Finset.Ioc (J₁ * H + r) (J₂ * H + r),
        (ArithmeticFunction.moebius m : ℂ) * c r ((m + (H - 1 - r)) / H) * bvExp ((m : ℝ) * α)‖ := by
    intro r hr
    have hrH : r < H := Finset.mem_range.mp hr
    have hpart : Finset.Ioc (J₁ * H + r) (J₂ * H + r) =
        (Finset.Ico J₁ J₂).biUnion (fun j => Finset.Ioc (j * H + r) ((j + 1) * H + r)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        set j := (m - r - 1) / H
        refine ⟨j, ⟨?_, ?_⟩, ?_, ?_⟩
        · have : J₁ * H ≤ m - r - 1 := by omega
          exact (Nat.le_div_iff_mul_le hH).mpr (by linarith)
        · have : m - r - 1 < J₂ * H := by omega
          exact (Nat.div_lt_iff_lt_mul hH).mpr (by linarith)
        · have : j * H ≤ m - r - 1 := Nat.div_mul_le_self (m - r - 1) H
          omega
        · have hmod := Nat.div_add_mod (m - r - 1) H
          have hlt := Nat.mod_lt (m - r - 1) hH
          have : m - r - 1 < (j + 1) * H := by
            rw [show (j + 1) * H = H * j + H by ring]
            dsimp only [j] at *; omega
          omega
      · rintro ⟨j, ⟨hj1, hj2⟩, hm1, hm2⟩
        have h1 : J₁ * H ≤ j * H := Nat.mul_le_mul_right H hj1
        have h2 : (j + 1) * H ≤ J₂ * H := Nat.mul_le_mul_right H hj2
        omega
    have hdisj : Set.PairwiseDisjoint (Finset.Ico J₁ J₂ : Set ℕ)
        (fun j => Finset.Ioc (j * H + r) ((j + 1) * H + r)) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hma hmb
      rw [Finset.mem_Ioc] at hma hmb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : (a + 1) * H ≤ b * H := Nat.mul_le_mul_right H hlt
        omega
      · have : (b + 1) * H ≤ a * H := Nat.mul_le_mul_right H hgt
        omega
    have heq_sum : ∑ m ∈ Finset.Ioc (J₁ * H + r) (J₂ * H + r),
          (ArithmeticFunction.moebius m : ℂ) * c r ((m + (H - 1 - r)) / H) * bvExp ((m : ℝ) * α) =
        ((∑ j ∈ Finset.Ico J₁ J₂, ‖Z r j‖ : ℝ) : ℂ) := by
      rw [hpart, Finset.sum_biUnion hdisj, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : ∀ m ∈ Finset.Ioc (j * H + r) ((j + 1) * H + r),
          (m + (H - 1 - r)) / H = j + 1 := by
        intro m hm
        rw [Finset.mem_Ioc] at hm
        have hlo : (j + 1) * H ≤ m + (H - 1 - r) := by
          have : (j + 1) * H = j * H + H := by ring
          omega
        have hhi : m + (H - 1 - r) < (j + 2) * H := by
          have : (j + 2) * H = (j + 1) * H + H := by ring
          omega
        exact Nat.div_eq_of_lt_le hlo hhi
      have hpull : ∑ m ∈ Finset.Ioc (j * H + r) ((j + 1) * H + r),
            (ArithmeticFunction.moebius m : ℂ) * c r ((m + (H - 1 - r)) / H) * bvExp ((m : ℝ) * α) =
          Z r j * c r (j + 1) := by
        dsimp only [Z]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => by rw [hconst m hm]; ring
      rw [hpull]
      have hc1 : c r (j + 1) = if Z r j = 0 then 0 else starRingEnd ℂ (Z r j) / (‖Z r j‖ : ℂ) := by
        simp [c]
      rw [hc1]; exact (dual_unit_sign (Z r j)).2
    rw [heq_sum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  -- Note `‖Z r j‖ = ‖∑ h ∈ Icc 1 H, μ(j * H + r + h) * bvExp (h * α)‖`
  have hZ_norm : ∀ r j : ℕ, ‖Z r j‖ =
      ‖∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (j * H + r + h) : ℂ) * bvExp ((h : ℝ) * α)‖ := by
    intro r j
    have hbij : Z r j = bvExp (((j * H + r : ℕ) : ℝ) * α) *
        ∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (j * H + r + h) : ℂ) * bvExp ((h : ℝ) * α) := by
      dsimp only [Z]; rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun h _ => j * H + r + h) (fun h hh => by
        rw [Finset.mem_Icc] at hh; rw [Finset.mem_Ioc]
        have : (j + 1) * H = j * H + H := by ring
        omega)
        (fun a _ b _ h => by omega) (fun m hm => by
          rw [Finset.mem_Ioc] at hm
          have : (j + 1) * H = j * H + H := by ring
          exact ⟨m - (j * H + r), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun h _ => by
          have he : bvExp (((j * H + r + h : ℕ) : ℝ) * α) =
              bvExp (((j * H + r : ℕ) : ℝ) * α) * bvExp ((h : ℝ) * α) := by
            rw [← bvExp_add]; congr 1; push_cast; ring
          rw [he]; ring)).symm
    rw [hbij, norm_mul, norm_bvExp, one_mul]
  -- Core interval `Ico (J₁ * H) (J₂ * H)` is partitioned by `j ∈ Ico J₁ J₂, r ∈ range H`
  have hcore_sum : ∑ n ∈ Finset.Ico (J₁ * H) (J₂ * H),
        ‖∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ =
      ∑ r ∈ Finset.range H, ∑ j ∈ Finset.Ico J₁ J₂, ‖Z r j‖ := by
    simp_rw [hZ_norm]
    rw [Finset.sum_comm, ← Finset.sum_product']
    refine (Finset.sum_bij (fun jr _ => jr.1 * H + jr.2) (fun jr hjr => by
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hjr
      rw [Finset.mem_Ico]
      have h1 : J₁ * H ≤ jr.1 * H := Nat.mul_le_mul_right H hjr.1.1
      have h2 : (jr.1 + 1) * H ≤ J₂ * H := Nat.mul_le_mul_right H hjr.1.2
      have h3 : (jr.1 + 1) * H = jr.1 * H + H := by ring
      omega)
      (fun a ha b hb heq => by
        rw [Finset.mem_product, Finset.mem_range] at ha hb
        have h1 : a.2 = b.2 := by
          have hmod1 : (a.1 * H + a.2) % H = a.2 := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha.2]
          have hmod2 : (b.1 * H + b.2) % H = b.2 := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb.2]
          rw [← hmod1, ← hmod2, heq]
        have h2 : a.1 = b.1 := by
          have hdiv1 : (a.1 * H + a.2) / H = a.1 := by
            rw [mul_comm a.1 H, Nat.mul_add_div hH, Nat.div_eq_of_lt ha.2, add_zero]
          have hdiv2 : (b.1 * H + b.2) / H = b.1 := by
            rw [mul_comm b.1 H, Nat.mul_add_div hH, Nat.div_eq_of_lt hb.2, add_zero]
          rw [← hdiv1, ← hdiv2, heq]
        exact Prod.ext h2 h1)
      (fun n hn => by
        rw [Finset.mem_Ico] at hn
        refine ⟨(n / H, n % H), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩,
          Finset.mem_range.mpr (Nat.mod_lt n hH)⟩, by
            have := Nat.div_add_mod n H; linarith⟩
        · exact (Nat.le_div_iff_mul_le hH).mpr (by linarith)
        · exact (Nat.div_lt_iff_lt_mul hH).mpr (by linarith))
      (fun _ _ => rfl)).symm
  -- Split `Finset.Ioc N₁ N₂` into core `Ico (J₁ * H) (J₂ * H)` and boundary (`≤ 4 * H` terms, each `≤ H`)
  have hsub_core : Finset.Ico (J₁ * H) (J₂ * H) ⊆ Finset.Ioc N₁ N₂ := fun n hn => by
    rw [Finset.mem_Ico] at hn; rw [Finset.mem_Ioc]
    have h1 : N₁ < J₁ * H := by
      dsimp only [J₁]; have := Nat.div_add_mod N₁ H; have := Nat.mod_lt N₁ hH
      have : (N₁ / H + 1) * H = H * (N₁ / H) + H := by ring
      omega
    have h2 : J₂ * H ≤ N₂ := Nat.div_mul_le_self N₂ H
    omega
  rw [← Finset.sum_sdiff hsub_core, hcore_sum]
  have hbd_card : (Finset.Ioc N₁ N₂ \ Finset.Ico (J₁ * H) (J₂ * H)).card ≤ 4 * H := by
    have h1 : (Finset.Ioc N₁ N₂ \ Finset.Ico (J₁ * H) (J₂ * H)).card + (Finset.Ico (J₁ * H) (J₂ * H)).card =
        (Finset.Ioc N₁ N₂).card := Finset.card_sdiff_add_card_eq_card hsub_core
    rw [Nat.card_Ioc, Nat.card_Ico] at h1
    have hlo : J₁ * H ≤ N₁ + H := by
      dsimp only [J₁]; rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self N₁ H) H
    have hhi : N₂ ≤ J₂ * H + H := by
      dsimp only [J₂]; have := Nat.div_add_mod N₂ H; have := Nat.mod_lt N₂ hH
      have : (N₂ / H) * H = H * (N₂ / H) := by ring
      omega
    omega
  have hbd_sum : ∑ n ∈ Finset.Ioc N₁ N₂ \ Finset.Ico (J₁ * H) (J₂ * H),
        ‖∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
      (4 * H * H : ℝ) := by
    have hpt : ∀ n : ℕ, ‖∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ (H : ℝ) := by
      intro n
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ h ∈ Finset.Icc 1 H, ‖(ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ 1 := by
        intro h _; rw [norm_mul, norm_bvExp, mul_one]
        by_cases hsf : Squarefree (n + h)
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
      exact (Finset.sum_le_sum h1).trans (by simp)
    calc ∑ n ∈ Finset.Ioc N₁ N₂ \ Finset.Ico (J₁ * H) (J₂ * H),
            ‖∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖
        ≤ ∑ _n ∈ Finset.Ioc N₁ N₂ \ Finset.Ico (J₁ * H) (J₂ * H), (H : ℝ) := Finset.sum_le_sum fun n _ => hpt n
      _ = ((Finset.Ioc N₁ N₂ \ Finset.Ico (J₁ * H) (J₂ * H)).card : ℝ) * (H : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * H : ℝ) * (H : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hbd_card) (Nat.cast_nonneg H)
      _ = (4 * H * H : ℝ) := by ring
  linarith [Finset.sum_le_sum hblock_eval]

private lemma bsz_three_terms_le {M Sc P₁ P₂ H q Q₀ L N₂ Y δ harm K : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : 16 ≤ Y) (hM_ge : 4000 / δ ^ 2 ≤ M)
    (hP₁_ge : 2 ≤ P₁) (hP₁_gt : 4000 / δ ^ 2 < P₁ - 1) (hSc_nn : 0 ≤ Sc) (hSc_le : Sc ≤ P₂)
    (hP₂_nn : 0 ≤ P₂) (hH : 0 < H) (hq_nn : 0 ≤ q) (hq_leH : q ≤ H) (hQ₀ : 0 < Q₀)
    (hqH : q / H ≤ 1 / Q₀) (hharm : 0 ≤ harm)
    (hQ₀_ge : 10 ^ 6 * (Sc + 1) * P₂ * (harm + 1) / δ ^ 2 ≤ Q₀)
    (hL_nn : 0 ≤ L) (hL_le : L ≤ 2 * Y) (hN₂_nn : 0 ≤ N₂) (hN₂_le : N₂ ≤ 3 * Y)
    (hK_leY : K ≤ Y) (hK_leδY : K ≤ Y * δ ^ 2)
    (hK_S : 1000 * (Sc + M + 1) ^ 2 ≤ K) (hK_P2 : 1000 * (P₂ * (harm + 1) * H) ≤ K) :
    (1 / M) * Real.sqrt (L * (M * L + 2 * (Sc + M + 1) ^ 2)) +
    (1 / M) * (L / (P₁ - 1) + Sc) +
    (1 / M) * Real.sqrt ((N₂ / P₁ + 1) * (M * L + Sc +
      4 * Sc * (4 * P₂ * (N₂ / P₁) / H + 5) * q * harm)) ≤ (δ / 2) * Y := by
  have hY_pos : 0 < Y := by linarith
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδ2_le1 : δ ^ 2 ≤ 1 := by rw [sq]; exact (mul_le_of_le_one_right hδ.le hδ1).trans hδ1
  have hM_mul : 4000 ≤ M * δ ^ 2 := (div_le_iff₀ hδ2_pos).mp hM_ge
  have hM4000 : 4000 ≤ M := by
    have : M * δ ^ 2 ≤ M * 1 := mul_le_mul_of_nonneg_left hδ2_le1 (by
      by_contra hneg; push Not at hneg
      have : M * δ ^ 2 < 0 := mul_neg_of_neg_of_pos hneg hδ2_pos; linarith)
    linarith
  have hM_pos : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hSc_leY : Sc ≤ Y := by
    have h1 : Sc ≤ (Sc + M + 1) * 1 := by linarith
    have h2 : (Sc + M + 1) * 1 ≤ (Sc + M + 1) * (Sc + M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [← sq] at h2; linarith
  have hT1 : (1 / M) * Real.sqrt (L * (M * L + 2 * (Sc + M + 1) ^ 2)) ≤ (δ / 6) * Y := by
    have h2err : 2 * (Sc + M + 1) ^ 2 ≤ M * Y := by
      have h1 : 2 * (Sc + M + 1) ^ 2 ≤ Y := by linarith [sq_nonneg (Sc + M + 1)]
      exact h1.trans (by simpa using mul_le_mul_of_nonneg_right hM1 hY_pos.le)
    have hrad : L * (M * L + 2 * (Sc + M + 1) ^ 2) ≤ 6 * M * Y ^ 2 := by
      have h1 : M * L ≤ M * (2 * Y) := mul_le_mul_of_nonneg_left hL_le hM_pos.le
      calc L * (M * L + 2 * (Sc + M + 1) ^ 2)
          ≤ (2 * Y) * (M * (2 * Y) + M * Y) := mul_le_mul hL_le (by linarith) (by positivity) (by linarith)
        _ = 6 * M * Y ^ 2 := by ring
    have h6M : 6 / M ≤ δ ^ 2 / 36 := by rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
    have hsq : ((1 / M) * Real.sqrt (L * (M * L + 2 * (Sc + M + 1) ^ 2))) ^ 2 ≤ ((δ / 6) * Y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (1 / M) ^ 2 * (L * (M * L + 2 * (Sc + M + 1) ^ 2))
          ≤ (1 / M) ^ 2 * (6 * M * Y ^ 2) := mul_le_mul_of_nonneg_left hrad (sq_nonneg _)
        _ = (6 / M) * Y ^ 2 := by field_simp [hM_pos.ne']
        _ ≤ (δ ^ 2 / 36) * Y ^ 2 := mul_le_mul_of_nonneg_right h6M (sq_nonneg Y)
        _ = ((δ / 6) * Y) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hT2 : (1 / M) * (L / (P₁ - 1) + Sc) ≤ (δ / 6) * Y := by
    have hge2 : 2 ≤ P₁ - 1 := by
      have : 2 ≤ 4000 / δ ^ 2 := by rw [le_div_iff₀ hδ2_pos]; linarith
      linarith
    have hpartA : L / (P₁ - 1) ≤ Y := by
      calc L / (P₁ - 1) ≤ (2 * Y) / 2 := div_le_div₀ (by linarith) hL_le (by norm_num) hge2
        _ = Y := by ring
    have h2M : 2 / M ≤ δ / 6 := by
      rw [div_le_div_iff₀ hM_pos (by norm_num)]
      have h1 : M * δ ^ 2 ≤ M * δ := mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hδ.le hδ1) hM_pos.le
      linarith
    calc (1 / M) * (L / (P₁ - 1) + Sc) ≤ (1 / M) * (2 * Y) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 / M) * Y := by ring
      _ ≤ (δ / 6) * Y := mul_le_mul_of_nonneg_right h2M hY_pos.le
  have hT3 : (1 / M) * Real.sqrt ((N₂ / P₁ + 1) * (M * L + Sc +
      4 * Sc * (4 * P₂ * (N₂ / P₁) / H + 5) * q * harm)) ≤ (δ / 6) * Y := by
    have hN₂P₁ : N₂ / P₁ ≤ 3 * Y := by
      calc N₂ / P₁ ≤ (3 * Y) / 1 := div_le_div₀ (by linarith) hN₂_le zero_lt_one (by linarith)
        _ = 3 * Y := div_one _
    have hN₂_div : N₂ / P₁ + 1 ≤ 4 * Y := by linarith
    have hdiag_le : M * L + Sc ≤ 3 * M * Y := by
      have h1 : M * L ≤ M * (2 * Y) := mul_le_mul_of_nonneg_left hL_le hM_pos.le
      have h2 : Sc ≤ M * Y := hSc_leY.trans (by simpa using mul_le_mul_of_nonneg_right hM1 hY_pos.le)
      linarith
    have hpart1 : 4 * Sc * (4 * P₂ * (N₂ / P₁) / H) * q * harm ≤ (δ ^ 2 / 800) * Y := by
      rw [show 4 * Sc * (4 * P₂ * (N₂ / P₁) / H) * q * harm =
        16 * Sc * P₂ * harm * (q / H) * (N₂ / P₁) by ring]
      have h1 : 16 * Sc * P₂ * harm * (q / H) ≤ δ ^ 2 / 3000 := by
        have hcoef : 16 * Sc * P₂ * harm * (1 / Q₀) ≤ δ ^ 2 / 3000 := by
          rw [mul_one_div, div_le_div_iff₀ hQ₀ (by norm_num)]
          have hqmul : 10 ^ 6 * (Sc + 1) * P₂ * (harm + 1) ≤ Q₀ * δ ^ 2 :=
            (div_le_iff₀ hδ2_pos).mp hQ₀_ge
          have hprod_le : Sc * P₂ * harm ≤ (Sc + 1) * P₂ * (harm + 1) := by
            have hA : Sc * P₂ ≤ (Sc + 1) * P₂ := mul_le_mul_of_nonneg_right (by linarith) hP₂_nn
            exact mul_le_mul hA (by linarith) hharm (by positivity)
          have h1' : 16 * Sc * P₂ * harm * 3000 = 48000 * (Sc * P₂ * harm) := by ring
          have h2' : 10 ^ 6 * (Sc + 1) * P₂ * (harm + 1) = 10 ^ 6 * ((Sc + 1) * P₂ * (harm + 1)) := by ring
          have h3' : Q₀ * δ ^ 2 = δ ^ 2 * Q₀ := by ring
          have hnn_prod : 0 ≤ Sc * P₂ * harm := by positivity
          linarith
        exact (mul_le_mul_of_nonneg_left hqH (by positivity)).trans hcoef
      calc _ ≤ (δ ^ 2 / 3000) * (3 * Y) := mul_le_mul h1 hN₂P₁ (by positivity) (by positivity)
        _ = (δ ^ 2 / 1000) * Y := by ring
        _ ≤ (δ ^ 2 / 800) * Y := mul_le_mul_of_nonneg_right (by linarith [hδ2_pos]) hY_pos.le
    have hpart2 : 4 * Sc * 5 * q * harm ≤ (M ^ 2 * δ ^ 2 / 800) * Y := by
      have h1 : Sc * q ≤ P₂ * H := mul_le_mul hSc_le hq_leH hq_nn hP₂_nn
      have h2 : Sc * q * harm ≤ P₂ * H * (harm + 1) := mul_le_mul h1 (by linarith) hharm (by positivity)
      have h3 : 20 * (P₂ * H * (harm + 1)) ≤ K := by
        have : P₂ * H * (harm + 1) = P₂ * (harm + 1) * H := by ring
        have hnn : 0 ≤ P₂ * (harm + 1) * H := by positivity
        linarith
      have h4 : 4 * Sc * 5 * q * harm ≤ Y * δ ^ 2 := by
        have : 4 * Sc * 5 * q * harm = 20 * (Sc * q * harm) := by ring
        linarith
      have hMsq : 800 ≤ M ^ 2 := by
        have : (4000 : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by norm_num) hM4000 2
        linarith
      have h5 : 1 ≤ M ^ 2 / 800 := by rw [le_div_iff₀ (by norm_num)]; linarith
      calc 4 * Sc * 5 * q * harm ≤ 1 * (Y * δ ^ 2) := by linarith
        _ ≤ (M ^ 2 / 800) * (Y * δ ^ 2) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = (M ^ 2 * δ ^ 2 / 800) * Y := by ring
    have hoff_le : 4 * Sc * (4 * P₂ * (N₂ / P₁) / H + 5) * q * harm ≤ (M ^ 2 * δ ^ 2 / 400) * Y := by
      have hMsq1 : 1 ≤ M ^ 2 := by
        have : (1 : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ zero_le_one hM1 2; linarith
      have h1 : (δ ^ 2 / 800) * Y ≤ (M ^ 2 * δ ^ 2 / 800) * Y := by
        have : δ ^ 2 / 800 * Y = 1 * (δ ^ 2 / 800 * Y) := by ring
        have : M ^ 2 * δ ^ 2 / 800 * Y = M ^ 2 * (δ ^ 2 / 800 * Y) := by ring
        have hmul := mul_le_mul_of_nonneg_right hMsq1 (by positivity : 0 ≤ δ ^ 2 / 800 * Y)
        linarith
      have hsplit : 4 * Sc * (4 * P₂ * (N₂ / P₁) / H + 5) * q * harm =
          4 * Sc * (4 * P₂ * (N₂ / P₁) / H) * q * harm + 4 * Sc * 5 * q * harm := by ring
      have hsum : (M ^ 2 * δ ^ 2 / 800) * Y + (M ^ 2 * δ ^ 2 / 800) * Y = (M ^ 2 * δ ^ 2 / 400) * Y := by ring
      linarith
    have h12M : 12 / M ≤ δ ^ 2 / 100 := by rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
    have hsq : ((1 / M) * Real.sqrt ((N₂ / P₁ + 1) * (M * L + Sc +
        4 * Sc * (4 * P₂ * (N₂ / P₁) / H + 5) * q * harm))) ^ 2 ≤ ((δ / 6) * Y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hprod : (N₂ / P₁ + 1) * (M * L + Sc + 4 * Sc * (4 * P₂ * (N₂ / P₁) / H + 5) * q * harm) ≤
          (4 * Y) * ((3 * M + M ^ 2 * δ ^ 2 / 400) * Y) :=
        mul_le_mul hN₂_div (by linarith) (by positivity) (by linarith)
      calc (1 / M) ^ 2 * _ ≤ (1 / M) ^ 2 * ((4 * Y) * ((3 * M + M ^ 2 * δ ^ 2 / 400) * Y)) :=
            mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
        _ = (12 / M + δ ^ 2 / 100) * Y ^ 2 := by field_simp [hM_pos.ne']; ring
        _ ≤ (δ ^ 2 / 100 + δ ^ 2 / 100) * Y ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Y)
        _ ≤ (δ ^ 2 / 36) * Y ^ 2 := mul_le_mul_of_nonneg_right (by linarith [hδ2_pos]) (sq_nonneg Y)
        _ = ((δ / 6) * Y) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  linarith

/-- Inner reduction for `mrt_minor_arc_mu` once the prime window `[P₁, P₂]` is fixed. -/
private lemma mrt_minor_arc_given_primes {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (P₁ P₂ : ℕ) (hP₁_ge2 : 2 ≤ P₁) (hP₁_gt : 4000 / δ ^ 2 < (P₁ : ℝ) - 1) (hP12 : P₁ ≤ P₂)
    (hM_ge : 4000 / δ ^ 2 ≤ ∑ p ∈ (Finset.Icc P₁ P₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) :
    ∃ Q₀ H₀ : ℕ, 1 ≤ Q₀ ∧ 1 ≤ H₀ ∧
      ∀ H : ℕ, H₀ ≤ H →
        ∃ Y₀ : ℝ, 16 ≤ Y₀ ∧
          ∀ Y : ℝ, Y₀ ≤ Y →
            ∀ (α : ℝ) (a : ℤ) (q : ℕ),
              Q₀ < q → q ≤ H / Q₀ → Nat.Coprime a.natAbs q →
              |α - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * (H : ℝ)) →
              (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
                ‖(1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H,
                  (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ δ := by
  have hδ_sq_le1 : δ ^ 2 ≤ 1 := by rw [sq]; exact (mul_le_of_le_one_right hδ_pos.le hδ_le1).trans hδ_le1
  let S : Finset ℕ := (Finset.Icc P₁ P₂).filter Nat.Prime
  let M : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
  have hM_ge' : 4000 / δ ^ 2 ≤ M := hM_ge
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge'
  have hhP2_nn : (0 : ℝ) ≤ (harmonic P₂ : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; positivity
  obtain ⟨Q₀, hQ0_pos_nat, hP2_lt_Q0, hQ0_ge_raw⟩ :
      ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ P₂ < Q₀ ∧
        10 ^ 6 * ((S.card : ℝ) + 1) * (P₂ : ℝ) * ((harmonic P₂ : ℝ) + 1) / δ ^ 2 ≤ (Q₀ : ℝ) := by
    refine ⟨⌈10 ^ 6 * ((S.card : ℝ) + 1) * (P₂ : ℝ) * ((harmonic P₂ : ℝ) + 1) / δ ^ 2⌉₊ + P₂ + 2,
      by omega, by omega, ?_⟩
    have := Nat.le_ceil (10 ^ 6 * ((S.card : ℝ) + 1) * (P₂ : ℝ) * ((harmonic P₂ : ℝ) + 1) / δ ^ 2)
    push_cast; linarith
  obtain ⟨H₀, hH0_pos_nat, h2PQ_le_H0⟩ : ∃ H₀ : ℕ, 1 ≤ H₀ ∧ 2 * P₂ * Q₀ ≤ H₀ :=
    ⟨4 * P₂ * Q₀ + Q₀ + 1, by omega, by
      have : 2 * P₂ * Q₀ ≤ 4 * P₂ * Q₀ := Nat.mul_le_mul_right Q₀ (by omega)
      omega⟩
  refine ⟨Q₀, H₀, hQ0_pos_nat, hH0_pos_nat, fun H hH => ?_⟩
  have hH_pos : 0 < H := by omega
  have h2PQ_le_H : 2 * P₂ * Q₀ ≤ H := le_trans h2PQ_le_H0 hH
  have hH_rpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  obtain ⟨K_const, hK_pos, hK_S, hK_H, hK_P2⟩ :
      ∃ K_const : ℝ, 0 < K_const ∧
        1000 * ((S.card : ℝ) + M + 1) ^ 2 ≤ K_const ∧
        1000 * (H : ℝ) ^ 2 + 1000 ≤ K_const ∧
        1000 * ((P₂ : ℝ) * ((harmonic P₂ : ℝ) + 1) * (H : ℝ)) ≤ K_const := by
    refine ⟨(1000 : ℝ) * (((S.card : ℝ) + M + 1) ^ 2 + (H : ℝ) ^ 2 +
      (P₂ : ℝ) * ((harmonic P₂ : ℝ) + 1) * (H : ℝ) + 1), by positivity, ?_, ?_, ?_⟩
    · nlinarith [sq_nonneg (H : ℝ), show (0 : ℝ) ≤ (P₂ : ℝ) * ((harmonic P₂ : ℝ) + 1) * (H : ℝ) by positivity]
    · nlinarith [sq_nonneg ((S.card : ℝ) + M + 1), show (0 : ℝ) ≤ (P₂ : ℝ) * ((harmonic P₂ : ℝ) + 1) * (H : ℝ) by positivity]
    · nlinarith [sq_nonneg ((S.card : ℝ) + M + 1), sq_nonneg (H : ℝ)]
  refine ⟨max 16 (K_const / δ ^ 2), le_max_left _ _, fun Y hY α a q hq_gt hq_le hcop happrox => ?_⟩
  have hY_ge16 : 16 ≤ Y := le_trans (le_max_left _ _) hY
  have hY_pos : 0 < Y := by linarith
  have hY_geK : K_const / δ ^ 2 ≤ Y := le_trans (le_max_right _ _) hY
  have hK_leY : K_const ≤ Y :=
    (by rw [div_one] : K_const ≤ K_const / 1).trans
      ((div_le_div_of_nonneg_left hK_pos.le (sq_pos_of_pos hδ_pos) hδ_sq_le1).trans hY_geK)
  have hHY : (H : ℝ) ≤ Y := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
    nlinarith [hK_H, hK_leY]
  have hN_gap : ⌊Y⌋₊ + 2 * H ≤ ⌊2 * Y⌋₊ := by
    have h1 : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY_pos.le
    have h2 : 2 * Y < (⌊2 * Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * Y)
    have hH2 : (2 * H : ℝ) + 2 ≤ Y := by
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
      nlinarith [hK_H, hK_leY]
    have hlt : ((⌊Y⌋₊ + 2 * H : ℕ) : ℝ) < (⌊2 * Y⌋₊ : ℝ) + 1 := by push_cast; linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  obtain ⟨c, hc, hslid⟩ := sliding_window_le_shifted_blocks hH_pos hN_gap α
  have hpull : (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        ‖(1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ =
      (1 / (Y * (H : ℝ))) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        ‖∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ := by
    have hnorm_pull : ∀ n : ℕ, ‖(1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H,
          (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ =
        (1 / (H : ℝ)) * ‖∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ := fun n => by
      rw [show (1 / (H : ℝ) : ℂ) = (((1 / (H : ℝ) : ℝ) : ℂ)) by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp_rw [hnorm_pull, ← Finset.mul_sum]; ring
  rw [hpull]
  have happrox' : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (P₂ : ℝ) * (q : ℝ)) := by
    refine happrox.trans ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hP2_pos : (0 : ℝ) < (P₂ : ℝ) := by exact_mod_cast (by omega : 0 < P₂)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2PQ : 2 * (P₂ : ℝ) * (Q₀ : ℝ) ≤ (H : ℝ) := by exact_mod_cast h2PQ_le_H
    nlinarith
  have hq_gt_P2 : P₂ < q := lt_trans hP2_lt_Q0 hq_gt
  have hq_div_H : (q : ℝ) / (H : ℝ) ≤ 1 / (Q₀ : ℝ) := by
    have hQ0_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (by omega : 0 < Q₀)
    rw [div_le_div_iff₀ hH_rpos hQ0_pos, one_mul]
    have hmul : q * Q₀ ≤ H := by
      calc q * Q₀ ≤ (H / Q₀) * Q₀ := Nat.mul_le_mul_right Q₀ hq_le
        _ ≤ H := Nat.div_mul_le_self H Q₀
    exact_mod_cast hmul
  have hblock_unif : ∀ r ∈ Finset.range H,
      ‖∑ m ∈ Finset.Ioc ((⌊Y⌋₊ / H + 1) * H + r) ((⌊2 * Y⌋₊ / H) * H + r),
        (ArithmeticFunction.moebius m : ℂ) * c r ((m + (H - 1 - r)) / H) * bvExp ((m : ℝ) * α)‖ ≤
      (δ / 2) * Y := by
    intro r hr
    let N₁ := (⌊Y⌋₊ / H + 1) * H + r
    let N₂ := (⌊2 * Y⌋₊ / H) * H + r
    have hN12 : N₁ ≤ N₂ := by
      have h1 : (⌊Y⌋₊ / H + 1) * H ≤ ⌊Y⌋₊ + H := by
        rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ⌊Y⌋₊ H) H
      have h2 : (⌊Y⌋₊ / H + 1) ≤ ⌊2 * Y⌋₊ / H := (Nat.le_div_iff_mul_le hH_pos).mpr (by omega)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right H h2) r
    have hN2_le : (N₂ : ℝ) ≤ 2 * Y + (H : ℝ) := by
      have h1 : (⌊2 * Y⌋₊ / H) * H ≤ ⌊2 * Y⌋₊ := Nat.div_mul_le_self ⌊2 * Y⌋₊ H
      have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
      have hrH : r < H := Finset.mem_range.mp hr
      dsimp only [N₂]; push_cast
      have h1' : (((⌊2 * Y⌋₊ / H) * H : ℕ) : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast h1
      push_cast at h1'
      have hr' : (r : ℝ) ≤ (H : ℝ) := by exact_mod_cast hrH.le
      linarith
    have hN2_le3Y : (N₂ : ℝ) ≤ 3 * Y := by linarith
    have hlen : (N₂ : ℝ) - (N₁ : ℝ) ≤ 2 * Y := by
      have hN1_ge : Y ≤ (N₁ : ℝ) := by
        have h1 : ⌊Y⌋₊ < (⌊Y⌋₊ / H + 1) * H := by
          have := Nat.div_add_mod ⌊Y⌋₊ H; have := Nat.mod_lt ⌊Y⌋₊ hH_pos
          have : (⌊Y⌋₊ / H + 1) * H = H * (⌊Y⌋₊ / H) + H := by ring
          omega
        have h2 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
        have h1' : (⌊Y⌋₊ : ℝ) + 1 ≤ (((⌊Y⌋₊ / H + 1) * H : ℕ) : ℝ) := by exact_mod_cast h1
        dsimp only [N₁]; push_cast at h1' ⊢; linarith [Nat.cast_nonneg (α := ℝ) r]
      linarith
    have hbsz := bsz_block_weighted_minor_arc (hc r) (s := H - 1 - r) hP₁_ge2 hP12 hq_gt_P2 hH_pos hN12 hcop happrox' hM_pos
    have hS_le_P2 : (S.card : ℝ) ≤ (P₂ : ℝ) := by
      have : S.card ≤ (Finset.Icc 1 P₂).card := Finset.card_le_card fun p hp => by
        have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
      simpa using (show (S.card : ℝ) ≤ ((Finset.Icc 1 P₂).card : ℝ) by exact_mod_cast this)
    have hq_le_H : (q : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_trans hq_le (Nat.div_le_self H Q₀)
    have hK_leδY : K_const ≤ Y * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hY_geK
    have hL_nn : (0 : ℝ) ≤ (N₂ : ℝ) - (N₁ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hN12)
    exact hbsz.trans (bsz_three_terms_le hδ_pos hδ_le1 hY_ge16 hM_ge' (by exact_mod_cast hP₁_ge2) hP₁_gt
      (Nat.cast_nonneg _) hS_le_P2 (Nat.cast_nonneg _) hH_rpos (Nat.cast_nonneg _) hq_le_H
      (by exact_mod_cast (by omega : 0 < Q₀)) hq_div_H hhP2_nn hQ0_ge_raw hL_nn hlen
      (Nat.cast_nonneg _) hN2_le3Y hK_leY hK_leδY hK_S hK_P2)
  have hsum_blocks : ∑ r ∈ Finset.range H,
      ‖∑ m ∈ Finset.Ioc ((⌊Y⌋₊ / H + 1) * H + r) ((⌊2 * Y⌋₊ / H) * H + r),
        (ArithmeticFunction.moebius m : ℂ) * c r ((m + (H - 1 - r)) / H) * bvExp ((m : ℝ) * α)‖ ≤
      (H : ℝ) * ((δ / 2) * Y) := by
    calc _ ≤ ∑ _r ∈ Finset.range H, ((δ / 2) * Y) := Finset.sum_le_sum hblock_unif
      _ = (H : ℝ) * ((δ / 2) * Y) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbd_le : (4 * H * H : ℝ) ≤ (δ / 2) * (Y * (H : ℝ)) := by
    have h1 : 4 * (H : ℝ) ≤ (δ / 2) * Y := by
      have h2 : K_const ≤ Y * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hY_geK
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
      have h3 : 1000 * (H : ℝ) ^ 2 ≤ Y * δ ^ 2 := by linarith [hK_H]
      have hδsq_le : δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_right hδ_pos.le hδ_le1
      have h4 : Y * δ ^ 2 ≤ Y * δ := mul_le_mul_of_nonneg_left hδsq_le hY_pos.le
      have h5 : (H : ℝ) ≤ (H : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hH_rpos.le hH1
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hH_rpos.le
    calc (4 * H * H : ℝ) = 4 * (H : ℝ) * (H : ℝ) := by ring
      _ ≤ (δ / 2) * Y * (H : ℝ) := hmul
      _ = (δ / 2) * (Y * (H : ℝ)) := by ring
  calc (1 / (Y * (H : ℝ))) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          ‖∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖
      ≤ (1 / (Y * (H : ℝ))) * ((H : ℝ) * ((δ / 2) * Y) + (δ / 2) * (Y * (H : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = δ := by field_simp [hY_pos.ne', hH_rpos.ne']; ring

/-- **Headline Minor-Arc Averaged Short-Interval Bound for `μ` (`mrt_minor_arc_mu`):**
Purely elementary: for every `ε > 0`, there exist `Q₀, H₀ ≥ 1` such that for `H ≥ H₀`,
minor-arc `α` (`Q₀ < q ≤ H / Q₀`, `Nat.Coprime a.natAbs q`, `|α - a/q| ≤ Q₀ / (q H)`),
and large `Y ≥ Y₀(ε, H)`, the dyadic average of `‖(1/H) ∑_{h=1}^H μ(n+h) e(h α)‖` is `≤ ε`. -/
theorem mrt_minor_arc_mu {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ H₀ : ℕ, 1 ≤ Q₀ ∧ 1 ≤ H₀ ∧
      ∀ H : ℕ, H₀ ≤ H →
        ∃ Y₀ : ℝ, 16 ≤ Y₀ ∧
          ∀ Y : ℝ, Y₀ ≤ Y →
            ∀ (α : ℝ) (a : ℤ) (q : ℕ),
              Q₀ < q → q ≤ H / Q₀ → Nat.Coprime a.natAbs q →
              |α - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * (H : ℝ)) →
              (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
                ‖(1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H,
                  (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ ε := by
  let δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right ε 1
  have hδ_leε : δ ≤ ε := min_le_left ε 1
  obtain ⟨P₁, hP₁_ge2, hP₁_gt⟩ : ∃ P₁ : ℕ, 2 ≤ P₁ ∧ 4000 / δ ^ 2 < (P₁ : ℝ) - 1 := by
    refine ⟨⌈4000 / δ ^ 2⌉₊ + 2, by omega, ?_⟩
    have h := Nat.le_ceil (4000 / δ ^ 2)
    push_cast; linarith
  let B : ℝ := 4000 / δ ^ 2 + (P₁ : ℝ) + 30
  obtain ⟨P₂, hP12, hP2_ge4, hP2_exp⟩ :
      ∃ P₂ : ℕ, P₁ ≤ P₂ ∧ (4 : ℝ) ≤ (P₂ : ℝ) ∧ Real.exp (Real.exp B) ≤ (P₂ : ℝ) := by
    refine ⟨⌈Real.exp (Real.exp B)⌉₊ + P₁ + 4, by omega,
      by exact_mod_cast (by omega : 4 ≤ ⌈Real.exp (Real.exp B)⌉₊ + P₁ + 4), ?_⟩
    have := Nat.le_ceil (Real.exp (Real.exp B)); push_cast; linarith
  have hM_ge : 4000 / δ ^ 2 ≤ ∑ p ∈ (Finset.Icc P₁ P₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hm := (abs_le.mp (mertens_second_approx hP2_ge4)).1
    have hloglog : B ≤ Real.log (Real.log (P₂ : ℝ)) := by
      have h2 := Real.log_le_log (Real.exp_pos _) hP2_exp
      rw [Real.log_exp] at h2
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h3
    have hfl : ⌊(P₂ : ℝ)⌋₊ = P₂ := Nat.floor_natCast P₂
    rw [hfl] at hm
    have hsplit : ∑ p ∈ (Finset.Icc 1 P₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ (Finset.Icc 1 (P₁ - 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Finset.Icc P₁ P₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 => by
        rw [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega)]
      congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      by_cases hp : p.Prime <;> simp [hp]; omega
    have hsmall_le : ∑ p ∈ (Finset.Icc 1 (P₁ - 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ (P₁ : ℝ) := by
      calc _ ≤ ∑ _p ∈ (Finset.Icc 1 (P₁ - 1)).filter Nat.Prime, (1 : ℝ) :=
            Finset.sum_le_sum fun p hp => div_le_one_of_le₀
              (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1) (Nat.cast_nonneg p)
        _ = (((Finset.Icc 1 (P₁ - 1)).filter Nat.Prime).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((Finset.Icc 1 (P₁ - 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ (P₁ : ℝ) := by simp
    dsimp only [B] at hloglog; linarith
  obtain ⟨Q₀, H₀, hQ0, hH0, hmain⟩ := mrt_minor_arc_given_primes hδ_pos hδ_le1 P₁ P₂ hP₁_ge2 hP₁_gt hP12 hM_ge
  exact ⟨Q₀, H₀, hQ0, hH0, fun H hH => by
    obtain ⟨Y₀, hY₀, hbody⟩ := hmain H hH
    exact ⟨Y₀, hY₀, fun Y hY α a q h1 h2 h3 h4 => (hbody Y hY α a q h1 h2 h3 h4).trans hδ_leε⟩⟩

/-- Non-vacuity witness for `T3D_MR_MinorArcsFinal`. -/
example : ∃ Q₀ H₀ : ℕ, 1 ≤ Q₀ ∧ 1 ≤ H₀ ∧
    ∀ H : ℕ, H₀ ≤ H → ∃ Y₀ : ℝ, 16 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → ∀ (α : ℝ) (a : ℤ) (q : ℕ),
        Q₀ < q → q ≤ H / Q₀ → Nat.Coprime a.natAbs q →
        |α - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * (H : ℝ)) →
        (1 / Y) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          ‖(1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H,
            (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ (1 / 2 : ℝ) :=
  mrt_minor_arc_mu (by norm_num)

end HardGapBarrier1.ShellLowerBound
