/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.MultiShell.ComonotonicMoments

/-!
# Comonotonic Rearrangement `F_win*` Full-Space `k`-Scale Harper Compliance (`ComonotonicKScale`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
continuation of `ComonotonicMoments` for the ALL-IN Capstone (`785` Theorem 2A):
- `comonotonic_k_scale_harper_moment_bound`: full-space `v ∈ Set.Ioi 0` `k`-scale vertical Harper
  positive-moment compliance directly for the truncated extremal field `comonWinField L₂ u v (s j)`
  across ANY monotone scale tuple `0 < s 0 ≤ ⋯ ≤ s (k - 1)` (both all-window tuples with arbitrary
  `a j ≥ 0` and arbitrary scale tuples including scales `< L₂ - R` and `> L₂` with `1 ≤ a j` on
  active scales);
- `continuousOn_exp_comonProfile_s` & `continuous_inner_comon_integral`: 1D continuity and uniform
  `1/2`-Lipschitz continuity of the inner `s`-integral `v ↦ ∫ s in a..b, exp(comonProfile v s)`
  for `ComonotonicSharpLock`.
-/

set_option autoImplicit false

namespace BallotBessel.MultiShell

open scoped BigOperators Classical Topology
open Finset Real Filter MeasureTheory Set

noncomputable section

/-- **All `k`-Scale Vertical Harper Positive-Moment Compliance for Truncated `F_win*`
(`comonotonic_k_scale_harper_moment_bound`, `785` Thm. 2A(1)):**
Full-space `Set.Ioi 0` `k`-scale vertical Harper moment bound for `comonWinField L₂ u v (s j)` across
ANY monotone `0 < s 0 ≤ ⋯ ≤ s (k - 1)` (either all scales in `[L₂ - R, L₂]` with any `a j ≥ 0`, or
arbitrary scales including `< L₂ - R` and `> L₂` with `1 ≤ a j` on active scales). -/
theorem comonotonic_k_scale_harper_moment_bound {L₂ u : ℝ} {k : ℕ}
    (hL₂ : 0 < L₂) (hu : 0 < u) (hreg : 16 * L₂ ≤ u ^ 2) (hk : 1 ≤ k)
    (s : Fin k → ℝ) (hs_pos : 0 < s ⟨0, hk⟩) (hs_mono : Monotone s)
    (a : Fin k → ℝ) (ha : ∀ j : Fin k, 0 ≤ a j)
    (hcond : (∀ j : Fin k, s j ∈ Set.Icc (L₂ - comonWinRadius L₂ u) L₂) ∨
      (∀ j : Fin k, s j ∈ Set.Icc (L₂ - comonWinRadius L₂ u) L₂ → 1 ≤ a j)) :
    let A : Fin k → ℝ := fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin k => j ≤ i), a i
    let s0 : ℝ := s ⟨0, hk⟩
    ∫ v in Set.Ioi (0 : ℝ),
      Real.exp (2 * ∑ j : Fin k, a j * comonWinField L₂ u v (s j)) * Real.exp (-v) ≤
      (Real.exp (32 * A ⟨0, hk⟩) * (2 * Real.sqrt Real.pi * A ⟨0, hk⟩ + 2) + 1) *
        Real.exp ((A ⟨0, hk⟩ - 1) ^ 2 * s0 +
          ∑ j : Fin (k - 1),
            (A ⟨j.1 + 1, by omega⟩ - 1) ^ 2 * (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩)) := by
  intro A s0
  set R : ℝ := comonWinRadius L₂ u
  set W : Set ℝ := Set.Icc u (u + 10 * L₂ / u)
  set J : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => s j ∈ Set.Icc (L₂ - R) L₂)
  set f : ℝ → ℝ := fun v => Real.exp (2 * ∑ j : Fin k, a j * comonWinField L₂ u v (s j)) * Real.exp (-v)
  have hR_le : R ≤ L₂ / 2 := by
    dsimp only [R]; unfold comonWinRadius; rw [div_le_div_iff₀ (sq_pos_of_pos hu) (by norm_num)]; nlinarith
  have hA0_eq : A ⟨0, hk⟩ = ∑ i : Fin k, a i := by
    dsimp only [A]; refine Finset.sum_congr ?_ fun _ _ => rfl; ext i; simp [Fin.le_iff_val_le_val]
  have hA0_nn : 0 ≤ A ⟨0, hk⟩ := hA0_eq ▸ Finset.sum_nonneg fun i _ => ha i
  have hextra_nn : 0 ≤ ∑ j : Fin (k - 1),
      (A ⟨j.1 + 1, by omega⟩ - 1) ^ 2 * (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (hs_mono (Fin.mk_le_mk.mpr (Nat.le_succ j.1))))
  have hH_nn : 0 ≤ (A ⟨0, hk⟩ - 1) ^ 2 * s0 +
      ∑ j : Fin (k - 1), (A ⟨j.1 + 1, by omega⟩ - 1) ^ 2 * (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) :=
    add_nonneg (mul_nonneg (sq_nonneg _) hs_pos.le) hextra_nn
  have hint_e : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Set.Ioi (0 : ℝ)) volume := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (0 : ℝ)
  have hint_e_val : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) = 1 := by
    have h1 := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (0 : ℝ)
    simp only [neg_one_mul, neg_zero, Real.exp_zero, div_neg, div_one, neg_neg] at h1; exact h1
  have hmeas_f : Measurable f := by
    have hmw : ∀ j : Fin k, Measurable (fun v : ℝ => comonWinField L₂ u v (s j)) := fun j => by
      by_cases hj : s j ∈ Set.Icc (L₂ - R) L₂
      · have hrew : (fun v : ℝ => comonWinField L₂ u v (s j)) =
            fun v => if v ∈ W then comonProfile v (s j) else 0 := by
          ext v; simp only [comonWinField, R, W, hj, true_and]
        rw [hrew]; exact Measurable.ite measurableSet_Icc (by unfold comonProfile; fun_prop : Continuous _).measurable measurable_const
      · have hrew : (fun v : ℝ => comonWinField L₂ u v (s j)) = fun _ => 0 := by
          ext v; simp only [comonWinField, R, hj, false_and, ↓reduceIte]
        rw [hrew]; exact measurable_const
    exact (Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum _ fun j _ => measurable_const.mul (hmw j)))).mul (Real.measurable_exp.comp measurable_neg)
  by_cases hJ_ne : J.Nonempty
  · set j₀ : Fin k := J.min' hJ_ne
    have hj₀_mem : j₀ ∈ J := Finset.min'_mem J hJ_ne
    have hj₀_win : s j₀ ∈ Set.Icc (L₂ - R) L₂ := (Finset.mem_filter.mp hj₀_mem).2
    have hsj₀_pos : 0 < s j₀ := by linarith [hj₀_win.1]
    set B₀ : ℝ := ∑ j ∈ J, a j
    have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun j _ => ha j
    have hB₀_le_A0 : B₀ ≤ A ⟨0, hk⟩ := by
      rw [hA0_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ => ha j
    have h1sc := comonotonic_one_scale_moment_bound hsj₀_pos hB₀_nn
    set H : ℝ → ℝ := fun v => Real.exp (32 * B₀) * (Real.exp (2 * B₀ * comonProfile v (s j₀)) * Real.exp (-v)) + Real.exp (-v)
    have hH_int : IntegrableOn H (Set.Ioi (0 : ℝ)) volume := (h1sc.1.const_mul _).add hint_e
    have hf_le_H : ∀ v : ℝ, f v ≤ H v := fun v => by
      by_cases hv : v ∈ W
      · have hv_nn : 0 ≤ v := le_trans hu.le hv.1
        have hv_le : v ≤ 2 * u := by linarith [hv.2, (div_le_iff₀ hu).mpr (by nlinarith : 10 * L₂ ≤ u * u)]
        have hsum_J : ∑ j : Fin k, a j * comonWinField L₂ u v (s j) = ∑ j ∈ J, a j * comonProfile v (s j) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => s j ∈ Set.Icc (L₂ - R) L₂)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬s j ∈ Set.Icc (L₂ - R) L₂),
              a j * comonWinField L₂ u v (s j) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              simp only [comonWinField, R, (Finset.mem_filter.mp hj).2, false_and, ↓reduceIte, mul_zero]
          rw [hzero, add_zero]
          exact Finset.sum_congr rfl fun j hj => by
            simp only [comonWinField, R, W, (Finset.mem_filter.mp hj).2, hv, and_self, ↓reduceIte]
        have hinc : ∀ j ∈ J, comonProfile v (s j) ≤ comonProfile v (s j₀) + 16 := fun j hj => by
          have hsj : s j₀ ≤ s j := hs_mono (Finset.min'_le J j hj)
          have hgap : s j - s j₀ ≤ R := by linarith [(Finset.mem_filter.mp hj).2.2, hj₀_win.1]
          have h1 := comonotonic_profile_increment_le hsj₀_pos hsj hv_nn
          have hfrac : v ^ 2 / (8 * (s j₀) ^ 2) ≤ 4 * u ^ 2 / (2 * L₂ ^ 2) :=
            (div_le_div_of_nonneg_right (by nlinarith : v ^ 2 ≤ 4 * u ^ 2) (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hj₀_win.1]))
          have h2 : (v ^ 2 / (8 * (s j₀) ^ 2)) * (s j - s j₀) ≤ 16 :=
            (mul_le_mul hfrac hgap (sub_nonneg.mpr hsj) (by positivity)).trans_eq
              (by dsimp only [R]; unfold comonWinRadius; field_simp [hL₂.ne', hu.ne']; ring)
          linarith
        have hsum_le : ∑ j ∈ J, a j * comonProfile v (s j) ≤ B₀ * comonProfile v (s j₀) + 16 * B₀ := by
          calc ∑ j ∈ J, a j * comonProfile v (s j)
              ≤ ∑ j ∈ J, a j * (comonProfile v (s j₀) + 16) :=
                Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hinc j hj) (ha j)
            _ = B₀ * comonProfile v (s j₀) + 16 * B₀ := by rw [← Finset.sum_mul]; ring
        have hmain : f v ≤ Real.exp (32 * B₀) * (Real.exp (2 * B₀ * comonProfile v (s j₀)) * Real.exp (-v)) := by
          dsimp only [f]; rw [hsum_J]
          calc Real.exp (2 * ∑ j ∈ J, a j * comonProfile v (s j)) * Real.exp (-v)
              ≤ Real.exp (32 * B₀ + 2 * B₀ * comonProfile v (s j₀)) * Real.exp (-v) :=
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
            _ = _ := by rw [Real.exp_add, mul_assoc]
        linarith [Real.exp_pos (-v)]
      · have hf_eq : f v = Real.exp (-v) := by
          dsimp only [f]
          have h0 : ∑ j : Fin k, a j * comonWinField L₂ u v (s j) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp only [comonWinField, W, hv, and_false, ↓reduceIte, mul_zero]
          rw [h0, mul_zero, Real.exp_zero, one_mul]
        rw [hf_eq]; dsimp only [H]; linarith [mul_pos (Real.exp_pos (32 * B₀))
          (mul_pos (Real.exp_pos (2 * B₀ * comonProfile v (s j₀))) (Real.exp_pos (-v)))]
    have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume :=
      hH_int.mono' hmeas_f.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (by dsimp only [f]; positivity)]; exact hf_le_H v)
    have hexp_le : (B₀ - 1) ^ 2 * s j₀ ≤ (A ⟨0, hk⟩ - 1) ^ 2 * s0 +
        ∑ j : Fin (k - 1), (A ⟨j.1 + 1, by omega⟩ - 1) ^ 2 * (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) := by
      rcases hcond with hall | hge1
      · have hJ_univ : J = Finset.univ := Finset.filter_true_of_mem fun j _ => hall j
        have hj₀_eq : j₀ = ⟨0, hk⟩ := le_antisymm
          (Finset.min'_le J ⟨0, hk⟩ (by rw [hJ_univ]; exact Finset.mem_univ _)) (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hB_eq : B₀ = A ⟨0, hk⟩ := by dsimp only [B₀]; rw [hJ_univ, hA0_eq]
        rw [hj₀_eq, hB_eq]; linarith
      · have hB₀_ge1 : 1 ≤ B₀ := (hge1 j₀ hj₀_win).trans (Finset.single_le_sum (fun j _ => ha j) hj₀_mem)
        have hsq_le : ∀ m : Fin k, m ≤ j₀ → (B₀ - 1) ^ 2 ≤ (A m - 1) ^ 2 := fun m hm => by
          have hB_le_Am : B₀ ≤ A m := Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.trans (Finset.min'_le J i hi)⟩) (fun i _ _ => ha i)
          nlinarith
        have htele : ∀ n : ℕ, (hn : n < k) → s ⟨n, hn⟩ = s0 +
            ∑ j ∈ Finset.univ.filter (fun j : Fin (k - 1) => j.1 < n),
              (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) := by
          intro n hn; induction n with
          | zero => simp [s0]
          | succ m ih =>
            have hflt : Finset.univ.filter (fun j : Fin (k - 1) => j.1 < m + 1) =
                insert ⟨m, by omega⟩ (Finset.univ.filter (fun j : Fin (k - 1) => j.1 < m)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            rw [hflt, Finset.sum_insert (by simp), add_left_comm, ← ih (by omega)]; ring
        rw [show s j₀ = s ⟨j₀.1, j₀.2⟩ from rfl, htele j₀.1 j₀.2, mul_add, Finset.mul_sum]
        have h1 := mul_le_mul_of_nonneg_right (hsq_le ⟨0, hk⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))) hs_pos.le
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (k - 1) => j.1 < j₀.1),
              (B₀ - 1) ^ 2 * (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) ≤
            ∑ j : Fin (k - 1), (A ⟨j.1 + 1, by omega⟩ - 1) ^ 2 * (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) :=
          (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
            (hsq_le ⟨j.1 + 1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Finset.mem_filter.mp hj).2)))
            (sub_nonneg.mpr (hs_mono (Fin.mk_le_mk.mpr (Nat.le_succ j.1))))).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
              mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hs_mono (Fin.mk_le_mk.mpr (Nat.le_succ j.1)))))
        linarith
    have hcoeff_le : Real.exp (32 * B₀) * (2 * Real.sqrt Real.pi * B₀ + 2) ≤
        Real.exp (32 * A ⟨0, hk⟩) * (2 * Real.sqrt Real.pi * A ⟨0, hk⟩ + 2) :=
      mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (by nlinarith [Real.sqrt_nonneg Real.pi]) (by positivity) (Real.exp_pos _).le
    calc ∫ v in Set.Ioi (0 : ℝ), f v ≤ ∫ v in Set.Ioi (0 : ℝ), H v :=
          MeasureTheory.setIntegral_mono_on hf_int hH_int measurableSet_Ioi fun v _ => hf_le_H v
      _ = Real.exp (32 * B₀) * (∫ v in Set.Ioi (0 : ℝ), Real.exp (2 * B₀ * comonProfile v (s j₀)) * Real.exp (-v)) + 1 := by
          dsimp only [H]; rw [MeasureTheory.integral_add (h1sc.1.const_mul _) hint_e, MeasureTheory.integral_const_mul, hint_e_val]
      _ ≤ Real.exp (32 * B₀) * ((2 * Real.sqrt Real.pi * B₀ + 2) * Real.exp ((B₀ - 1) ^ 2 * s j₀)) + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left h1sc.2.1 (Real.exp_pos _).le) le_rfl
      _ = Real.exp (32 * B₀) * (2 * Real.sqrt Real.pi * B₀ + 2) * Real.exp ((B₀ - 1) ^ 2 * s j₀) + 1 := by ring
      _ ≤ Real.exp (32 * A ⟨0, hk⟩) * (2 * Real.sqrt Real.pi * A ⟨0, hk⟩ + 2) *
            Real.exp ((A ⟨0, hk⟩ - 1) ^ 2 * s0 +
              ∑ j : Fin (k - 1), (A ⟨j.1 + 1, by omega⟩ - 1) ^ 2 * (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩)) +
            1 * Real.exp ((A ⟨0, hk⟩ - 1) ^ 2 * s0 +
              ∑ j : Fin (k - 1), (A ⟨j.1 + 1, by omega⟩ - 1) ^ 2 * (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩)) :=
          add_le_add (mul_le_mul hcoeff_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity))
            (by rw [one_mul]; exact Real.one_le_exp hH_nn)
      _ = _ := by ring
  · have hf_eq : ∀ v : ℝ, f v = Real.exp (-v) := fun v => by
      dsimp only [f]
      have h0 : ∑ j : Fin k, a j * comonWinField L₂ u v (s j) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hj : ¬s j ∈ Set.Icc (L₂ - R) L₂ := fun h => hJ_ne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          simp only [comonWinField, R, hj, false_and, ↓reduceIte, mul_zero]
      rw [h0, mul_zero, Real.exp_zero, one_mul]
    rw [show ∫ v in Set.Ioi (0 : ℝ), f v = ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) from
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ => hf_eq v, hint_e_val]
    have hpre1 : 1 ≤ Real.exp (32 * A ⟨0, hk⟩) * (2 * Real.sqrt Real.pi * A ⟨0, hk⟩ + 2) + 1 := by
      have : 0 ≤ Real.exp (32 * A ⟨0, hk⟩) * (2 * Real.sqrt Real.pi * A ⟨0, hk⟩ + 2) := by positivity
      linarith
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul hpre1 (Real.one_le_exp hH_nn) zero_le_one (by positivity)

/-- 1D continuity of `s ↦ exp(comonProfile v s)` on `[a, b]` for `0 ≤ a`. -/
lemma continuousOn_exp_comonProfile_s (v a b : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (fun s : ℝ => Real.exp (comonProfile v s)) (Set.Icc a b) := by
  have hlog : ContinuousOn (fun s : ℝ => Real.log (s + 1)) (Set.Icc a b) :=
    ContinuousOn.log (continuousOn_id.add continuousOn_const) fun s hs => by
      have : 0 ≤ s := ha.trans hs.1; linarith
  have hw : ContinuousOn (fun s : ℝ => v - (1 / 2 : ℝ) * Real.log (s + 1)) (Set.Icc a b) :=
    continuousOn_const.sub (continuousOn_const.mul hlog)
  have hmax : ContinuousOn (fun s : ℝ => max (0 : ℝ) (v - (1 / 2 : ℝ) * Real.log (s + 1))) (Set.Icc a b) := by
    have heq : (fun s : ℝ => max (0 : ℝ) (v - (1 / 2 : ℝ) * Real.log (s + 1))) =
        fun s => ((v - (1 / 2 : ℝ) * Real.log (s + 1)) + |v - (1 / 2 : ℝ) * Real.log (s + 1)|) / 2 := by
      ext s; rw [max_def_lt]; split_ifs with h
      · rw [abs_of_pos h]; ring
      · rw [abs_of_nonpos (le_of_not_gt h)]; ring
    rw [heq]; exact (hw.add hw.abs).div_const 2
  unfold comonProfile
  exact ContinuousOn.rexp (ContinuousOn.sub (ContinuousOn.sqrt
    (ContinuousOn.add (continuousOn_id.pow 2) (ContinuousOn.mul continuousOn_id hmax))) continuousOn_id)

/-- Continuity of the inner `s`-integral `v ↦ ∫ s in a..b, exp(comonProfile v s)` for `0 ≤ a ≤ b`,
via the uniform `1/2`-Lipschitz bound `|y*(v₁, s) - y*(v₂, s)| ≤ |v₁ - v₂| / 2`. -/
lemma continuous_inner_comon_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Continuous (fun v : ℝ => ∫ s in a..b, Real.exp (comonProfile v s)) := by
  have hlip : ∀ v₁ v₂ s : ℝ, 0 ≤ s → |comonProfile v₁ s - comonProfile v₂ s| ≤ |v₁ - v₂| / 2 := by
    intro v₁ v₂ s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · unfold comonProfile; simp; positivity
    · set c : ℝ := (1 / 2 : ℝ) * Real.log (s + 1)
      set w₁ : ℝ := max 0 (v₁ - c)
      set w₂ : ℝ := max 0 (v₂ - c)
      have hw_lip : |w₁ - w₂| ≤ |v₁ - v₂| := by
        dsimp only [w₁, w₂]
        rw [max_comm 0 (v₁ - c), max_comm 0 (v₂ - c)]
        simpa [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (v₁ - c) (v₂ - c) (0 : ℝ)
      set r₁ : ℝ := Real.sqrt (s ^ 2 + s * w₁)
      set r₂ : ℝ := Real.sqrt (s ^ 2 + s * w₂)
      have hr₁ : s ≤ r₁ := calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
        _ ≤ r₁ := Real.sqrt_le_sqrt (by nlinarith [le_max_left (0 : ℝ) (v₁ - c)])
      have hr₂ : s ≤ r₂ := calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
        _ ≤ r₂ := Real.sqrt_le_sqrt (by nlinarith [le_max_left (0 : ℝ) (v₂ - c)])
      have hden_pos : 0 < r₁ + r₂ := by linarith
      have hsq1 : r₁ ^ 2 = s ^ 2 + s * w₁ := Real.sq_sqrt (by nlinarith [le_max_left (0 : ℝ) (v₁ - c)])
      have hsq2 : r₂ ^ 2 = s ^ 2 + s * w₂ := Real.sq_sqrt (by nlinarith [le_max_left (0 : ℝ) (v₂ - c)])
      have hdiff : comonProfile v₁ s - comonProfile v₂ s = s * (w₁ - w₂) / (r₁ + r₂) := by
        unfold comonProfile; rw [eq_div_iff hden_pos.ne']
        have : (r₁ - s - (r₂ - s)) * (r₁ + r₂) = r₁ ^ 2 - r₂ ^ 2 := by ring
        change (r₁ - s - (r₂ - s)) * (r₁ + r₂) = _; rw [this, hsq1, hsq2]; ring
      rw [hdiff, abs_div, abs_mul, abs_of_pos hs_pos, abs_of_pos hden_pos]
      calc s * |w₁ - w₂| / (r₁ + r₂) ≤ s * |w₁ - w₂| / (2 * s) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = |w₁ - w₂| / 2 := by field_simp [hs_pos.ne']
        _ ≤ |v₁ - v₂| / 2 := by linarith
  have hle_half : ∀ v s : ℝ, 0 ≤ s → comonProfile v s ≤ max 0 v / 2 := fun v s hs => by
    have h0 : comonProfile 0 s = 0 := by
      unfold comonProfile
      have hlog : 0 ≤ Real.log (s + 1) := Real.log_nonneg (by linarith)
      rw [max_eq_left (by linarith), mul_zero, add_zero, Real.sqrt_sq hs, sub_self]
    by_cases hv : 0 ≤ v
    · have h1 := hlip v 0 s hs; rw [h0, sub_zero, sub_zero, abs_of_nonneg hv] at h1
      rw [max_eq_right hv]; exact (le_abs_self _).trans h1
    · unfold comonProfile
      have hlog : 0 ≤ Real.log (s + 1) := Real.log_nonneg (by linarith)
      rw [max_eq_left (by linarith), mul_zero, add_zero, Real.sqrt_sq hs, sub_self,
        max_eq_left (le_of_not_ge hv)]; norm_num
  have hexp_lip_ord : ∀ {x y M : ℝ}, x ≤ y → y ≤ M → Real.exp y - Real.exp x ≤ Real.exp M * (y - x) :=
    fun {x y M} hxy hyM => by
      have h1 : 1 - Real.exp (x - y) ≤ y - x := by linarith [Real.add_one_le_exp (x - y)]
      calc Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (x - y)) := by
            rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
        _ ≤ Real.exp M * (y - x) := mul_le_mul (Real.exp_le_exp.mpr hyM) h1
            (by linarith [Real.exp_le_one_iff.mpr (sub_nonpos.mpr hxy)]) (Real.exp_pos _).le
  have hexp_lip : ∀ y₁ y₂ M : ℝ, y₁ ≤ M → y₂ ≤ M → |Real.exp y₁ - Real.exp y₂| ≤ Real.exp M * |y₁ - y₂| :=
    fun y₁ y₂ M h1 h2 => by
      rcases le_total y₁ y₂ with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)), neg_sub,
          abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; exact hexp_lip_ord hle h2
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)), abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hexp_lip_ord hle h1
  rw [continuous_iff_continuousAt]
  intro v₀; rw [Metric.continuousAt_iff]; intro ε hε
  set K : ℝ := Real.exp ((|v₀| + 1) / 2) * (b - a + 1)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK_pos), fun v hv => ?_⟩
  rw [Real.dist_eq]
  have hv_lt1 : |v - v₀| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le hv (min_le_left _ _)
  have hv_ltK : |v - v₀| < ε / K := by simpa [Real.dist_eq] using lt_of_lt_of_le hv (min_le_right _ _)
  have hi_of : ∀ w : ℝ, IntervalIntegrable (fun s => Real.exp (comonProfile w s)) volume a b := fun w =>
    (continuousOn_exp_comonProfile_s w a b ha).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_sub (hi_of v) (hi_of v₀)]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun s => Real.exp (comonProfile v s) - Real.exp (comonProfile v₀ s))
    (C := Real.exp ((|v₀| + 1) / 2) * (|v - v₀| / 2)) fun s hs => by
      rw [Set.uIoc_of_le hab] at hs
      have hs_nn : 0 ≤ s := ha.trans hs.1.le
      rw [Real.norm_eq_abs]
      have hv_le : max 0 v / 2 ≤ (|v₀| + 1) / 2 := by
        have := (abs_lt.mp hv_lt1).2
        have := le_abs_self v₀
        have : max 0 v ≤ |v₀| + 1 := max_le (by positivity) (by linarith)
        linarith
      have hv₀_le : max 0 v₀ / 2 ≤ (|v₀| + 1) / 2 := by
        have : max 0 v₀ ≤ |v₀| + 1 := max_le (by positivity) (by linarith [le_abs_self v₀])
        linarith
      exact (hexp_lip _ _ ((|v₀| + 1) / 2) ((hle_half v s hs_nn).trans hv_le)
        ((hle_half v₀ s hs_nn).trans hv₀_le)).trans
        (mul_le_mul_of_nonneg_left (hlip v v₀ s hs_nn) (Real.exp_pos _).le)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hbd
  have hba : b - a ≤ b - a + 1 := by linarith
  calc |∫ s in a..b, (Real.exp (comonProfile v s) - Real.exp (comonProfile v₀ s))|
      ≤ Real.exp ((|v₀| + 1) / 2) * (|v - v₀| / 2) * (b - a) := hbd
    _ ≤ Real.exp ((|v₀| + 1) / 2) * |v - v₀| * (b - a + 1) := by
        have : |v - v₀| / 2 ≤ |v - v₀| := by linarith [abs_nonneg (v - v₀)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le) hba
          (sub_nonneg.mpr hab) (by positivity)
    _ = K * |v - v₀| := by dsimp only [K]; ring
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hv_ltK hK_pos
    _ = ε := mul_div_cancel₀ _ hK_pos.ne'

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: full-space `Ioi 0` `2`-scale vertical Harper moment compliance for
`comonWinField 100 40` on a scale tuple crossing the window boundary (`s 0 = 10 < 50 = L₂ - R`,
`s 1 = 80 ∈ [50, 100]`) with weights `a = ![1, 1]`. -/
example :
    let s : Fin 2 → ℝ := ![10, 80]
    let a : Fin 2 → ℝ := ![1, 1]
    let A : Fin 2 → ℝ := fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => j ≤ i), a i
    ∫ v in Set.Ioi (0 : ℝ),
      Real.exp (2 * ∑ j : Fin 2, a j * comonWinField 100 40 v (s j)) * Real.exp (-v) ≤
      (Real.exp (32 * A ⟨0, by omega⟩) * (2 * Real.sqrt Real.pi * A ⟨0, by omega⟩ + 2) + 1) *
        Real.exp ((A ⟨0, by omega⟩ - 1) ^ 2 * s ⟨0, by omega⟩ +
          ∑ j : Fin (2 - 1),
            (A ⟨j.1 + 1, by omega⟩ - 1) ^ 2 * (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩)) := by
  refine comonotonic_k_scale_harper_moment_bound (L₂ := 100) (u := 40) (k := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ![10, 80] (by norm_num) ?_ ![1, 1] ?_ (Or.inr ?_)
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num
  · intro j; fin_cases j <;> norm_num
  · intro j _; fin_cases j <;> norm_num

end BallotBessel.MultiShell
