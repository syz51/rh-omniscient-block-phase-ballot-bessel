/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`zeta23/Zeta23/Assembly.lean`).
Local modifications: surgical extraction of `N_add`, `tendsto_Tl_atTop`, and `eventually_N_ge`
decoupling `ThmE.MainTermChi` and `XiPrime.ExplicitFormula.ZeroFree` from the full `Assembly` layer.
-/
import FormalMath.Zeta23.Defs.Core
import FormalMath.Zeta23.Hypotheses.Core

open Real Filter Set

namespace Zeta23
namespace Assembly

noncomputable def c₀ : ℝ := 2 * Real.log 2 - 1

lemma c₀_pos : 0 < c₀ := by
  have := Real.log_two_gt_d9; unfold c₀; linarith

lemma ell1_eq (T : ℝ) : ell1 T = l T + c₀ := by simp only [ell1, c₀]; ring

lemma tendsto_l_atTop : Tendsto l atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))

lemma eventually_l_pos : ∀ᶠ T in atTop, 0 < l T := tendsto_l_atTop.eventually_gt_atTop 0

lemma log_eq_l_add {T : ℝ} (hT : 0 < T) : Real.log T = l T + Real.log (2 * π) := by
  rw [l, Real.log_div hT.ne' (by positivity)]; ring

lemma eventually_log_le_two_l : ∀ᶠ T in atTop, Real.log T ≤ 2 * l T := by
  filter_upwards [tendsto_l_atTop.eventually_ge_atTop (Real.log (2 * π)), eventually_gt_atTop 0]
    with T h1 h2
  rw [log_eq_l_add h2]; linarith

lemma eventually_log_nonneg : ∀ᶠ T in atTop, 0 ≤ Real.log T :=
  Real.tendsto_log_atTop.eventually_ge_atTop 0

/-- `T l(T) → ∞`. -/
lemma tendsto_Tl_atTop : Tendsto (fun T => T * l T) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_l_atTop

/-- H-RvM ⇒ `N(T,2T) ≥ T l /(4π)` eventually. -/
lemma eventually_N_ge (Z : ZeroConfig) (hR : RiemannVonMangoldt Z) :
    ∀ᶠ T in atTop, T * l T / (4 * π) ≤ (Z.N T (2 * T) : ℝ) := by
  obtain ⟨C, T₀, h⟩ := hR.main
  filter_upwards [eventually_ge_atTop T₀, eventually_log_le_two_l, eventually_log_nonneg,
    eventually_l_pos, eventually_ge_atTop (16 * π * |C|), eventually_ge_atTop 0]
    with T hT hlog hlog0 hl hTC hT0
  have h1 := (abs_le.mp (h T hT)).1
  have hc := c₀_pos
  have hℓ : l T ≤ ell1 T := by rw [ell1_eq]; linarith
  have h2 : -(C * Real.log T) ≥ -(|C| * (2 * l T)) := by
    have : C * Real.log T ≤ |C| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self C) hlog0
    nlinarith [abs_nonneg C]
  have h3 : T / (2 * π) * l T ≤ T / (2 * π) * ell1 T :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h4 : 2 * |C| * l T ≤ T * l T / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg C, Real.pi_pos]
  have : T / (2 * π) * l T = 2 * (T * l T / (4 * π)) := by ring
  linarith

section Additivity
variable (Z : ZeroConfig)

lemma window_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Z.window a c = Z.window a b ∪ Z.window b c := by
  ext ρ
  simp only [ZeroConfig.window, mem_inter_iff, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨h, h1, h2⟩
    by_cases hb : ρ.im ≤ b
    · exact Or.inl ⟨h, h1, hb⟩
    · exact Or.inr ⟨h, lt_of_not_ge hb, h2⟩
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    · exact ⟨h, h1, h2.trans hbc⟩
    · exact ⟨h, lt_of_le_of_lt hab h1, h2⟩

lemma window_disjoint (a b c : ℝ) : Disjoint (Z.window a b) (Z.window b c) := by
  rw [Set.disjoint_left]
  rintro ρ ⟨_, _, h2⟩ ⟨_, h1, _⟩
  exact absurd h1 (not_lt.2 h2)

/-- Interval additivity of `N` (with multiplicity). -/
theorem N_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : Z.N a c = Z.N a b + Z.N b c := by
  unfold ZeroConfig.N
  rw [window_union Z hab hbc, finsum_mem_union (window_disjoint Z a b c)
    (Z.finite_window a b) (Z.finite_window b c)]

end Additivity

end Assembly
end Zeta23

/-- Module export witness: `Zeta23.Assembly.N_add` is well-typed in the ported environment. -/
example := @Zeta23.Assembly.N_add
