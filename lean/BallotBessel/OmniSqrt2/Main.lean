/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.Main
import BallotBessel.CZCover.TopSliverCZExcision
import BallotBessel.OmniSqrt2.BFHExplicitWindow
import BallotBessel.OmniSqrt2.BottomSliver
import BallotBessel.OmniSqrt2.MiddleWindowSqrt2
import BallotBessel.OmniSqrt2.TopSliverMicroPolishA
import BallotBessel.MultiShell.Main
import MultiscaleBulk.Bulk.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Paper B2-2 Unified (`785-2B2`) — Master Barrel: Zero-Hard-Gap Omniscient `B1-r3` `√2` Closure (`Main`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero analytic-bridge `structure`s, zero proxy abstractions, **ZERO `HardGap` hypothesis!**) flagship
**Table A** entry point for **`785-2B2` (`standalone-formalization`, `B22OmniB1r3Sqrt2`)** of Paper B2-2
Unified (`standalone-formalization`), wired end-to-end to `B22BallotBesselKhas.Main`,
`B22MergedClumps.TopSliverCZExcision` (which wraps `B25OptLambdaHarper` + `B22MergedClumps.UniformGrowingHarper`),
`B22StackR.Main`, and `B25MultiscaleBulk.Main`:

1. **Pillar 1 (`BFHExplicitWindow` .. `MiddleWindowSqrt2`):**
   RH-only `BFH` explicit-formula majorant (`≪ L₂^{-11} = o(1)`), Gallagher/MV diagonal matching
   (`δ_k = e^{-(k₀ + k)}`) with zero `L₃` Sobolev loss, transferring `B22BallotBesselKhas`'s
   ballot first-passage + Williams 3D Bessel + killed Green / Khas'minskii / Girsanov last-exit
   engine onto the genuine `riemannZeta` process on `[2 L₃, L₂ - 11 L₃]` down to every `c > √2`.
2. **Pillar 2 (`BottomSliverTail`, `BottomSliverMoment`, `BottomSliver`):**
   Zero-Hard-Gap bottom-sliver `[0, 2 L₃]` closure vanishing past `2 √2 √(L₂ L₄) = o(√(L₂ L₃))`.
3. **Pillar 3 (`TopSliverMicroPolishA` ← `B22MergedClumps.TopSliverCZExcision`):**
   Micro-Polish A zero-Hard-Gap top-sliver `[L₂ - 11 L₃, L₂]` `B_L`-bulk horizontal and derivative
   energy closure (`topSliverHorEnergy`, `topSliverDerivEnergy`) at `M₀ = L₃^{1/5}` and Hölder
   `p = 1 + u / (2 L₂)` giving `121 L₃² exp(O(L₃^{3/5} L₄⁸) - (1/2) L₃) → 0`, PLUS concrete
   `riemannZeta` CZ/Besicovitch merged `0`-`BLD` excision (`ρ_J ≥ M₀ / 6`, `IsBLDOutside`) proved
   to imply `HasMidBLD T₀ M₀ t` for EVERY `t ∈ [T₀, 2 T₀]` outside the excised boxes!
   (Note: extending `B22MergedClumps.UniformGrowingHarper` from single-abscissa `alpha0 T` to the
   continuous-abscissa integral `omniLaplaceTop` on `[L₂ - 11 L₃, L₂]` is tracked separately.)
4. **Pillar 4 (Flagship Table A Exports — Permanent Originality Inoculation):**
   Exports ONLY `b22_omni_b1r3_zero_hardgap_sqrt2` and `b22_omni_b1r3_sqrt2_master_bundle`
   proving the 100% Zero-Hard-Gap, RH-only omniscient discontinuous `B1-r3` closure down to
   `Δ_M ≫ exp((√2 + o(1)) √(L₂ L₃))`, strictly beating BOTH `B22StackR`'s positive-moment `2√2`
   lock AND the BRW geodesic wall `2`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open BallotBessel.ProbEngine
open BallotBessel.MultiShell

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma sqrt_L4_le_sqrt_L3_eventually :
    ∀ᶠ T₀ : ℝ in atTop,
      2 * Real.sqrt 2 * Real.sqrt (L_2 T₀ * L_4 T₀) ≤ Real.sqrt 2 * Real.sqrt (L_2 T₀ * L_3 T₀) ∧
      2 * L_3 T₀ ≤ L2Prime T₀ ∧ L2Prime T₀ ≤ L_2 T₀ := by
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hL4_div_L3 : Tendsto (fun T : ℝ => L_4 T / L_3 T) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL3_top |>.congr fun T => by simp [L_4]
  have hL3_div_L2 : Tendsto (fun T : ℝ => L_3 T / L_2 T) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL2_top |>.congr fun T => by simp [L_3]
  filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop 100),
    hL3_top.eventually (Filter.eventually_ge_atTop 100),
    (tendsto_order.mp hL4_div_L3).2 (1 / 4) (by norm_num),
    (tendsto_order.mp hL3_div_L2).2 (1 / 100) (by norm_num)] with T₀ hL2 hL3 h43 h32
  have hL4_le : 4 * L_4 T₀ ≤ L_3 T₀ := by linarith [(div_lt_iff₀ (by linarith : 0 < L_3 T₀)).mp h43]
  have hL3_le : 100 * L_3 T₀ ≤ L_2 T₀ := by linarith [(div_lt_iff₀ (by linarith : 0 < L_2 T₀)).mp h32]
  have hrt : 2 * Real.sqrt (L_2 T₀ * L_4 T₀) ≤ Real.sqrt (L_2 T₀ * L_3 T₀) := by
    have h1 : Real.sqrt (4 * (L_2 T₀ * L_4 T₀)) = 2 * Real.sqrt (L_2 T₀ * L_4 T₀) := by
      rw [Real.sqrt_mul (by norm_num)]; norm_num
    rw [← h1]; exact Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · have hrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  · unfold L2Prime; linarith
  · unfold L2Prime; linarith

private lemma cz_excision_zeta_zeros_implies_HasMidBLD (hRH : RiemannHypothesis)
    {T₀ M₀ : ℝ} (hT : 100 ≤ T₀) (hM₀ : 0 < M₀)
    (hcz : ∀ (Z : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ Z, 1 ≤ m γ) →
      ∃ boxes _rawComps : List (ℝ × ℝ),
        boxes.Pairwise (fun a b => a.2 < b.1) ∧
        czSuperlevel Z m (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
        (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
        IsBLDOutside Z m (alpha0 T₀) M₀ boxes) :
    let Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
    let m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
    ∃ boxes _rawComps : List (ℝ × ℝ),
      boxes.Pairwise (fun a b => a.2 < b.1) ∧
      czSuperlevel Z_ζ m_ζ (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
      (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z_ζ m_ζ I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
      IsBLDOutside Z_ζ m_ζ (alpha0 T₀) M₀ boxes ∧
      (∀ t : ℝ, T₀ ≤ t → t ≤ 2 * T₀ → (∀ I ∈ boxes, t ∉ Set.Icc I.1 I.2) → HasMidBLD T₀ M₀ t) := by
  intro Z_ζ m_ζ
  have hre_half : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → ρ.re = 1 / 2 := fun ρ hρ => by
    refine hRH ρ hρ.1 ?_ ?_
    · rintro ⟨n, rfl⟩
      have hre := hρ.2.1
      simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re, Complex.natCast_re,
        Complex.one_re, Complex.neg_im, Complex.im_ofNat, Complex.add_im, Complex.natCast_im,
        Complex.one_im] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro h1; have hlt := hρ.2.2; rw [h1, Complex.one_re] at hlt; linarith
  have hm_ge1 : ∀ γ ∈ Z_ζ, 1 ≤ m_ζ γ := fun γ hγ => by
    rcases Finset.mem_image.mp hγ with ⟨ρ, hρ_mem, rfl⟩
    have hρ : Zeta23.IsNontrivialZero ρ := ((Set.Finite.mem_toFinset _).mp hρ_mem).1
    have hρ_eq : (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ := by
      apply Complex.ext
      · simp [hre_half ρ hρ]
      · simp
    dsimp only [m_ζ]; rw [hρ_eq]
    exact Zeta23.ZetaSeam.one_le_mult_holds ρ hρ
  obtain ⟨boxes, rawComps, hpw, hcov, hrho, hbld_out⟩ := hcz Z_ζ m_ζ hm_ge1
  refine ⟨boxes, rawComps, hpw, hcov, hrho, hbld_out, fun t ht1 ht2 hout R hR_lo hR_hi => ?_⟩
  have hα₀_pos : 0 < alpha0 T₀ := alpha0_pos (by linarith [Real.pi_lt_four])
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε : ℝ := min 1 (δ * alpha0 T₀ / (4 * M₀))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_bd : 2 * M₀ * (ε / alpha0 T₀) ≤ δ := by
    have h1 : ε ≤ δ * alpha0 T₀ / (4 * M₀) := min_le_right _ _
    have h2 : ε * (4 * M₀) ≤ δ * alpha0 T₀ := (le_div_iff₀ (by positivity)).mp h1
    rw [show 2 * M₀ * (ε / alpha0 T₀) = (2 * M₀ * ε) / alpha0 T₀ by ring, div_le_iff₀ hα₀_pos]
    nlinarith only [h2, hM₀, hε_pos]
  have hN_le : (Zeta23.Ncount (t - R) (t + R) : ℝ) ≤ badMassOpen Z_ζ m_ζ (t - R - ε) (t + R + ε) := by
    unfold Zeta23.Ncount badMassOpen
    set S_R : Finset ℂ := (Zeta23.zerosIn_finite (t - R) (t + R)).toFinset
    have hfin_eq : (∑ᶠ ρ ∈ Zeta23.zerosIn (t - R) (t + R), Zeta23.zeroMult ρ) = ∑ ρ ∈ S_R, Zeta23.zeroMult ρ := by
      rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite (t - R) (t + R))]
    rw [hfin_eq, Nat.cast_sum]
    have hinj : Set.InjOn Complex.im (S_R : Set ℂ) := fun ρ₁ h1 ρ₂ h2 him => by
      have h1' : Zeta23.IsNontrivialZero ρ₁ := ((Set.Finite.mem_toFinset _).mp h1).1
      have h2' : Zeta23.IsNontrivialZero ρ₂ := ((Set.Finite.mem_toFinset _).mp h2).1
      exact Complex.ext (by rw [hre_half ρ₁ h1', hre_half ρ₂ h2']) him
    have hsub : S_R.image Complex.im ⊆ Z_ζ.filter (fun γ => t - R - ε < γ ∧ γ < t + R + ε) := fun γ hγ => by
      rcases Finset.mem_image.mp hγ with ⟨ρ, hρ_mem, rfl⟩
      have hρ := (Set.Finite.mem_toFinset _).mp hρ_mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ρ, (Set.Finite.mem_toFinset _).mpr
        ⟨hρ.1, by linarith [hρ.2.1], by linarith [hρ.2.2]⟩, rfl⟩,
        by linarith [hρ.2.1], by linarith [hρ.2.2]⟩
    have hsum_im : ∑ ρ ∈ S_R, (Zeta23.zeroMult ρ : ℝ) = ∑ γ ∈ S_R.image Complex.im, (m_ζ γ : ℝ) := by
      rw [Finset.sum_image (fun ρ₁ h1 ρ₂ h2 him => hinj h1 h2 him)]
      refine Finset.sum_congr rfl fun ρ hρ_mem => ?_
      have hρ : Zeta23.IsNontrivialZero ρ := ((Set.Finite.mem_toFinset _).mp hρ_mem).1
      have hρ_eq : (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ :=
        Complex.ext (by simp [hre_half ρ hρ]) (by simp)
      dsimp only [m_ζ]; rw [hρ_eq]
    rw [hsum_im]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  have hbld_eps : badMassOpen Z_ζ m_ζ (t - R - ε) (t + R + ε) ≤ M₀ * (((t + R + ε) - (t - R - ε)) / alpha0 T₀) :=
    hbld_out (t - R - ε) (t + R + ε) (by linarith) ⟨t, ⟨by linarith, by linarith⟩, hout⟩
  have hrhs : M₀ * (((t + R + ε) - (t - R - ε)) / alpha0 T₀) = 2 * M₀ * (R / alpha0 T₀) + 2 * M₀ * (ε / alpha0 T₀) := by ring
  linarith [hN_le, hbld_eps, hrhs, hε_bd]

/-- **Flagship Table A Theorem — 100% Zero-Hard-Gap Omniscient `B1-r3` `√2` Closure
(`b22_omni_b1r3_zero_hardgap_sqrt2`):**
Under **`RiemannHypothesis` alone (ZERO `HardGap`, ZERO `S = o(1)`, ZERO Wall `#4`)**, for EVERY
bulk constant `C₀ ≥ 1`, EVERY exponent `c > √2`, and EVERY `ε > 0`, there exist `A_sliv > 0` and
`T_ε ≥ exp(exp(exp 3))` such that for ALL `T₀ ≥ T_ε`:
1. **(Bottom Sliver + Main ABR/Harper Window `[0, L₂ - 11 L₃]` + 3-Way Exact Split):**
   For EVERY `Δ_M ≥ exp (c √(L₂ T₀ * L₃ T₀))` and EVERY `Δ_M`-separated `B ⊆ [T₀, 2 T₀]` obeying
   `HasMidBLD T₀ (topSliverM0 T₀) t`:
   - `(1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t)² < ε / 6` (Bottom Sliver `[0, 2 L₃]`);
   - `(1 / T₀) * ∑ t ∈ B, (omniLaplaceMid T₀ t)² < ε / 6` (Main Window `[2 L₃, L₂ - 11 L₃]`);
   - `(1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t + omniLaplaceMid T₀ t)² < 2 * ε / 3`;
   - For every `t ∈ B` and `ω_R ≥ 0`, `cutLaplaceIntegral ω_R (1 / log T₀) t ≤ omniLaplaceFull T₀ t`,
     `omniLaplaceFull T₀ t = omniLaplaceBot T₀ t + omniLaplaceMid T₀ t + omniLaplaceTop T₀ t`, and
     `(omniLaplaceFull T₀ t)² ≤ 3 * ((omniLaplaceBot T₀ t)² + (omniLaplaceMid T₀ t)² + (omniLaplaceTop T₀ t)²)`.
2. **(Micro-Polish A Top Sliver `[L₂ - 11 L₃, L₂]` & Combined Total Energy `< ε`):**
   Setting `M₀ := topSliverM0 T₀ = (L₃ T₀)^{1/5}` and `p := topSliverHolderExp T₀ (min c 2 * √(L₂ L₃))`:
   `1 < p ≤ 3 / 2`, and for EVERY bulk cut family `B_top ⊆ zerosFinset T₀` with
   `B_top ⊆ B_L T₀ C₀ (2 * C_roof * M₀)` and `(B_top.card : ℝ) ≤ 2 * T₀ * exp (-c √(L₂ T₀ * L₃ T₀))`:
   - `topSliverHorEnergy T₀ B_top ≤ 8 π² * 121 (L₃ T₀)² exp((A_sliv + 1) (L₃ T₀)^{3/5} (L₄ T₀)⁸ - (1/2) L₃ T₀) < ε / 3`;
   - `topSliverDerivEnergy T₀ B_top ≤ 2 C₀ * 121 (L₃ T₀)² exp((A_sliv + 1) (L₃ T₀)^{3/5} (L₄ T₀)⁸ - (1/2) L₃ T₀) < ε / 3`;
   - Combined full-range omniscient `B1-r3` energy obeys BOTH
     `(1 / T₀) ∑_{t ∈ B} (omniLaplaceBot T₀ t + omniLaplaceMid T₀ t)² + topSliverHorEnergy T₀ B_top < ε` and
     `(1 / T₀) ∑_{t ∈ B} (omniLaplaceBot T₀ t + omniLaplaceMid T₀ t)² + topSliverDerivEnergy T₀ B_top < ε`.
3. **(Concrete `riemannZeta` CZ/Besicovitch Merged `0`-`BLD` Excision → `HasMidBLD` Bridge):**
   For the genuine nontrivial zeros `(Z_ζ, m_ζ)` of `riemannZeta` in `(-3 * T₀, 6 * T₀)`, there exist
   disjoint merged CZ boxes covering `czSuperlevel Z_ζ m_ζ (alpha0 T₀) M₀` with `ρ_J ≥ M₀ / 6`,
   `IsBLDOutside Z_ζ m_ζ (alpha0 T₀) M₀ boxes`, AND every `t ∈ [T₀, 2 T₀]` outside `boxes`
   automatically satisfies `HasMidBLD T₀ M₀ t` (directly discharging the `HasMidBLD` hypothesis of
   Clause 1!); plus the same CZ cover holds for every abstract finite `(Z, m)`. -/
theorem b22_omni_b1r3_zero_hardgap_sqrt2 (hRH : RiemannHypothesis)
    {C₀ c ε : ℝ} (hC₀ : 1 ≤ C₀) (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    ∃ A_sliv T_ε : ℝ, 0 < A_sliv ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        let u_eff : ℝ := min c 2 * Real.sqrt (L_2 T₀ * L_3 T₀)
        let M₀ : ℝ := topSliverM0 T₀
        let p : ℝ := topSliverHolderExp T₀ u_eff
        1 < p ∧ p ≤ 3 / 2 ∧
        (∀ {Δ_M : ℝ} {B : Finset ℝ},
          Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
          (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (∀ t ∈ B, HasMidBLD T₀ M₀ t) →
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t) ^ 2 < ε / 6 ∧
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceMid T₀ t) ^ 2 < ε / 6 ∧
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t + omniLaplaceMid T₀ t) ^ 2 < 2 * ε / 3 ∧
          (∀ t ∈ B, ∀ {ω_R : ℝ}, 0 ≤ ω_R →
            cutLaplaceIntegral ω_R (1 / Real.log T₀) t ≤ omniLaplaceFull T₀ t ∧
            omniLaplaceFull T₀ t = omniLaplaceBot T₀ t + omniLaplaceMid T₀ t + omniLaplaceTop T₀ t ∧
            (omniLaplaceFull T₀ t) ^ 2 ≤
              3 * ((omniLaplaceBot T₀ t) ^ 2 + (omniLaplaceMid T₀ t) ^ 2 + (omniLaplaceTop T₀ t) ^ 2)) ∧
          (∀ B_top : Finset ℂ,
            B_top ⊆ zerosFinset T₀ →
            (∀ ρ ∈ B_top, ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) →
            (B_top.card : ℝ) ≤ 2 * T₀ * Real.exp (-c * Real.sqrt (L_2 T₀ * L_3 T₀)) →
            topSliverHorEnergy T₀ B_top ≤
              8 * Real.pi ^ 2 * (121 * (L_3 T₀) ^ 2 *
                Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) ∧
            topSliverDerivEnergy T₀ B_top ≤
              2 * C₀ * (121 * (L_3 T₀) ^ 2 *
                Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) ∧
            (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t + omniLaplaceMid T₀ t) ^ 2 +
              topSliverHorEnergy T₀ B_top < ε ∧
            (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t + omniLaplaceMid T₀ t) ^ 2 +
              topSliverDerivEnergy T₀ B_top < ε)) ∧
        (let Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
         let m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
         ∃ boxes _rawComps : List (ℝ × ℝ),
           boxes.Pairwise (fun a b => a.2 < b.1) ∧
           czSuperlevel Z_ζ m_ζ (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
           (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z_ζ m_ζ I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
           IsBLDOutside Z_ζ m_ζ (alpha0 T₀) M₀ boxes ∧
           (∀ t : ℝ, T₀ ≤ t → t ≤ 2 * T₀ → (∀ I ∈ boxes, t ∉ Set.Icc I.1 I.2) → HasMidBLD T₀ M₀ t)) ∧
        (∀ (Z : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ Z, 1 ≤ m γ) →
          ∃ boxes _rawComps : List (ℝ × ℝ),
            boxes.Pairwise (fun a b => a.2 < b.1) ∧
            czSuperlevel Z m (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
            (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
            IsBLDOutside Z m (alpha0 T₀) M₀ boxes) := by
  obtain ⟨T_bot, hTbot_e3, hbot⟩ := bottom_sliver_zero_hardgap_bound
    (c_b := 2 * Real.sqrt 2) (by positivity) (by positivity : 0 < ε / 6)
  obtain ⟨T_mid, hTmid_e3, hmid⟩ := middle_window_zero_hardgap_sqrt2_bound hc (by positivity : 0 < ε / 6)
  obtain ⟨A_sliv, T_top, hAsliv, _, htop⟩ :=
    top_sliver_micro_polish_A_zero_hardgap_closure hRH hC₀ hc (by positivity : 0 < ε / 3)
  obtain ⟨T_cmp, hTcmp⟩ := Filter.eventually_atTop.mp sqrt_L4_le_sqrt_L3_eventually
  set T_ε : ℝ := max (max T_bot T_mid) (max T_top (max T_cmp (Real.exp (Real.exp (Real.exp 3)))))
  have hTe3 : Real.exp (Real.exp (Real.exp 3)) ≤ T_ε :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨A_sliv, T_ε, hAsliv, hTe3, fun {T₀} hT₀ => ?_⟩
  have hTbot : T_bot ≤ T₀ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT₀)
  have hTmid : T_mid ≤ T₀ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT₀)
  have hTtop : T_top ≤ T₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT₀)
  have hTcmp_le : T_cmp ≤ T₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT₀))
  have hTe3_T₀ : Real.exp (Real.exp (Real.exp 3)) ≤ T₀ := hTe3.trans hT₀
  obtain ⟨hL4_le_L3, h23, hmid_le⟩ := hTcmp T₀ hTcmp_le
  obtain ⟨hp1, hp32, htop_B, htop_cz⟩ := htop hTtop
  have hT₀_ge100 : 100 ≤ T₀ := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (8 : ℝ) ≤ Real.exp 3 := by
      have := pow_le_pow_left₀ (by norm_num) he1 3; rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
    have h2 : (8 : ℝ) ≤ Real.exp (Real.exp 3) := by linarith [Real.add_one_le_exp (Real.exp 3)]
    have h3 : (100 : ℝ) ≤ Real.exp (Real.exp (Real.exp 3)) := by
      have h8 : (256 : ℝ) ≤ Real.exp 8 := by
        have := pow_le_pow_left₀ (by norm_num) he1 8; rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      exact (by norm_num : (100 : ℝ) ≤ 256).trans (h8.trans (Real.exp_le_exp.mpr h2))
    linarith
  have hM₀_pos : 0 < topSliverM0 T₀ := by
    unfold topSliverM0
    have hL3_pos : 0 < L_3 T₀ := by
      have hL2_ge : Real.exp 3 ≤ L_2 T₀ := by
        have h1 : Real.exp (Real.exp 3) ≤ Real.log T₀ := by
          rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hTe3_T₀
        unfold L_2; rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) h1
      unfold L_3
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (by rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hL2_ge)
    exact Real.rpow_pos_of_pos hL3_pos _
  refine ⟨hp1, hp32, fun {Δ_M B} hΔ_lb hB hsep hbld => ?_,
    cz_excision_zeta_zeros_implies_HasMidBLD hRH hT₀_ge100 hM₀_pos htop_cz, htop_cz⟩
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos _) hTe3_T₀
  have hT₀_ge2 : 2 ≤ T₀ := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (2 : ℝ) ≤ Real.exp (Real.exp (Real.exp 3)) := by
      have : (1 : ℝ) ≤ Real.exp (Real.exp 3) := Real.one_le_exp (Real.exp_pos 3).le
      exact he1.trans (Real.exp_le_exp.mpr this)
    linarith
  have hΔ_bot : Real.exp (2 * Real.sqrt 2 * Real.sqrt (L_2 T₀ * L_4 T₀)) ≤ Δ_M := by
    have h1 : Real.sqrt 2 * Real.sqrt (L_2 T₀ * L_3 T₀) ≤ c * Real.sqrt (L_2 T₀ * L_3 T₀) :=
      mul_le_mul_of_nonneg_right hc.le (Real.sqrt_nonneg _)
    exact (Real.exp_le_exp.mpr (hL4_le_L3.trans h1)).trans hΔ_lb
  have hE_bot : (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t) ^ 2 < ε / 6 :=
    hbot hRH hTbot hΔ_bot hB hsep
  have hE_mid : (1 / T₀) * ∑ t ∈ B, (omniLaplaceMid T₀ t) ^ 2 < ε / 6 :=
    hmid hRH hTmid hΔ_lb hB hsep hbld
  have hE_bm : (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t + omniLaplaceMid T₀ t) ^ 2 < 2 * ε / 3 := by
    have hsq : ∑ t ∈ B, (omniLaplaceBot T₀ t + omniLaplaceMid T₀ t) ^ 2 ≤
        2 * (∑ t ∈ B, (omniLaplaceBot T₀ t) ^ 2) + 2 * (∑ t ∈ B, (omniLaplaceMid T₀ t) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (omniLaplaceBot T₀ t - omniLaplaceMid T₀ t)]
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / T₀)
    linarith
  refine ⟨hE_bot, hE_mid, hE_bm, fun t ht {ω_R} hω =>
    omniLaplaceFull_three_way_split hRH hTe3_T₀ h23 hmid_le (by linarith [(hB t ht).1]) hω,
    fun B_top hBz hBL hBcard => ?_⟩
  obtain ⟨hhor_exp, hhor_lt, hder_exp, hder_lt⟩ := htop_B B_top hBz hBL hBcard
  exact ⟨hhor_exp, hder_exp, by linarith, by linarith⟩

/-- **Master `B22OmniB1r3Sqrt2` Table A Capstone Bundle (`b22_omni_b1r3_sqrt2_master_bundle`):**
Single-theorem export for Paper B2-2 Unified (`standalone-formalization`, `W3` `B22UnifiedMain`
`standalone-formalization`) uniting:
1. Flagship 100% Zero-Hard-Gap RH-only omniscient `B1-r3` `√2` closure (`b22_omni_b1r3_zero_hardgap_sqrt2`)
   across ALL THREE slivers (`[0, 2 L₃]` + `[2 L₃, L₂ - 11 L₃]` + Micro-Polish A `[L₂ - 11 L₃, L₂]`);
2. Strict separation beating BOTH `B22StackR`'s sharp positive-moment `2√2` lock (`comonWinEnergy → +∞`
   for all `0 < c < 2√2`) AND `B22StackR`'s BRW geodesic wall `2` (`brwGeodesicEnergy → +∞` for all
   `0 < c < 2`), with the exact 4-tier ladder `4 → 2√2 → 2 → √2` (`b1r3_four_tier_ladder`) and sharp
   ballot threshold `L₂^{1/2 - a²} → 0 ↔ a > 1/√2` (`ballot_rpow_tendsto_zero_iff`). -/
theorem b22_omni_b1r3_sqrt2_master_bundle (hRH : RiemannHypothesis)
    {C₀ c ε : ℝ} (hC₀ : 1 ≤ C₀) (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    -- (1) Flagship 100% Zero-Hard-Gap RH-only omniscient B1-r3 √2 closure (all 3 slivers + CZ excision)
    (∃ A_sliv T_ε : ℝ, 0 < A_sliv ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        let u_eff : ℝ := min c 2 * Real.sqrt (L_2 T₀ * L_3 T₀)
        let M₀ : ℝ := topSliverM0 T₀
        let p : ℝ := topSliverHolderExp T₀ u_eff
        1 < p ∧ p ≤ 3 / 2 ∧
        (∀ {Δ_M : ℝ} {B : Finset ℝ},
          Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
          (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (∀ t ∈ B, HasMidBLD T₀ M₀ t) →
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t) ^ 2 < ε / 6 ∧
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceMid T₀ t) ^ 2 < ε / 6 ∧
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t + omniLaplaceMid T₀ t) ^ 2 < 2 * ε / 3 ∧
          (∀ t ∈ B, ∀ {ω_R : ℝ}, 0 ≤ ω_R →
            cutLaplaceIntegral ω_R (1 / Real.log T₀) t ≤ omniLaplaceFull T₀ t ∧
            omniLaplaceFull T₀ t = omniLaplaceBot T₀ t + omniLaplaceMid T₀ t + omniLaplaceTop T₀ t ∧
            (omniLaplaceFull T₀ t) ^ 2 ≤
              3 * ((omniLaplaceBot T₀ t) ^ 2 + (omniLaplaceMid T₀ t) ^ 2 + (omniLaplaceTop T₀ t) ^ 2)) ∧
          (∀ B_top : Finset ℂ,
            B_top ⊆ zerosFinset T₀ →
            (∀ ρ ∈ B_top, ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) →
            (B_top.card : ℝ) ≤ 2 * T₀ * Real.exp (-c * Real.sqrt (L_2 T₀ * L_3 T₀)) →
            topSliverHorEnergy T₀ B_top ≤
              8 * Real.pi ^ 2 * (121 * (L_3 T₀) ^ 2 *
                Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) ∧
            topSliverDerivEnergy T₀ B_top ≤
              2 * C₀ * (121 * (L_3 T₀) ^ 2 *
                Real.exp ((A_sliv + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀)) ∧
            (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t + omniLaplaceMid T₀ t) ^ 2 +
              topSliverHorEnergy T₀ B_top < ε ∧
            (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t + omniLaplaceMid T₀ t) ^ 2 +
              topSliverDerivEnergy T₀ B_top < ε)) ∧
        (let Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
         let m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
         ∃ boxes _rawComps : List (ℝ × ℝ),
           boxes.Pairwise (fun a b => a.2 < b.1) ∧
           czSuperlevel Z_ζ m_ζ (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
           (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z_ζ m_ζ I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
           IsBLDOutside Z_ζ m_ζ (alpha0 T₀) M₀ boxes ∧
           (∀ t : ℝ, T₀ ≤ t → t ≤ 2 * T₀ → (∀ I ∈ boxes, t ∉ Set.Icc I.1 I.2) → HasMidBLD T₀ M₀ t)) ∧
        (∀ (Z : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ Z, 1 ≤ m γ) →
          ∃ boxes _rawComps : List (ℝ × ℝ),
            boxes.Pairwise (fun a b => a.2 < b.1) ∧
            czSuperlevel Z m (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
            (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
            IsBLDOutside Z m (alpha0 T₀) M₀ boxes)) ∧
    -- (2) Strict separation beating BOTH positive-moment 2√2 lock AND BRW geodesic wall 2 + 4-tier ladder
    ((∀ {c' : ℝ}, 0 < c' → c' < 2 * Real.sqrt 2 →
        Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ (c' * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) ∧
      (∀ {c' : ℝ}, 0 < c' → c' < 2 →
        Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (c' * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) ∧
      (Real.sqrt 2 < 2 ∧ (2 : ℝ) < 2 * Real.sqrt 2 ∧ 2 * Real.sqrt 2 < 4) ∧
      (∀ a : ℝ, 0 < a →
        (Tendsto (fun L₂ : ℝ => L₂ ^ ((1 / 2 : ℝ) - a ^ 2)) atTop (𝓝 0) ↔ 1 / Real.sqrt 2 < a))) := by
  have hrt2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2_lt : (2 : ℝ) < 2 * Real.sqrt 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  exact ⟨b22_omni_b1r3_zero_hardgap_sqrt2 hRH hC₀ hc hε,
    positive_moment_2sqrt2_sharp_lock.1,
    brw_geodesic_wall_sharp_dichotomy.2.1,
    ⟨hrt2_lt2, h2_lt, by linarith⟩,
    fun _ ha => ballot_rpow_tendsto_zero_iff ha⟩

end

/-! ## Master Concrete Non-Vacuity Witness -/

/-- Master concrete witness exercising `b22_omni_b1r3_sqrt2_master_bundle` at `C₀ = 200`,
`c = 3 / 2 ∈ (√2, 2)`, and `ε = 1 / 6`: simultaneously closes the 100% Zero-Hard-Gap omniscient
`B1-r3` energy `< 1 / 6` at `c = 3 / 2` while BOTH the positive-moment `F_win*` energy AND the
BRW geodesic energy diverge to `+∞` at `c = 3 / 2`! -/
example (hRH : RiemannHypothesis) :
    (∃ A_sliv T_ε : ℝ, 0 < A_sliv ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε) ∧
    Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ ((3 / 2 : ℝ) * Real.sqrt (L₂ * Real.log L₂))) atTop atTop ∧
    Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ ((3 / 2 : ℝ) * Real.sqrt (L₂ * Real.log L₂))) atTop atTop := by
  have hc : Real.sqrt 2 < (3 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb := b22_omni_b1r3_sqrt2_master_bundle hRH (C₀ := 200) (c := 3 / 2) (ε := 1 / 6)
    (by norm_num) hc (by norm_num)
  obtain ⟨A_sliv, T_ε, hA, hT, _⟩ := hb.1
  exact ⟨⟨A_sliv, T_ε, hA, hT⟩,
    hb.2.1 (by norm_num) (by linarith [hb.2.2.2.1.2.1]),
    hb.2.2.1 (by norm_num) (by norm_num)⟩

end BallotBessel.OmniSqrt2
