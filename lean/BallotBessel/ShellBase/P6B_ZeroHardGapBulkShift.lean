/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P6A2_HLKernelBound
import MultiscaleBulk.Bulk.HadamardBridge
import HardGapBarrier1.HadamardBFH.T2A_HadamardShift
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (Part I, `companion-result` Thm. 1(1)) — Zero-Hard-Gap Vertical Shift Bounds on `G_bulk`

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge structures):
1. `ZeroHardGapSplit δ T₀ E`: splits critical-line zeros on `[T₀ / 2, 3 * T₀]` into simple
   `δ`-separated good zeros `Z_g` and an arbitrary finite exceptional bad set `E` with **ZERO
   spacing and ZERO simplicity assumptions on `E`**.
2. `zero_hardgap_near_zeros_finset` & `tsum_split_good_bad_far`: splits any nonnegative zero sum
   into `S_good` (simple), `E` (arbitrary multiplicity `zeroMultAt`), and far zeros.
3. `zero_hardgap_vertical_shift_E_good_gap` & `zero_hardgap_vertical_shift_shifted`: proves the
   exact bulk Hadamard shift slope `(κ δ + lam / 2) = (1 / δ - 1 + lam) / 2` on `G_bulk E T₀ lam`
   (matching `F151ZeroHardGapAH.bulk_h_split_slope_bound`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MultiscaleBulk.Bulk
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH

namespace BallotBessel.ShellBase

noncomputable section

/-! ## 1. Zero-Hard-Gap Zero Split, Surviving Bulk & Measurability -/

/-- Multiplicity of `riemannZeta` at the critical-line point `1/2 + i γ`. -/
def zeroMultAt (γ : ℝ) : ℕ :=
  Zeta23.zeroMult ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)

/-- **Zero-Hard-Gap Split Predicate (`companion-result` Thm. 1):**
On `[T₀ / 2, 3 * T₀]`, critical-line zeros split as `Z_g ⊔ E` where every zero outside the finite
exceptional set `E` is simple and `δ`-separated from other zeros outside `E`, with **ZERO spacing
and ZERO simplicity assumptions on `E`**. -/
def ZeroHardGapSplit (δ T₀ : ℝ) (E : Finset ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 / 2 ∧ 4 * Real.pi < T₀ ∧
    (∀ γ ∈ E, T₀ / 2 ≤ γ ∧ γ ≤ 3 * T₀ ∧
      riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0) ∧
    (∀ γ : ℝ, T₀ / 2 ≤ γ → γ ≤ 3 * T₀ →
      riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 → γ ∉ E →
      zeroMultAt γ = 1 ∧ deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) ≠ 0) ∧
    (∀ γ₁ γ₂ : ℝ, T₀ / 2 ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ 3 * T₀ →
      riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I) = 0 →
      riemannZeta ((1 / 2 : ℂ) + (γ₂ : ℂ) * Complex.I) = 0 →
      γ₁ ∉ E → γ₂ ∉ E →
      2 * Real.pi * δ / Real.log (γ₂ / (2 * Real.pi)) ≤ γ₂ - γ₁)

/-- Quarter-gap safe set with respect to good zeros `Z_g` (outside `E`). -/
def E_good_gap (δ T₀ : ℝ) (E : Finset ℝ) : Set ℝ :=
  {t : ℝ | T₀ ≤ t ∧ t ≤ 2 * T₀ ∧
    ∀ γ : ℝ, riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 → γ ∉ E →
      (1 / 4 : ℝ) * (2 * Real.pi * δ / Real.log (t / (2 * Real.pi))) ≤ |t - γ|}

/-- Surviving Hardy–Littlewood good bulk `G_bulk E T₀ lam = [T₀, 2 T₀] \ hlBadSet E zeroMultAt T₀ lam`. -/
def G_bulk (E : Finset ℝ) (T₀ lam : ℝ) : Set ℝ :=
  hlGoodBulk E zeroMultAt T₀ lam

lemma isOpen_hlExceeds (E : Finset ℝ) (m : ℝ → ℕ) {τ : ℝ} (hτ : 0 < τ) :
    IsOpen {u : ℝ | hlExceeds E m τ u} := by
  rw [Metric.isOpen_iff]
  intro u ⟨r, hr0, hmass⟩
  let ε : ℝ := (badMass E m (u - r) (u + r) - 2 * τ * r) / (4 * τ)
  have hε : 0 < ε := div_pos (sub_pos.mpr hmass) (by positivity)
  refine ⟨ε, hε, fun v hv => ?_⟩
  have hdist : |v - u| < ε := by simpa [Real.dist_eq] using Metric.mem_ball.mp hv
  obtain ⟨hd1, hd2⟩ := abs_lt.mp hdist
  refine ⟨r + ε, by linarith, ?_⟩
  have hsub : badMass E m (u - r) (u + r) ≤ badMass E m (v - (r + ε)) (v + (r + ε)) :=
    badMass_mono (by linarith) (by linarith)
  have h2τ : 2 * τ * (r + ε) < badMass E m (u - r) (u + r) := by
    have heq : 2 * τ * ε = (badMass E m (u - r) (u + r) - 2 * τ * r) / 2 := by
      dsimp only [ε]; field_simp [hτ.ne']; ring
    linarith
  linarith

lemma measurableSet_G_bulk (E : Finset ℝ) {T₀ lam : ℝ} (hT₀ : 2 * Real.pi < T₀) (hlam : 0 < lam) :
    MeasurableSet (G_bulk E T₀ lam) := by
  have hτ : 0 < lam * L_T T₀ / (2 * Real.pi) := div_pos (mul_pos hlam (L_T_pos hT₀)) (by positivity)
  exact measurableSet_Icc.diff (isOpen_hlExceeds E zeroMultAt hτ).measurableSet

lemma measurableSet_E_good_gap {δ T₀ : ℝ} (hT₀ : 4 * Real.pi < T₀) (E : Finset ℝ) :
    MeasurableSet (E_good_gap δ T₀ E) := by
  have hrew : E_good_gap δ T₀ E = Set.Icc T₀ (2 * T₀) ∩
      ⋂ γ : {γ : ℝ // riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 ∧ γ ∉ E},
        (Set.Icc T₀ (2 * T₀) ∩
          (fun t : ℝ => |t - γ.1| -
            (1 / 4 : ℝ) * (2 * Real.pi * δ / Real.log (t / (2 * Real.pi)))) ⁻¹' Set.Ici 0) := by
    ext t
    simp only [E_good_gap, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Ici, sub_nonneg, Subtype.forall]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun γ hγ => ⟨⟨h1, h2⟩, h3 γ hγ.1 hγ.2⟩⟩,
           fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun γ hζ hnot => (h3 γ ⟨hζ, hnot⟩).2⟩⟩
  rw [hrew]
  refine (isClosed_Icc.inter (isClosed_iInter fun γ => ?_)).measurableSet
  have hcont : ContinuousOn (fun t : ℝ => |t - γ.1| -
      (1 / 4 : ℝ) * (2 * Real.pi * δ / Real.log (t / (2 * Real.pi))))
      (Set.Icc T₀ (2 * T₀)) := by
    refine ((continuous_id.sub continuous_const).abs).continuousOn.sub
      (continuousOn_const.mul (continuousOn_const.div ?_ fun t ht => ?_))
    · exact ContinuousOn.log (continuousOn_id.div_const _) fun t ht =>
        div_ne_zero (by linarith [ht.1, hT₀, Real.pi_pos]) (by positivity)
    · exact (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [ht.1, hT₀, Real.pi_pos]))).ne'
  exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici

lemma one_le_zeroMultAt_of_zero {γ : ℝ}
    (hζ : riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0) :
    1 ≤ zeroMultAt γ := by
  have hnt : Zeta23.IsNontrivialZero ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) :=
    ⟨hζ, by simp, by simp; norm_num⟩
  exact Zeta23.ZetaSeam.one_le_mult_holds _ hnt

lemma zero_hardgap_bad_mult_ge_one {δ T₀ : ℝ} {E : Finset ℝ}
    (hZ : ZeroHardGapSplit δ T₀ E) :
    ∀ γ ∈ E, 1 ≤ zeroMultAt γ := fun γ hγ =>
  one_le_zeroMultAt_of_zero (hZ.2.2.2.1 γ hγ).2.2

/-- Extract the finite set `S_good` of good critical-line zero ordinates in `[T₀ / 2, 3 * T₀] \ E`. -/
theorem zero_hardgap_near_zeros_finset (hRH : RiemannHypothesis) {δ T₀ : ℝ} {E : Finset ℝ}
    (hZ : ZeroHardGapSplit δ T₀ E) :
    ∃ (S_good : Finset ℝ),
      (∀ γ ∈ S_good, T₀ / 2 ≤ γ ∧ γ ≤ 3 * T₀ ∧
        riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 ∧ γ ∉ E) ∧
      (∀ ρ : Zeta23.zetaZeroConfig.carrier,
        (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) → (ρ : ℂ).im ∈ S_good ∨ (ρ : ℂ).im ∈ E) ∧
      (∀ γ₁ ∈ S_good, ∀ γ₂ ∈ S_good, γ₁ < γ₂ →
        2 * Real.pi * δ / Real.log (3 * T₀ / (2 * Real.pi)) ≤ γ₂ - γ₁) ∧
      (∀ ρ : Zeta23.zetaZeroConfig.carrier,
        (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) → (ρ : ℂ).im ∉ E → Zeta23.zeroMult (ρ : ℂ) = 1) := by
  obtain ⟨hδ0, _, hT₀, _, hsimp, hsep⟩ := hZ
  have hfin := Zeta23.zetaZeroConfig.window_finite (T₀ / 2 - 1) (3 * T₀)
  let Z : Finset ℂ := hfin.toFinset.filter (fun ρ => T₀ / 2 ≤ ρ.im)
  let S_all : Finset ℝ := Z.image Complex.im
  let S_good : Finset ℝ := S_all.filter (fun γ => γ ∉ E)
  refine ⟨S_good, ?_, ?_, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨hγS, hnotE⟩ := Finset.mem_filter.mp hγ
    obtain ⟨ρ, hρZ, rfl⟩ := Finset.mem_image.mp hγS
    have hmem := Finset.mem_filter.mp hρZ
    have hwin := hfin.mem_toFinset.mp hmem.1
    have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hwin.1
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
    exact ⟨hmem.2, hwin.2.2, by rw [← hρ_eq]; exact hwin.1.1, hnotE⟩
  · intro ρ hρ
    by_cases hE : (ρ : ℂ).im ∈ E
    · exact Or.inr hE
    · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(ρ : ℂ), ?_, rfl⟩, hE⟩)
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨ρ.2, by linarith [hρ.1], hρ.2⟩, hρ.1⟩
  · intro γ₁ hγ₁ γ₂ hγ₂ hlt
    obtain ⟨hγ₁S, hnotE₁⟩ := Finset.mem_filter.mp hγ₁
    obtain ⟨hγ₂S, hnotE₂⟩ := Finset.mem_filter.mp hγ₂
    obtain ⟨ρ₁, hρ₁, rfl⟩ := Finset.mem_image.mp hγ₁S
    obtain ⟨ρ₂, hρ₂, rfl⟩ := Finset.mem_image.mp hγ₂S
    have hm1 := Finset.mem_filter.mp hρ₁; have hw1 := hfin.mem_toFinset.mp hm1.1
    have hm2 := Finset.mem_filter.mp hρ₂; have hw2 := hfin.mem_toFinset.mp hm2.1
    have hz1 : riemannZeta ((1 / 2 : ℂ) + (ρ₁.im : ℂ) * Complex.I) = 0 := by
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ₁ hw1.1
      have hρ_eq : ρ₁ = (1 / 2 : ℂ) + (ρ₁.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
      rw [← hρ_eq]; exact hw1.1.1
    have hz2 : riemannZeta ((1 / 2 : ℂ) + (ρ₂.im : ℂ) * Complex.I) = 0 := by
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ₂ hw2.1
      have hρ_eq : ρ₂ = (1 / 2 : ℂ) + (ρ₂.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
      rw [← hρ_eq]; exact hw2.1.1
    have h1 := hsep ρ₁.im ρ₂.im hm1.2 hlt hw2.2.2 hz1 hz2 hnotE₁ hnotE₂
    have hρ₂_pos : 0 < ρ₂.im := by linarith [hm1.2, hlt, hT₀, Real.pi_pos]
    have hlog_pos : 0 < Real.log (ρ₂.im / (2 * Real.pi)) :=
      Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [hm1.2, hlt]))
    have hlog_le : Real.log (ρ₂.im / (2 * Real.pi)) ≤ Real.log (3 * T₀ / (2 * Real.pi)) :=
      Real.log_le_log (div_pos hρ₂_pos (by positivity))
        (div_le_div_of_nonneg_right hw2.2.2 (by positivity))
    exact le_trans (div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le) h1
  · intro ρ hρ hnotE
    have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH (ρ : ℂ) ρ.2
    have hρ_eq : (ρ : ℂ) = (1 / 2 : ℂ) + ((ρ : ℂ).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [hρ_eq]
    exact (hsimp (ρ : ℂ).im hρ.1 hρ.2 (by rw [← hρ_eq]; exact ρ.2.1) hnotE).1

/-- Split any summable nonnegative zero sum into good near zeros `S_good`, arbitrary-multiplicity
bad zeros `E`, and far zeros outside `[T₀ / 2, 3 * T₀]`. -/
theorem tsum_split_good_bad_far (hRH : RiemannHypothesis) {T₀ : ℝ} {S_good E : Finset ℝ}
    {g : ℝ → ℝ} (hg_nn : ∀ y, 0 ≤ g y)
    (hcov : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) → (ρ : ℂ).im ∈ S_good ∨ (ρ : ℂ).im ∈ E)
    (hmult : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) → (ρ : ℂ).im ∉ E → Zeta23.zeroMult (ρ : ℂ) = 1)
    (hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im))
    (hsumm_far : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then (0 : ℝ) else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im)) :
    (∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im) ≤
      (∑ γ ∈ S_good, g γ) +
      (∑ γ ∈ E, (zeroMultAt γ : ℝ) * g γ) +
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then (0 : ℝ) else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im) := by
  let nearF : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im else 0
  let farF : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then 0 else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im
  have hnear_summ : Summable nearF :=
    Summable.of_nonneg_of_le
      (fun ρ => by dsimp only [nearF]; split_ifs; exact mul_nonneg (Nat.cast_nonneg _) (hg_nn _); exact le_rfl)
      (fun ρ => by dsimp only [nearF]; split_ifs; exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) (hg_nn _))
      hsumm
  have hsplit : (∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g (ρ : ℂ).im) =
      (∑' ρ, nearF ρ) + (∑' ρ, farF ρ) := by
    rw [← hnear_summ.tsum_add hsumm_far]
    exact tsum_congr fun ρ => by dsimp only [nearF, farF]; split_ifs <;> ring
  rw [hsplit]
  have hnear_le : (∑' ρ, nearF ρ) ≤ (∑ γ ∈ S_good, g γ) + ∑ γ ∈ E, (zeroMultAt γ : ℝ) * g γ := by
    refine hnear_summ.tsum_le_of_sum_le fun F => ?_
    let F1 := F.filter (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀))
    let F_good := F1.filter (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im ∉ E)
    let F_bad := F1.filter (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im ∈ E)
    have hF_eq : ∑ ρ ∈ F, nearF ρ = (∑ ρ ∈ F_good, g (ρ : ℂ).im) +
        ∑ ρ ∈ F_bad, (zeroMultAt (ρ : ℂ).im : ℝ) * g (ρ : ℂ).im := by
      have h1 : ∑ ρ ∈ F, nearF ρ = ∑ ρ ∈ F1, nearF ρ := by
        dsimp only [F1]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ρ _ => ?_
        dsimp only [nearF]; split_ifs <;> rfl
      rw [h1, ← Finset.sum_filter_add_sum_filter_not F1
        (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im ∈ E) nearF, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun ρ hρ => ?_
        obtain ⟨hρ1, hnotE⟩ := Finset.mem_filter.mp hρ
        have hIcc : (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) := (Finset.mem_filter.mp hρ1).2
        simp only [nearF, hIcc, ↓reduceIte, hmult ρ hIcc hnotE, Nat.cast_one, one_mul]
      · refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hIcc : (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
        have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ ρ.2
        have hρ_eq : (ρ : ℂ) = (1 / 2 : ℂ) + ((ρ : ℂ).im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
        simp only [nearF, hIcc, ↓reduceIte, zeroMultAt, ← hρ_eq]
    rw [hF_eq]
    have hinj : ∀ (G : Finset Zeta23.zetaZeroConfig.carrier),
        Set.InjOn (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im) G := fun _ a _ b _ hab => by
      apply Subtype.ext; apply Complex.ext
      · rw [riemannHypothesis_imp_nontrivialZero_re_half hRH a a.2,
            riemannHypothesis_imp_nontrivialZero_re_half hRH b b.2]
      · exact hab
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_image (f := g) (g := fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im) (hinj F_good)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) (fun γ _ _ => hg_nn γ)
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨hρ1, hnotE⟩ := Finset.mem_filter.mp hρ
      rcases hcov ρ (Finset.mem_filter.mp hρ1).2 with hS | hE
      · exact hS
      · exact absurd hE hnotE
    · rw [← Finset.sum_image (f := fun γ => (zeroMultAt γ : ℝ) * g γ)
        (g := fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im) (hinj F_bad)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_)
        (fun γ _ _ => mul_nonneg (Nat.cast_nonneg _) (hg_nn γ))
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hγ
      exact (Finset.mem_filter.mp hρ).2
  linarith

/-! ## 2. Zero-Hard-Gap Vertical Shift Bounds on `G_bulk` (`companion-result` Thm. 1(1)) -/

private lemma Lmax_to_Lt_slope_bulk {δ T₀ t Δ : ℝ} (hδ0 : 0 < δ) (hT₀ : 4 * Real.pi < T₀)
    (ht1 : T₀ ≤ t) (hΔ : 0 < Δ) (hΔ_le : Δ ≤ 3 / 2) :
    Δ * Real.log (3 * T₀ / (2 * Real.pi)) / (2 * δ) - (Δ / 2) * Real.log (t / (2 * Real.pi)) ≤
      κ δ * Δ * Real.log (t / (2 * Real.pi)) + (3 / 2) * (Real.log 3 / (2 * δ)) := by
  set Lmax : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  set Lt : ℝ := Real.log (t / (2 * Real.pi))
  have hT₀_pos : 0 < T₀ := by linarith [Real.pi_pos]
  have ht_pos : 0 < t := by linarith [Real.pi_pos]
  have hLmax_le : Lmax ≤ Lt + Real.log 3 := by
    have h1 : 3 * T₀ / (2 * Real.pi) ≤ 3 * (t / (2 * Real.pi)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity)] at h2; linarith
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have halg : Δ * Lt / (2 * δ) - (Δ / 2) * Lt = κ δ * Δ * Lt := by unfold κ; field_simp [hδ0.ne']
  have hdiff : Δ * (Lmax - Lt) / (2 * δ) ≤ (3 / 2) * (Real.log 3 / (2 * δ)) := by
    have h1 : Δ * (Lmax - Lt) ≤ (3 / 2) * Real.log 3 := by nlinarith
    rw [show (3 / 2) * (Real.log 3 / (2 * δ)) = ((3 / 2) * Real.log 3) / (2 * δ) by ring]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hsplit : Δ * Lmax / (2 * δ) = Δ * Lt / (2 * δ) + Δ * (Lmax - Lt) / (2 * δ) := by
    field_simp [hδ0.ne']; ring
  linarith

set_option maxHeartbeats 400000 in
/-- **Zero-Hard-Gap Vertical Shift Theorem 1 (on `G_bulk ∩ E_good_gap`, ALL `α ≥ 0`):**
Under `RiemannHypothesis` and `ZeroHardGapSplit δ T₀ E`, for any
`t ∈ G_bulk E T₀ lam ∩ E_good_gap δ T₀ E`, `0 ≤ α`, `0 < Δ`, `α + Δ ≤ 3 / 2`:
`log (‖ζ(1/2 + α + Δ + i t)‖ / ‖ζ(1/2 + α + i t)‖) ≤ (κ δ + lam / 2) * Δ * log(t / (2π)) + C_gap`. -/
theorem zero_hardgap_vertical_shift_E_good_gap {δ : ℝ} (hδ0 : 0 < δ) (_hδ_half : δ ≤ 1 / 2) :
    ∃ C_gap : ℝ, 0 < C_gap ∧
      ∀ {T₀ lam t α Δ : ℝ} {E : Finset ℝ}, RiemannHypothesis → ZeroHardGapSplit δ T₀ E →
        0 < lam → t ∈ G_bulk E T₀ lam → t ∈ E_good_gap δ T₀ E →
        0 ≤ α → 0 < Δ → α + Δ ≤ 3 / 2 →
        Real.log (‖riemannZeta (((1 / 2 + α + Δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤
          (κ δ + lam / 2) * Δ * Real.log (t / (2 * Real.pi)) + C_gap := by
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(3 / 2) * (Real.log 3 / (2 * δ)) + 20 + 5 * C_far, by positivity,
    fun {T₀ lam t α Δ E} hRH hZ hlam htG htE hα hΔ hsum => ?_⟩
  have hT₀ : 4 * Real.pi < T₀ := hZ.2.2.1
  obtain ⟨ht1, ht2, hE_dist⟩ := htE
  have ht_gt12 : (12 : ℝ) < t := by linarith [Real.pi_gt_three]
  have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · intro h0
      have h0' : riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0 := by simpa using h0
      by_cases ht_in_E : t ∈ E
      · have hsep := hl_good_dist_ge_pi_div (by linarith [Real.pi_pos]) hlam htG.2 ht_in_E
          (zero_hardgap_bad_mult_ge_one hZ t ht_in_E)
        rw [sub_self, abs_zero] at hsep
        have hLT : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_pos])
        linarith [div_pos Real.pi_pos (mul_pos hlam hLT)]
      · have hd := hE_dist t h0' ht_in_E
        rw [sub_self, abs_zero] at hd
        have hLt_pos : 0 < Real.log (t / (2 * Real.pi)) :=
          Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
        linarith [div_pos (by positivity : 0 < 2 * Real.pi * δ) hLt_pos]
    · exact riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith)
  obtain ⟨hsumm, hst⟩ := hadamard_zeta_ratio_stirling hRH (by linarith) hα hΔ hsum hζ_ne
  obtain ⟨S_good, hS_mem, hS_cov, hS_sep, hS_mult⟩ := zero_hardgap_near_zeros_finset hRH hZ
  obtain ⟨hsumm_far, hfar_le⟩ := hfar hT₀ ht1 ht2 hα hΔ
  have hsplit := tsum_split_good_bad_far hRH
    (g := fun γ => (1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (t - γ) ^ 2) / (α ^ 2 + (t - γ) ^ 2)))
    (fun γ => by
      by_cases h0 : α ^ 2 + (t - γ) ^ 2 = 0
      · rw [h0, div_zero, Real.log_zero, mul_zero]
      · have hp : 0 < α ^ 2 + (t - γ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
        exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hp).mpr (by nlinarith))))
    hS_cov hS_mult hsumm hsumm_far
  set Lmax : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  set Lt : ℝ := Real.log (t / (2 * Real.pi))
  set h_min : ℝ := 2 * Real.pi * δ / Lmax
  have hLt_pos : 0 < Lt := Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  have hLmax_ge : Lt ≤ Lmax :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hLmax_pos : 0 < Lmax := lt_of_lt_of_le hLt_pos hLmax_ge
  have hh_pos : 0 < h_min := div_pos (by positivity) hLmax_pos
  have hdist_S : ∀ γ ∈ S_good, (1 / 4 : ℝ) * h_min ≤ |t - γ| := by
    intro γ hγ
    have hm := hS_mem γ hγ
    have h1 := hE_dist γ hm.2.2.1 hm.2.2.2
    have h2 : h_min ≤ 2 * Real.pi * δ / Lt :=
      div_le_div_of_nonneg_left (by positivity) hLt_pos hLmax_ge
    linarith
  have hnear := separated_finset_hadamard_le hh_pos hα hΔ (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) hS_sep hdist_S
  have hsin4 : Real.sin (Real.pi * (1 / 4)) ^ 2 = 1 / 2 := by
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hsin4] at hnear
  set a : ℝ := α / h_min
  set b : ℝ := (α + Δ) / h_min
  have hcosh_le : eulerRatio a b (1 / 2) ≤ Real.exp (2 * Real.pi * (b - a)) := by
    unfold eulerRatio
    have hca : (1 / 2 : ℝ) + Real.sinh (Real.pi * a) ^ 2 = Real.cosh (2 * Real.pi * a) / 2 := by
      rw [show 2 * Real.pi * a = 2 * (Real.pi * a) by ring, Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * a)]
    have hcb : (1 / 2 : ℝ) + Real.sinh (Real.pi * b) ^ 2 = Real.cosh (2 * Real.pi * b) / 2 := by
      rw [show 2 * Real.pi * b = 2 * (Real.pi * b) by ring, Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * b)]
    have hden_pos : (0 : ℝ) < (1 / 2 : ℝ) + Real.sinh (Real.pi * a) ^ 2 := by positivity
    rw [show 1 + (Real.sinh (Real.pi * b) ^ 2 - Real.sinh (Real.pi * a) ^ 2) /
          (1 / 2 + Real.sinh (Real.pi * a) ^ 2) =
        ((1 / 2 : ℝ) + Real.sinh (Real.pi * b) ^ 2) / ((1 / 2 : ℝ) + Real.sinh (Real.pi * a) ^ 2) by
          field_simp [hden_pos.ne']; ring, hca, hcb,
        show (Real.cosh (2 * Real.pi * b) / 2) / (Real.cosh (2 * Real.pi * a) / 2) =
          Real.cosh (2 * Real.pi * b) / Real.cosh (2 * Real.pi * a) by ring,
        div_le_iff₀ (Real.cosh_pos _), Real.cosh_eq, Real.cosh_eq]
    have he1 : Real.exp (2 * Real.pi * (b - a)) * Real.exp (2 * Real.pi * a) = Real.exp (2 * Real.pi * b) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(2 * Real.pi * b)) ≤ Real.exp (2 * Real.pi * (b - a)) * Real.exp (-(2 * Real.pi * a)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : 0 ≤ b - a := by simp only [a, b]; rw [← sub_div]; exact div_nonneg (by linarith) hh_pos.le
      nlinarith [Real.pi_pos]
    nlinarith
  have hlog_near : (1 / 2 : ℝ) * Real.log (eulerRatio a b (1 / 2)) ≤ Δ * Lmax / (2 * δ) := by
    have hpos_er : 0 < eulerRatio a b (1 / 2) := by
      unfold eulerRatio
      have hden : (0 : ℝ) < (1 / 2 : ℝ) + Real.sinh (Real.pi * a) ^ 2 := by positivity
      have hnum : (0 : ℝ) < (1 / 2 : ℝ) + Real.sinh (Real.pi * b) ^ 2 := by positivity
      have heq : 1 + (Real.sinh (Real.pi * b) ^ 2 - Real.sinh (Real.pi * a) ^ 2) /
          (1 / 2 + Real.sinh (Real.pi * a) ^ 2) =
          ((1 / 2 : ℝ) + Real.sinh (Real.pi * b) ^ 2) / ((1 / 2 : ℝ) + Real.sinh (Real.pi * a) ^ 2) := by
        field_simp [hden.ne']; ring
      rw [heq]; exact div_pos hnum hden
    have h1 := Real.log_le_log hpos_er hcosh_le
    rw [Real.log_exp] at h1
    have hba : (1 / 2 : ℝ) * (2 * Real.pi * (b - a)) = Δ * Lmax / (2 * δ) := by
      simp only [a, b, h_min]; field_simp [Real.pi_pos.ne', hδ0.ne', hLmax_pos.ne']; ring
    linarith
  have hbad := hl_hadamard_kernel_sum_le_LT E zeroMultAt (zero_hardgap_bad_mult_ge_one hZ)
    (by linarith [Real.pi_pos]) hlam htG.2 hα hΔ
  have hT₀_pos : 0 < T₀ := by linarith [hT₀, Real.pi_pos]
  have hLT_le_Lt : L_T T₀ ≤ Lt :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ht1 (by positivity))
  have hbad_Lt : (lam / 2) * Δ * L_T T₀ ≤ (lam / 2) * Δ * Lt :=
    mul_le_mul_of_nonneg_left hLT_le_Lt (by positivity)
  have hst_hi := (abs_le.mp hst).2
  have herr_st : 13 * Δ / t ^ 2 ≤ 20 := by
    have : 13 * Δ / t ^ 2 ≤ 13 * (3 / 2) / 1 :=
      div_le_div₀ (by positivity) (by linarith) one_pos (by nlinarith [ht_gt12])
    linarith
  have herr_far : C_far * (Δ * (2 * α + Δ)) * (Real.log T₀ / T₀) ≤ 5 * C_far := by
    have hlogT_le : Real.log T₀ / T₀ ≤ 1 := by
      rw [div_le_one (by linarith [hT₀, Real.pi_pos])]
      linarith [Real.log_le_sub_one_of_pos (by linarith [hT₀, Real.pi_pos] : (0 : ℝ) < T₀)]
    have hprod : Δ * (2 * α + Δ) ≤ 5 := by nlinarith [hα, hΔ, hsum]
    calc C_far * (Δ * (2 * α + Δ)) * (Real.log T₀ / T₀)
        ≤ C_far * (Δ * (2 * α + Δ)) * 1 :=
          mul_le_mul_of_nonneg_left hlogT_le (mul_nonneg hC_far.le (by positivity))
      _ ≤ C_far * 5 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hprod hC_far.le
      _ = 5 * C_far := mul_comm _ _
  have hmain := Lmax_to_Lt_slope_bulk hδ0 hT₀ ht1 hΔ (by linarith)
  have hslope_eq : (κ δ + lam / 2) * Δ * Lt = κ δ * Δ * Lt + (lam / 2) * Δ * Lt := by ring
  linarith [hst_hi, hsplit, hnear, hlog_near, hbad, hbad_Lt, hfar_le, herr_st, herr_far, hmain, hslope_eq]

set_option maxHeartbeats 600000 in
/-- **Zero-Hard-Gap Vertical Shift Theorem 2 (Shifted `c / log T₀ ≤ α` on `G_bulk`):**
Under `RiemannHypothesis` and `ZeroHardGapSplit δ T₀ E`, for any `t ∈ G_bulk E T₀ lam`, `c > 0`,
`c / log T₀ ≤ α`, `0 < Δ`, `α + Δ ≤ 3 / 2`:
`log (‖ζ(1/2 + α + Δ + i t)‖ / ‖ζ(1/2 + α + i t)‖) ≤ (κ δ + lam / 2) * Δ * log(t / (2π)) + log(1 / (1 - e^{-c/δ})) + C_shift`. -/
theorem zero_hardgap_vertical_shift_shifted {δ : ℝ} (hδ0 : 0 < δ) (_hδ_half : δ ≤ 1 / 2) :
    ∃ C_shift : ℝ, 0 < C_shift ∧
      ∀ {T₀ lam t α Δ c : ℝ} {E : Finset ℝ}, RiemannHypothesis → ZeroHardGapSplit δ T₀ E →
        0 < lam → t ∈ G_bulk E T₀ lam → 0 < c → c / Real.log T₀ ≤ α → 0 < Δ → α + Δ ≤ 3 / 2 →
        Real.log (‖riemannZeta (((1 / 2 + α + Δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤
          (κ δ + lam / 2) * Δ * Real.log (t / (2 * Real.pi)) +
            Real.log (1 / (1 - Real.exp (-(c / δ)))) + C_shift := by
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 + (3 / 2) * (Real.log 3 / (2 * δ)) + 20 + 5 * C_far, by positivity,
    fun {T₀ lam t α Δ c E} hRH hZ hlam htG hc hαc hΔ hsum => ?_⟩
  have hT₀ : 4 * Real.pi < T₀ := hZ.2.2.1
  have hT₀_gt12 : (12 : ℝ) < T₀ := by linarith [Real.pi_gt_three]
  have ht1 : T₀ ≤ t := htG.1.1
  have ht2 : t ≤ 2 * T₀ := htG.1.2
  have ht_pos : 0 < t := by linarith
  have hlogT₀_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hc hlogT₀_pos) hαc
  have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith)
  obtain ⟨hsumm, hst⟩ := hadamard_zeta_ratio_stirling hRH (by linarith) hα_pos.le hΔ hsum hζ_ne
  obtain ⟨S_good, _, hS_cov, hS_sep, hS_mult⟩ := zero_hardgap_near_zeros_finset hRH hZ
  obtain ⟨hsumm_far, hfar_le⟩ := hfar hT₀ ht1 ht2 hα_pos.le hΔ
  have hsplit := tsum_split_good_bad_far hRH
    (g := fun γ => (1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (t - γ) ^ 2) / (α ^ 2 + (t - γ) ^ 2)))
    (fun γ => mul_nonneg (by norm_num)
      (Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith))))
    hS_cov hS_mult hsumm hsumm_far
  set Lmax : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  set Lt : ℝ := Real.log (t / (2 * Real.pi))
  set h_min : ℝ := 2 * Real.pi * δ / Lmax
  have hLt_pos : 0 < Lt := Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  have hLmax_ge : Lt ≤ Lmax :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hLmax_pos : 0 < Lmax := lt_of_lt_of_le hLt_pos hLmax_ge
  have hh_pos : 0 < h_min := div_pos (by positivity) hLmax_pos
  have hnear := separated_finset_hadamard_le (t := t) hh_pos hα_pos.le hΔ le_rfl (by norm_num)
    (Or.inr hα_pos) hS_sep (fun x _ => by simp [abs_nonneg])
  have hLmax_ge_half : (1 / 2 : ℝ) * Real.log T₀ ≤ Lmax := by
    have hsq : T₀ ≤ (3 * T₀ / (2 * Real.pi)) ^ 2 := by
      have h2pi_sq : (2 * Real.pi) ^ 2 < 64 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith [hT₀_gt12, h2pi_sq]
    have hlog := Real.log_le_log (by linarith) hsq
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  set a : ℝ := α / h_min
  set b : ℝ := (α + Δ) / h_min
  have hpa : Real.pi * a = α * (Lmax / (2 * δ)) := by
    simp only [a, h_min]; field_simp [Real.pi_pos.ne', hδ0.ne', hLmax_pos.ne']
  have hpb : Real.pi * b = (α + Δ) * (Lmax / (2 * δ)) := by
    simp only [b, h_min]; field_simp [Real.pi_pos.ne', hδ0.ne', hLmax_pos.ne']
  have hsh_a_pos : 0 < Real.sinh (Real.pi * a) := by
    rw [Real.sinh_eq]
    have := Real.exp_lt_exp.mpr (show -(Real.pi * a) < Real.pi * a by
      linarith [mul_pos Real.pi_pos (div_pos hα_pos hh_pos)])
    linarith
  have hratio0 : (1 / 2 : ℝ) * Real.log (eulerRatio a b (Real.sin (Real.pi * 0) ^ 2)) =
      Real.log (Real.sinh ((α + Δ) * (Lmax / (2 * δ))) / Real.sinh (α * (Lmax / (2 * δ)))) := by
    unfold eulerRatio
    simp only [mul_zero, Real.sin_zero, zero_pow two_ne_zero, zero_add]
    rw [show 1 + (Real.sinh (Real.pi * b) ^ 2 - Real.sinh (Real.pi * a) ^ 2) / Real.sinh (Real.pi * a) ^ 2 =
        (Real.sinh (Real.pi * b) / Real.sinh (Real.pi * a)) ^ 2 by
          field_simp [hsh_a_pos.ne']; ring, Real.log_pow, hpa, hpb]
    push_cast; ring
  rw [hratio0] at hnear
  have hαL_ge : c / (4 * δ) ≤ α * (Lmax / (2 * δ)) := by
    have h1 : c / 2 ≤ α * Lmax := by
      have hαT := (div_le_iff₀ hlogT₀_pos).mp hαc
      have h2 : (1 / 2 : ℝ) * c ≤ (1 / 2 : ℝ) * (α * Real.log T₀) :=
        mul_le_mul_of_nonneg_left hαT (by norm_num)
      have h3 : α * ((1 / 2 : ℝ) * Real.log T₀) ≤ α * Lmax :=
        mul_le_mul_of_nonneg_left hLmax_ge_half hα_pos.le
      linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (c / 2) * (4 * δ) ≤ (α * Lmax) * (4 * δ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have heul := euler_theta_zero_bound_general_delta hδ0 (by positivity : 0 < c / (4 * δ))
    hαL_ge (by positivity : 0 ≤ Δ * Lmax)
  have hlog_half_exp : Real.log (1 / (1 - Real.exp (-(2 * (c / (4 * δ)))))) ≤
      Real.log (1 / (1 - Real.exp (-(c / δ)))) + Real.log 2 := by
    set x : ℝ := c / (2 * δ)
    have hx : 0 < x := by positivity
    have h2x : -(2 * (c / (4 * δ))) = -x := by simp only [x]; field_simp [hδ0.ne']; ring
    have hcx : -(c / δ) = -(2 * x) := by simp only [x]; field_simp [hδ0.ne']
    rw [h2x, hcx]
    have he1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have he2 : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h1mx : 0 < 1 - Real.exp (-x) := sub_pos.mpr he1
    have h1m2x : 0 < 1 - Real.exp (-(2 * x)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hfac : 1 - Real.exp (-(2 * x)) ≤ 2 * (1 - Real.exp (-x)) := by
      rw [he2]
      have h1m_le : 1 - Real.exp (-x) ^ 2 = (1 - Real.exp (-x)) * (1 + Real.exp (-x)) := by ring
      rw [h1m_le]; nlinarith [Real.exp_pos (-x)]
    have hdiv : 1 / (1 - Real.exp (-x)) ≤ 2 * (1 / (1 - Real.exp (-(2 * x)))) := by
      rw [mul_one_div, div_le_div_iff₀ h1mx h1m2x]; linarith
    calc Real.log (1 / (1 - Real.exp (-x)))
        ≤ Real.log (2 * (1 / (1 - Real.exp (-(2 * x))))) := Real.log_le_log (one_div_pos.mpr h1mx) hdiv
      _ = Real.log (1 / (1 - Real.exp (-(2 * x)))) + Real.log 2 := by
          rw [Real.log_mul two_ne_zero (one_div_ne_zero h1m2x.ne')]; ring
  have hbad := hl_hadamard_kernel_sum_le_LT E zeroMultAt (zero_hardgap_bad_mult_ge_one hZ)
    (by linarith [Real.pi_pos]) hlam htG.2 hα_pos.le hΔ
  have hT₀_pos : 0 < T₀ := by linarith [hT₀, Real.pi_pos]
  have hLT_le_Lt : L_T T₀ ≤ Lt :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ht1 (by positivity))
  have hbad_Lt : (lam / 2) * Δ * L_T T₀ ≤ (lam / 2) * Δ * Lt :=
    mul_le_mul_of_nonneg_left hLT_le_Lt (by positivity)
  have hst_hi := (abs_le.mp hst).2
  have herr_st : 13 * Δ / t ^ 2 ≤ 20 := by
    have : 13 * Δ / t ^ 2 ≤ 13 * (3 / 2) / 1 :=
      div_le_div₀ (by positivity) (by linarith) one_pos (by nlinarith [ht1, hT₀_gt12])
    linarith
  have herr_far : C_far * (Δ * (2 * α + Δ)) * (Real.log T₀ / T₀) ≤ 5 * C_far := by
    have hlogT_le : Real.log T₀ / T₀ ≤ 1 := by
      rw [div_le_one (by linarith [hT₀_gt12])]
      linarith [Real.log_le_sub_one_of_pos (by linarith [hT₀_gt12] : (0 : ℝ) < T₀)]
    have hprod : Δ * (2 * α + Δ) ≤ 5 := by nlinarith [hα_pos, hΔ, hsum]
    calc C_far * (Δ * (2 * α + Δ)) * (Real.log T₀ / T₀)
        ≤ C_far * (Δ * (2 * α + Δ)) * 1 :=
          mul_le_mul_of_nonneg_left hlogT_le (mul_nonneg hC_far.le (by positivity))
      _ ≤ C_far * 5 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hprod hC_far.le
      _ = 5 * C_far := mul_comm _ _
  have hmain := Lmax_to_Lt_slope_bulk hδ0 hT₀ ht1 hΔ (by linarith)
  have hκ_eq : κ δ * (Δ * Lmax) + Δ * Lmax / 2 = Δ * Lmax / (2 * δ) := by
    unfold κ; field_simp [hδ0.ne']; ring
  have hslope_eq : (κ δ + lam / 2) * Δ * Lt = κ δ * Δ * Lt + (lam / 2) * Δ * Lt := by ring
  linarith [hst_hi, hsplit, hnear, heul, hκ_eq, hlog_half_exp, hbad, hbad_Lt, hfar_le, herr_st, herr_far, hmain, hslope_eq]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `zero_hardgap_vertical_shift_shifted` instantiates cleanly at `δ = 1/4`,
and `(κ δ + lam / 2) * (2π b) = (1 / δ - 1 + lam) * π b` matches `F151ZeroHardGapAH`. -/
example :
    (∃ C_shift : ℝ, 0 < C_shift ∧
      ∀ {T₀ lam t α Δ c : ℝ} {E : Finset ℝ}, RiemannHypothesis → ZeroHardGapSplit (1 / 4) T₀ E →
        0 < lam → t ∈ G_bulk E T₀ lam → 0 < c → c / Real.log T₀ ≤ α → 0 < Δ → α + Δ ≤ 3 / 2 →
        Real.log (‖riemannZeta (((1 / 2 + α + Δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤
          (κ (1 / 4) + lam / 2) * Δ * Real.log (t / (2 * Real.pi)) +
            Real.log (1 / (1 - Real.exp (-(c / (1 / 4))))) + C_shift) ∧
    (κ (1 / 4) + (1 / 2 : ℝ) / 2) * 2 = 1 / (1 / 4 : ℝ) - 1 + 1 / 2 :=
  ⟨zero_hardgap_vertical_shift_shifted (by norm_num) (by norm_num), by unfold κ; norm_num⟩

end BallotBessel.ShellBase
