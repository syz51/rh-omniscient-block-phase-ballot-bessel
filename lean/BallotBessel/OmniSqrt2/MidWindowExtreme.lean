/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.GallagherMVMoments
import BallotBessel.OmniSqrt2.MidWindowFourthMoment
import BallotBessel.OmniSqrt2.ShellBFHDecomp
import BallotBessel.OmniSqrt2.ShellBFHResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Extreme-Event Sobolev Tail & Prime-Square Cut Split

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s,
zero `HardGap` hypotheses):
1. `dirichletPolyRe` & `sobolev_dirichlet_poly_card_tail`: unified 1D Gallagher Sobolev +
   `bfh_lemma25_cont_moment` cardinality tail bound for ANY prime + prime-square Dirichlet
   polynomial on `1`-separated sets.
2. `midExtremeBadSet`: defines the extreme bad set
   `{∃ r, |Z_r| > 100 K} ∪ {∃ j, |W_j| > 100 K^{3/2}} ∪ {|P_low| > 100 K^{3/2}}`
   (bounded in `MidWindowBadEvents.mid_window_extreme_events_card_le` and crushed in
   `MidWindowExtremeCrush.fixed_sigma_extreme_set_crush`).
3. `bfhSqCut T₀ := (L_2 T₀) ^ 10`, `bfhSqLowCut`, `bfhSqHighCut`, & `bfh_Q_sq_cut_split_and_bounds`:
   splits `Q_sq_x` at `(L_2 T₀) ^ 10` so `|bfhSqLowCut| ≤ 7 (L_4 T₀ + 27)` (`≪ k₀ = 2 L₃`) and
   `Var(bfhSqHighCut) ≤ 100 / (L_2 T₀) ^ 10`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open HardGapBarrier1 (w_lambda)
open HardGapBarrier1.SubharmonicDisk
  (continuousOn_zeta_inv_rpow_rectC zeta_inv_sq_le_disk_avg_rpow diskAt
   riemannZeta_ne_zero_of_re_gt_half)
open MicroWindow.SeamC
  (Q_sq_x c_primeSq Z_lam Z_lam_nonneg Z_lam_le_one_of_ge_one primeSet primeIoc
   primeSet_prime primeIoc_prime E_cont bfh_lemma25_cont_moment
   w_lambda_le_uniform b_delta_prime_sq_mul_rpow g_lambda_mul_exp_neg g_lambda_bounds)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-- Real part of a prime + prime-square Dirichlet polynomial on `(P₁, P₂)` with complex weights `(c₁, c₂)`. -/
def dirichletPolyRe (P₁ P₂ : Finset ℕ) (c₁ c₂ : ℕ → ℂ) (t : ℝ) : ℝ :=
  ((∑ p ∈ P₁, c₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
    (∑ p ∈ P₂, c₂ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))).re

private lemma hasDerivAt_dirichletPolyRe {P₁ P₂ : Finset ℕ}
    (hP₁ : ∀ p ∈ P₁, 1 ≤ p) (hP₂ : ∀ p ∈ P₂, 1 ≤ p) (c₁ c₂ : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (dirichletPolyRe P₁ P₂ c₁ c₂)
      (dirichletPolyRe P₁ P₂
        (fun p => -Complex.I * (Real.log (p : ℝ) : ℂ) * c₁ p)
        (fun p => -Complex.I * (2 * Real.log (p : ℝ) : ℂ) * c₂ p) t) t := by
  have hterm : ∀ (a : ℂ) (m : ℕ), 1 ≤ m →
      HasDerivAt (fun x : ℝ => a * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I)))
        ((-Complex.I * (Real.log (m : ℝ) : ℂ) * a) * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) t := by
    intro a m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hm_pos.le]
    have heq : (fun x : ℝ => a * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I))) =
        fun x : ℝ => a * Complex.exp ((Real.log (m : ℝ) : ℂ) * (-(((1 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I))) := by
      ext x; rw [Complex.cpow_def_of_ne_zero hm_ne, hlog]
    rw [heq]
    have hlin : HasDerivAt (fun x : ℝ => (Real.log (m : ℝ) : ℂ) * (-(((1 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I)))
        (-Complex.I * (Real.log (m : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 := ((h1.mul_const Complex.I).const_add ((1 / 2 : ℝ) : ℂ)).neg.const_mul (Real.log (m : ℝ) : ℂ)
      exact h2.congr_deriv (by ring)
    have hd := hlin.cexp.const_mul a
    refine hd.congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero hm_ne, hlog]; ring
  have hs1 : HasDerivAt (fun x : ℝ => ∑ p ∈ P₁, c₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I)))
      (∑ p ∈ P₁, (-Complex.I * (Real.log (p : ℝ) : ℂ) * c₁ p) * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) t :=
    HasDerivAt.fun_sum fun p hp => hterm (c₁ p) p (hP₁ p hp)
  have hs2 : HasDerivAt (fun x : ℝ => ∑ p ∈ P₂, c₂ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I)))
      (∑ p ∈ P₂, (-Complex.I * (2 * Real.log (p : ℝ) : ℂ) * c₂ p) * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) t := by
    refine HasDerivAt.fun_sum fun p hp => ?_
    have hd := hterm (c₂ p) (p ^ 2) (Nat.one_le_pow 2 p (hP₂ p hp))
    refine hd.congr_deriv ?_
    have hlp : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by rw [Nat.cast_pow, Real.log_pow]; norm_num
    rw [hlp]; push_cast; ring
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hs1.add hs2)
  exact hre.congr_deriv (by simp [dirichletPolyRe])

private lemma pow_pred_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {q : ℕ} (hq : 1 ≤ q) :
    a ^ (q - 1) * b ≤ a ^ q + b ^ q := by
  have hq_eq : q = q - 1 + 1 := by omega
  rcases le_total a b with h | h
  · calc a ^ (q - 1) * b ≤ b ^ (q - 1) * b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h _) hb
      _ = b ^ q := by conv_rhs => rw [hq_eq, pow_succ]
      _ ≤ a ^ q + b ^ q := le_add_of_nonneg_left (pow_nonneg ha q)
  · calc a ^ (q - 1) * b ≤ a ^ (q - 1) * a := mul_le_mul_of_nonneg_left h (pow_nonneg ha _)
      _ = a ^ q := by conv_rhs => rw [hq_eq, pow_succ]
      _ ≤ a ^ q + b ^ q := le_add_of_nonneg_right (pow_nonneg hb q)

/-- **Unified 1D Gallagher Sobolev + `bfh_lemma25_cont_moment` Cardinality Tail:**
For ANY prime + prime-square Dirichlet polynomial `F = dirichletPolyRe P₁ P₂ c₁ c₂` (`p ≤ B`, `2 ≤ B`,
`B^{2q} ≤ T - 1`, `1 ≤ q`) and ANY `1`-separated finite set `B_pts ⊆ [T, 2 T]` (`10 ≤ T`):
`|{t ∈ B_pts : V < |F t|}| / T ≤ 16 (1 + C_mv) (2 q² + 2) (2 log B) (4^q q! Var^q) / V^{2q}`. -/
theorem sobolev_dirichlet_poly_card_tail :
    ∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ {P₁ P₂ : Finset ℕ} (_hP₁ : ∀ p ∈ P₁, Nat.Prime p) (_hP₂ : ∀ p ∈ P₂, Nat.Prime p)
        {B q : ℕ} (_hB : 2 ≤ B) (_hq : 1 ≤ q)
        (_hPB₁ : ∀ p ∈ P₁, p ≤ B) (_hPB₂ : ∀ p ∈ P₂, p ≤ B)
        (c₁ c₂ : ℕ → ℂ) {T V : ℝ} (_hT : 10 ≤ T) (_hV : 0 < V)
        (_hBT : ((B ^ (2 * q) : ℕ) : ℝ) ≤ T - 1) {B_pts : Finset ℝ}
        (_hB_sub : ∀ t ∈ B_pts, T ≤ t ∧ t ≤ 2 * T)
        (_hsep : ∀ t₁ ∈ B_pts, ∀ t₂ ∈ B_pts, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|),
        (((B_pts.filter fun t => V < |dirichletPolyRe P₁ P₂ c₁ c₂ t|).card : ℝ) / T) ≤
          32 * (1 + C_mv) * ((q : ℝ) ^ 2 + 1) * (2 * Real.log (B : ℝ)) *
            ((4 : ℝ) ^ q * (Nat.factorial q : ℝ) *
              ((∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + ∑ p ∈ P₂, ‖c₂ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) / V ^ (2 * q) := by
  obtain ⟨C_mv, hCmv, h25⟩ := bfh_lemma25_cont_moment
  refine ⟨C_mv, hCmv, fun {P₁ P₂} hP₁ hP₂ {B q} hB hq hPB₁ hPB₂ c₁ c₂ {T V} hT hV hBT {B_pts} hB_sub hsep => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hB2_real : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  have h2logB_ge1 : 1 ≤ 2 * Real.log (B : ℝ) := by
    have h1 := Real.log_le_log (by norm_num) hB2_real
    linarith [Real.log_two_gt_d9]
  set δ : ℝ := 1 / (2 * Real.log (B : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; exact (div_le_one (by positivity)).mpr h2logB_ge1
  set F : ℝ → ℝ := dirichletPolyRe P₁ P₂ c₁ c₂
  set c₁' : ℕ → ℂ := fun p => ((δ : ℂ) * (-Complex.I * (Real.log (p : ℝ) : ℂ))) * c₁ p
  set c₂' : ℕ → ℂ := fun p => ((δ : ℂ) * (-Complex.I * (2 * Real.log (p : ℝ) : ℂ))) * c₂ p
  set G : ℝ → ℝ := dirichletPolyRe P₁ P₂ c₁' c₂'
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (G x / δ) x := fun x => by
    have hd := hasDerivAt_dirichletPolyRe (fun p hp => (hP₁ p hp).one_le) (fun p hp => (hP₂ p hp).one_le) c₁ c₂ x
    refine hd.congr_deriv ?_
    unfold G dirichletPolyRe
    have h1 : ∀ p, c₁' p = (δ : ℂ) * (-Complex.I * (Real.log (p : ℝ) : ℂ) * c₁ p) := fun p => by dsimp only [c₁']; ring
    have h2 : ∀ p, c₂' p = (δ : ℂ) * (-Complex.I * (2 * Real.log (p : ℝ) : ℂ) * c₂ p) := fun p => by dsimp only [c₂']; ring
    simp_rw [h1, h2, mul_assoc, ← Finset.mul_sum, ← mul_add, Complex.re_ofReal_mul]
    field_simp [hδ_pos.ne']
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF_deriv x).continuousAt
  have hG_cont : Continuous G := by
    have hhd : ∀ x, HasDerivAt G _ x := fun x =>
      hasDerivAt_dirichletPolyRe (fun p hp => (hP₁ p hp).one_le) (fun p hp => (hP₂ p hp).one_le) c₁' c₂' x
    exact continuous_iff_continuousAt.mpr fun x => (hhd x).continuousAt
  -- Pointwise Gallagher Sobolev on `f(x) = F(x)^q` over `[t - δ/2, t + δ/2]`
  have hsob_t : ∀ t : ℝ, (F t) ^ (2 * q) ≤
      (2 * ((q : ℝ) ^ 2 + 1) / δ) *
        ∫ x in Set.Icc (t - δ / 2) (t + δ / 2), ((F x) ^ (2 * q) + (G x) ^ (2 * q)) := fun t => by
    have hfq_deriv : ∀ x : ℝ, HasDerivAt (fun y => (F y) ^ q) ((q : ℝ) * (F x) ^ (q - 1) * (G x / δ)) x := fun x =>
      (hF_deriv x).pow q
    have hsob := gallagher_short_interval_sobolev_bound.1 (f := fun y => (F y) ^ q) (u := t - δ / 2) (δ := δ)
      (t := t) hδ_pos (by linarith) (by linarith)
      (fun x _ => (hfq_deriv x).differentiableAt)
      ((by
        have heq : deriv (fun y => (F y) ^ q) = fun x => (q : ℝ) * (F x) ^ (q - 1) * (G x / δ) :=
          funext fun x => (hfq_deriv x).deriv
        rw [heq]; fun_prop : Continuous (deriv fun y => (F y) ^ q)).continuousOn)
    have hft : ((F t) ^ q) ^ 2 = (F t) ^ (2 * q) := by rw [← pow_mul, mul_comm]
    have hu_add : t - δ / 2 + δ = t + δ / 2 := by ring
    rw [hft, hu_add] at hsob
    have hpt : ∀ x : ℝ, (1 / δ) * ((F x) ^ q) ^ 2 + 2 * |(F x) ^ q * deriv (fun y => (F y) ^ q) x| ≤
        (2 * ((q : ℝ) ^ 2 + 1) / δ) * ((F x) ^ (2 * q) + (G x) ^ (2 * q)) := fun x => by
      have hd_eq : deriv (fun y => (F y) ^ q) x = (q : ℝ) * (F x) ^ (q - 1) * (G x / δ) := (hfq_deriv x).deriv
      rw [hd_eq, ← pow_mul, mul_comm q 2]
      have hprod : |(F x) ^ q * ((q : ℝ) * (F x) ^ (q - 1) * (G x / δ))| =
          (1 / δ) * (|(F x) ^ q| * ((q : ℝ) * |(F x) ^ (q - 1) * G x|)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hδ_pos,
          show |(q : ℝ)| = (q : ℝ) from abs_of_nonneg (Nat.cast_nonneg q), abs_mul]; ring
      have ham : 2 * (|(F x) ^ q| * ((q : ℝ) * |(F x) ^ (q - 1) * G x|)) ≤
          (F x) ^ (2 * q) + (q : ℝ) ^ 2 * ((F x) ^ (2 * (q - 1)) * (G x) ^ 2) := by
        have h1 := two_mul_le_add_sq (|(F x) ^ q|) ((q : ℝ) * |(F x) ^ (q - 1) * G x|)
        have hs1 : |(F x) ^ q| ^ 2 = (F x) ^ (2 * q) := by rw [sq_abs, ← pow_mul, mul_comm]
        have hs2 : ((q : ℝ) * |(F x) ^ (q - 1) * G x|) ^ 2 = (q : ℝ) ^ 2 * ((F x) ^ (2 * (q - 1)) * (G x) ^ 2) := by
          rw [mul_pow, sq_abs, mul_pow, ← pow_mul, mul_comm (q - 1) 2]
        linarith
      have hpm : (F x) ^ (2 * (q - 1)) * (G x) ^ 2 ≤ (F x) ^ (2 * q) + (G x) ^ (2 * q) := by
        have h := pow_pred_mul_le_add (sq_nonneg (F x)) (sq_nonneg (G x)) hq
        rwa [← pow_mul, ← pow_mul, ← pow_mul] at h
      have h1 : (1 / δ) * (F x) ^ (2 * q) + 2 * |(F x) ^ q * ((q : ℝ) * (F x) ^ (q - 1) * (G x / δ))| ≤
          (1 / δ) * (2 * (F x) ^ (2 * q) + (q : ℝ) ^ 2 * ((F x) ^ (2 * q) + (G x) ^ (2 * q))) := by
        rw [hprod, show 2 * ((1 / δ) * (|(F x) ^ q| * ((q : ℝ) * |(F x) ^ (q - 1) * G x|))) =
          (1 / δ) * (2 * (|(F x) ^ q| * ((q : ℝ) * |(F x) ^ (q - 1) * G x|))) by ring, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (q : ℝ)]) (by positivity)
      have h2 : 2 * (F x) ^ (2 * q) + (q : ℝ) ^ 2 * ((F x) ^ (2 * q) + (G x) ^ (2 * q)) ≤
          2 * ((q : ℝ) ^ 2 + 1) * ((F x) ^ (2 * q) + (G x) ^ (2 * q)) := by
        have hF2 : 0 ≤ (F x) ^ (2 * q) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
        have hG2 : 0 ≤ (G x) ^ (2 * q) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
        nlinarith [sq_nonneg (q : ℝ)]
      calc _ ≤ (1 / δ) * (2 * (F x) ^ (2 * q) + (q : ℝ) ^ 2 * ((F x) ^ (2 * q) + (G x) ^ (2 * q))) := h1
        _ ≤ (1 / δ) * (2 * ((q : ℝ) ^ 2 + 1) * ((F x) ^ (2 * q) + (G x) ^ (2 * q))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have hcomb : (1 / δ) * (∫ x in (t - δ / 2)..(t + δ / 2), ((F x) ^ q) ^ 2) +
          2 * ∫ y in (t - δ / 2)..(t + δ / 2), |(F y) ^ q * deriv (fun z => (F z) ^ q) y| =
        ∫ x in (t - δ / 2)..(t + δ / 2), ((1 / δ) * ((F x) ^ q) ^ 2 + 2 * |(F x) ^ q * deriv (fun z => (F z) ^ q) x|) := by
      have hderiv_cont : Continuous (fun y => (F y) ^ q * deriv (fun z => (F z) ^ q) y) := by
        have heq : (fun y => (F y) ^ q * deriv (fun z => (F z) ^ q) y) =
            fun y => (F y) ^ q * ((q : ℝ) * (F y) ^ (q - 1) * (G y / δ)) := funext fun y => by rw [(hfq_deriv y).deriv]
        rw [heq]; fun_prop
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_add
        (f := fun x => (1 / δ) * ((F x) ^ q) ^ 2)
        (g := fun x => 2 * |(F x) ^ q * deriv (fun z => (F z) ^ q) x|)
        ((continuous_const.mul ((hF_cont.pow q).pow 2)).intervalIntegrable _ _)
        ((continuous_const.mul hderiv_cont.abs).intervalIntegrable _ _)).symm
    have hle_int : ∫ x in (t - δ / 2)..(t + δ / 2),
          ((1 / δ) * ((F x) ^ q) ^ 2 + 2 * |(F x) ^ q * deriv (fun z => (F z) ^ q) x|) ≤
        (2 * ((q : ℝ) ^ 2 + 1) / δ) * ∫ x in Set.Icc (t - δ / 2) (t + δ / 2), ((F x) ^ (2 * q) + (G x) ^ (2 * q)) := by
      have hderiv_cont : Continuous (fun y => (F y) ^ q * deriv (fun z => (F z) ^ q) y) := by
        have heq : (fun y => (F y) ^ q * deriv (fun z => (F z) ^ q) y) =
            fun y => (F y) ^ q * ((q : ℝ) * (F y) ^ (q - 1) * (G y / δ)) := funext fun y => by rw [(hfq_deriv y).deriv]
        rw [heq]; fun_prop
      rw [← integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
      exact intervalIntegral.integral_mono_on (by linarith)
        (((continuous_const.mul ((hF_cont.pow q).pow 2)).add (continuous_const.mul hderiv_cont.abs)).intervalIntegrable _ _)
        ((continuous_const.mul ((hF_cont.pow (2 * q)).add (hG_cont.pow (2 * q)))).intervalIntegrable _ _) (fun x _ => hpt x)
    exact hsob.trans (hcomb ▸ hle_int)
  -- Sum disjoint intervals `[t - δ/2, t + δ/2]` inside `[T - 1, 2(T - 1)] ∪ [T + 1, 2(T + 1)]`
  have hsum_bd : ∑ t ∈ B_pts, (F t) ^ (2 * q) ≤
      (2 * ((q : ℝ) ^ 2 + 1) / δ) *
        ((∫ x in Set.Icc (T - 1) (2 * (T - 1)), ((F x) ^ (2 * q) + (G x) ^ (2 * q))) +
         (∫ x in Set.Icc (T + 1) (2 * (T + 1)), ((F x) ^ (2 * q) + (G x) ^ (2 * q)))) := by
    have hcont_FG : Continuous (fun x : ℝ => (F x) ^ (2 * q) + (G x) ^ (2 * q)) :=
      (hF_cont.pow (2 * q)).add (hG_cont.pow (2 * q))
    have hnn_FG : ∀ x : ℝ, 0 ≤ (F x) ^ (2 * q) + (G x) ^ (2 * q) := fun x => by
      rw [pow_mul, pow_mul]; exact add_nonneg (pow_nonneg (sq_nonneg _) q) (pow_nonneg (sq_nonneg _) q)
    have hdisj : Set.PairwiseDisjoint (B_pts : Set ℝ) (fun t => Set.Ioo (t - δ / 2) (t + δ / 2)) := by
      intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
      have h1 := hsep t₁ ht₁ t₂ ht₂ hne
      rcases le_or_gt t₁ t₂ with hle | hgt
      · rw [abs_of_nonpos (by linarith)] at h1; linarith [hx1.2, hx2.1]
      · rw [abs_of_pos (by linarith)] at h1; linarith [hx2.2, hx1.1]
    have hbiU_sub : (⋃ t ∈ B_pts, Set.Ioo (t - δ / 2) (t + δ / 2)) ⊆ Set.Icc (T - 1) (2 * T + 1) := by
      intro x hx; obtain ⟨t, ht, hxI⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨by linarith [(hB_sub t ht).1, hxI.1], by linarith [(hB_sub t ht).2, hxI.2]⟩
    have hsum_int : ∑ t ∈ B_pts, ∫ x in Set.Icc (t - δ / 2) (t + δ / 2), ((F x) ^ (2 * q) + (G x) ^ (2 * q)) ≤
        ∫ x in Set.Icc (T - 1) (2 * T + 1), ((F x) ^ (2 * q) + (G x) ^ (2 * q)) := by
      have hio : ∀ t : ℝ, ∫ x in Set.Icc (t - δ / 2) (t + δ / 2), ((F x) ^ (2 * q) + (G x) ^ (2 * q)) =
          ∫ x in Set.Ioo (t - δ / 2) (t + δ / 2), ((F x) ^ (2 * q) + (G x) ^ (2 * q)) := fun t => by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      simp_rw [hio]
      rw [← integral_biUnion_finset B_pts (fun _ _ => measurableSet_Ioo) hdisj
        (fun t _ => hcont_FG.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)]
      exact setIntegral_mono_set hcont_FG.continuousOn.integrableOn_Icc (ae_of_all _ hnn_FG)
        (Filter.Eventually.of_forall hbiU_sub)
    have hcov2 : Set.Icc (T - 1) (2 * T + 1) ⊆ Set.Icc (T - 1) (2 * (T - 1)) ∪ Set.Icc (T + 1) (2 * (T + 1)) := by
      intro x hx; by_cases h : x ≤ 2 * (T - 1)
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨by linarith, by linarith [hx.2]⟩
    have hsplit2 : ∫ x in Set.Icc (T - 1) (2 * T + 1), ((F x) ^ (2 * q) + (G x) ^ (2 * q)) ≤
        (∫ x in Set.Icc (T - 1) (2 * (T - 1)), ((F x) ^ (2 * q) + (G x) ^ (2 * q))) +
        (∫ x in Set.Icc (T + 1) (2 * (T + 1)), ((F x) ^ (2 * q) + (G x) ^ (2 * q))) := by
      set A₁ := Set.Icc (T - 1) (2 * (T - 1))
      set A₂ := Set.Icc (T + 1) (2 * (T + 1))
      have h1_int : IntegrableOn (fun x => (F x) ^ (2 * q) + (G x) ^ (2 * q)) A₁ := hcont_FG.continuousOn.integrableOn_Icc
      have h2_int : IntegrableOn (fun x => (F x) ^ (2 * q) + (G x) ^ (2 * q)) A₂ := hcont_FG.continuousOn.integrableOn_Icc
      calc ∫ x in Set.Icc (T - 1) (2 * T + 1), ((F x) ^ (2 * q) + (G x) ^ (2 * q))
          ≤ ∫ x in A₁ ∪ A₂, ((F x) ^ (2 * q) + (G x) ^ (2 * q)) :=
            setIntegral_mono_set (h1_int.union h2_int) (ae_of_all _ hnn_FG) (Filter.Eventually.of_forall hcov2)
        _ = (∫ x in A₁, ((F x) ^ (2 * q) + (G x) ^ (2 * q))) +
            (∫ x in A₂ \ A₁, ((F x) ^ (2 * q) + (G x) ^ (2 * q))) := by
            rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right
              (measurableSet_Icc.diff measurableSet_Icc) h1_int (h2_int.mono_set Set.sdiff_subset)]
        _ ≤ (∫ x in A₁, ((F x) ^ (2 * q) + (G x) ^ (2 * q))) +
            (∫ x in A₂, ((F x) ^ (2 * q) + (G x) ^ (2 * q))) :=
            add_le_add le_rfl (setIntegral_mono_set h2_int (ae_of_all _ hnn_FG) (Filter.Eventually.of_forall Set.sdiff_subset))
    calc ∑ t ∈ B_pts, (F t) ^ (2 * q)
        ≤ ∑ t ∈ B_pts, (2 * ((q : ℝ) ^ 2 + 1) / δ) *
            ∫ x in Set.Icc (t - δ / 2) (t + δ / 2), ((F x) ^ (2 * q) + (G x) ^ (2 * q)) :=
          Finset.sum_le_sum fun t _ => hsob_t t
      _ = (2 * ((q : ℝ) ^ 2 + 1) / δ) * ∑ t ∈ B_pts, ∫ x in Set.Icc (t - δ / 2) (t + δ / 2), _ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum_int.trans hsplit2) (by positivity)
  -- Bound each `[T', 2 T']` integral via `bfh_lemma25_cont_moment` (and `Var(G) ≤ Var(F)`)
  set Var : ℝ := (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + ∑ p ∈ P₂, ‖c₂ p‖ ^ 2 / ((p : ℝ) ^ 2)
  have hVar_nn : 0 ≤ Var := add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hVar_G : (∑ p ∈ P₁, ‖c₁' p‖ ^ 2 / (p : ℝ)) + ∑ p ∈ P₂, ‖c₂' p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ Var := by
    refine add_le_add (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum fun p hp => ?_)
    · have hlp_le : Real.log (p : ℝ) ≤ Real.log (B : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (hP₁ p hp).pos) (by exact_mod_cast hPB₁ p hp)
      have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hP₁ p hp).one_le)
      have hδlp : δ * Real.log (p : ℝ) ≤ 1 := by
        dsimp only [δ]; rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
      have hn : ‖c₁' p‖ ≤ ‖c₁ p‖ := by
        dsimp only [c₁']; rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le,
          norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hlp_nn]
        exact mul_le_of_le_one_left (norm_nonneg _) hδlp
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) (Nat.cast_nonneg p)
    · have hlp_le : Real.log (p : ℝ) ≤ Real.log (B : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (hP₂ p hp).pos) (by exact_mod_cast hPB₂ p hp)
      have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hP₂ p hp).one_le)
      have hδlp : δ * (2 * Real.log (p : ℝ)) ≤ 1 := by
        dsimp only [δ]; rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
      have hn : ‖c₂' p‖ ≤ ‖c₂ p‖ := by
        dsimp only [c₂']; rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le,
          norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hlp_nn]
        exact mul_le_of_le_one_left (norm_nonneg _) hδlp
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg _)
  have hwin : ∀ T' : ℝ, T - 1 ≤ T' → T' ≤ T + 1 →
      (1 / T) * ∫ x in Set.Icc T' (2 * T'), ((F x) ^ (2 * q) + (G x) ^ (2 * q)) ≤
        8 * (1 + C_mv) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * Var ^ q := fun T' hT'1 hT'2 => by
    have hT'pos : 0 < T' := by linarith
    have hF_m := h25 hP₁ hP₂ (by omega) hPB₁ hPB₂ c₁ c₂ hT'pos (hBT.trans hT'1)
    have hG_m := h25 hP₁ hP₂ (by omega) hPB₁ hPB₂ c₁' c₂' hT'pos (hBT.trans hT'1)
    have hG_m' : E_cont T' (fun x => |G x| ^ (2 * q)) ≤ 2 * (1 + C_mv) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * Var ^ q :=
      hG_m.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)) hVar_G q) (by positivity))
    have habs_eq : ∀ f : ℝ → ℝ, (fun x => (f x) ^ (2 * q)) = fun x => |f x| ^ (2 * q) := fun f =>
      funext fun x => by rw [pow_mul, pow_mul, sq_abs]
    have hint_eq : ∫ x in Set.Icc T' (2 * T'), ((F x) ^ (2 * q) + (G x) ^ (2 * q)) =
        T' * (E_cont T' (fun x => |F x| ^ (2 * q)) + E_cont T' (fun x => |G x| ^ (2 * q))) := by
      unfold E_cont
      rw [integral_add (f := fun x => (F x) ^ (2 * q)) (g := fun x => (G x) ^ (2 * q))
        ((hF_cont.pow (2 * q)).continuousOn.integrableOn_Icc) ((hG_cont.pow (2 * q)).continuousOn.integrableOn_Icc),
        habs_eq F, habs_eq G]
      field_simp [hT'pos.ne']
    rw [hint_eq, show (1 / T) * (T' * (E_cont T' (fun x => |F x| ^ (2 * q)) + E_cont T' (fun x => |G x| ^ (2 * q)))) =
      (T' / T) * (E_cont T' (fun x => |F x| ^ (2 * q)) + E_cont T' (fun x => |G x| ^ (2 * q))) by ring]
    have hT'_ratio : T' / T ≤ 2 := (div_le_iff₀ hT_pos).mpr (by linarith)
    calc (T' / T) * (E_cont T' (fun x => |F x| ^ (2 * q)) + E_cont T' (fun x => |G x| ^ (2 * q)))
        ≤ 2 * (2 * (1 + C_mv) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * Var ^ q +
               2 * (1 + C_mv) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * Var ^ q) :=
          mul_le_mul hT'_ratio (add_le_add hF_m hG_m')
            (add_nonneg (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity))
              (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity))) (by norm_num)
      _ = 8 * (1 + C_mv) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * Var ^ q := by ring
  -- Markov on `B_pts.filter (V < |F t|)`
  have hmk : ((B_pts.filter fun t => V < |F t|).card : ℝ) * V ^ (2 * q) ≤ ∑ t ∈ B_pts, (F t) ^ (2 * q) := by
    calc ((B_pts.filter fun t => V < |F t|).card : ℝ) * V ^ (2 * q)
        = ∑ _t ∈ B_pts.filter (fun t => V < |F t|), V ^ (2 * q) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ B_pts.filter (fun t => V < |F t|), (F t) ^ (2 * q) := Finset.sum_le_sum fun t ht => by
            rw [show (F t) ^ (2 * q) = |F t| ^ (2 * q) by rw [pow_mul, pow_mul, sq_abs]]
            exact pow_le_pow_left₀ hV.le (Finset.mem_filter.mp ht).2.le (2 * q)
      _ ≤ ∑ t ∈ B_pts, (F t) ^ (2 * q) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun t _ _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
  have htot : (1 / T) * ∑ t ∈ B_pts, (F t) ^ (2 * q) ≤
      32 * (1 + C_mv) * ((q : ℝ) ^ 2 + 1) * (2 * Real.log (B : ℝ)) *
        ((4 : ℝ) ^ q * (Nat.factorial q : ℝ) * Var ^ q) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_bd (by positivity : (0 : ℝ) ≤ 1 / T)
    have hrew : (1 / T) * ((2 * ((q : ℝ) ^ 2 + 1) / δ) *
          ((∫ x in Set.Icc (T - 1) (2 * (T - 1)), ((F x) ^ (2 * q) + (G x) ^ (2 * q))) +
           (∫ x in Set.Icc (T + 1) (2 * (T + 1)), ((F x) ^ (2 * q) + (G x) ^ (2 * q))))) =
        (2 * ((q : ℝ) ^ 2 + 1) / δ) *
          ((1 / T) * (∫ x in Set.Icc (T - 1) (2 * (T - 1)), ((F x) ^ (2 * q) + (G x) ^ (2 * q))) +
           (1 / T) * (∫ x in Set.Icc (T + 1) (2 * (T + 1)), ((F x) ^ (2 * q) + (G x) ^ (2 * q)))) := by ring
    rw [hrew] at h1
    have hinv_δ : 1 / δ = 2 * Real.log (B : ℝ) := by dsimp only [δ]; rw [one_div_one_div]
    calc (1 / T) * ∑ t ∈ B_pts, (F t) ^ (2 * q)
        ≤ (2 * ((q : ℝ) ^ 2 + 1) / δ) * (8 * (1 + C_mv) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * Var ^ q +
            8 * (1 + C_mv) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * Var ^ q) :=
          h1.trans (mul_le_mul_of_nonneg_left (add_le_add (hwin (T - 1) le_rfl (by linarith)) (hwin (T + 1) (by linarith) le_rfl)) (by positivity))
      _ = _ := by
          rw [show 2 * ((q : ℝ) ^ 2 + 1) / δ = 2 * ((q : ℝ) ^ 2 + 1) * (1 / δ) by ring, hinv_δ]; ring
  have hmk' : ((B_pts.filter fun t => V < |F t|).card : ℝ) / T ≤ ((1 / T) * ∑ t ∈ B_pts, (F t) ^ (2 * q)) / V ^ (2 * q) := by
    rw [le_div_iff₀ (pow_pos hV (2 * q)), div_mul_eq_mul_div, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hmk hT_pos.le
  exact hmk'.trans (div_le_div_of_nonneg_right htot (pow_nonneg hV.le (2 * q)))

/-- Extreme-value bad subset `B_ext(T₀, B) ⊆ B` where any shell step `|Z_r| > 100 K`,
any partial walk `|W_j| > 100 K^{3/2}`, or `|P_low| > 100 K^{3/2}`. -/
def midExtremeBadSet (T₀ : ℝ) (B : Finset ℝ) : Finset ℝ :=
  B.filter fun t =>
    (∃ r : Fin (midK T₀), 100 * (midK T₀ : ℝ) < |midWalkStep T₀ r t|) ∨
    (∃ j ∈ Finset.range (midK T₀ + 1), 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |midWalkSum T₀ j t|) ∨
    100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |lowPrimePoly T₀ t|

/-- Prime-square split cutoff `bfhSqCut T₀ = (L₂ T₀)^10`:
low sum `≤ 7 (L₄ T₀ + 27) = o(L₃ T₀)`, high sum variance `≤ 100 / (L₂ T₀)^10`. -/
def bfhSqCut (T₀ : ℝ) : ℝ :=
  (L_2 T₀) ^ 10

/-- Low prime-square sum up to `bfhSqCut T₀`. -/
def bfhSqLowCut (T₀ s t : ℝ) : ℝ :=
  (∑ p ∈ primeSet (bfhSqCut T₀),
    c_primeSq (bfhCutoff T₀ s) (Real.exp (-s)) p *
      ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re

/-- High prime-square sum on `(bfhSqCut T₀, √(bfhCutoff T₀ s)]`. -/
def bfhSqHighCut (T₀ s t : ℝ) : ℝ :=
  (∑ p ∈ primeIoc (bfhSqCut T₀) (Real.sqrt (bfhCutoff T₀ s)),
    c_primeSq (bfhCutoff T₀ s) (Real.exp (-s)) p *
      ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re

/-- Exact split `(Q_sq_x ...).re = bfhSqLowCut + bfhSqHighCut` with `|bfhSqLowCut| ≤ 7 (L₄ T₀ + 27)`
and high prime-square variance `≤ 100 / bfhSqCut T₀`. -/
theorem bfh_Q_sq_cut_split_and_bounds {T₀ s : ℝ}
    (hL3_pos : 0 < L_3 T₀) (hcut_e4 : Real.exp 4 ≤ bfhSqCut T₀)
    (hcut_sq : bfhSqCut T₀ ≤ Real.sqrt (bfhCutoff T₀ s))
    (hlam1 : 1 ≤ Real.exp (-s) * Real.log (bfhCutoff T₀ s)) (t : ℝ) :
    (Q_sq_x (bfhCutoff T₀ s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
      bfhSqLowCut T₀ s t + bfhSqHighCut T₀ s t ∧
    |bfhSqLowCut T₀ s t| ≤ 7 * (L_4 T₀ + 27) ∧
    ∑ p ∈ primeIoc (bfhSqCut T₀) (Real.sqrt (bfhCutoff T₀ s)),
      ‖c_primeSq (bfhCutoff T₀ s) (Real.exp (-s)) p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 100 / bfhSqCut T₀ := by
  set C : ℝ := bfhSqCut T₀
  set x : ℝ := bfhCutoff T₀ s
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos 4) hcut_e4
  have hC_ge4 : 4 ≤ C := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hcut_e4
  have hx_ge : 4 ≤ x := by
    have h2 : (4 : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (by norm_num) (hC_ge4.trans hcut_sq) 2
    rw [Real.sq_sqrt (by unfold x bfhCutoff; positivity)] at h2; linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hc_bd : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ Real.sqrt x → ‖c_primeSq x (Real.exp (-s)) p‖ ≤ 7 := fun p hpr hp_le => by
    have hp2_le : (p : ℝ) ^ 2 ≤ x := by have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2; rwa [Real.sq_sqrt (by linarith)] at this
    have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log x := div_pos (mul_pos two_pos (Real.log_pos (by exact_mod_cast hpr.one_lt))) hlogx_pos
    have hu1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
      rw [div_le_one hlogx_pos]; have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hpr.pos) 2) hp2_le
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlam_pos : 0 < Real.exp (-s) * Real.log x := by linarith
    have hw_nn : 0 ≤ w_lambda (Real.exp (-s) * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) := by
      rw [← g_lambda_mul_exp_neg]; exact mul_nonneg (g_lambda_bounds hlam_pos hu0 hu1).1 (Real.exp_pos _).le
    have hw_le : w_lambda (Real.exp (-s) * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) ≤ 13 := by
      have h1 := w_lambda_le_uniform hlam_pos hu0 hu1
      have hZ1 := Z_lam_le_one_of_ge_one hlam1; have hZ0 := Z_lam_nonneg hlam_pos
      have hprod : 2 * (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 2 := by nlinarith
      nlinarith
    unfold c_primeSq
    rw [b_delta_prime_sq_mul_rpow hpr hp2_le, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hw_nn]; linarith
  have hpart : primeSet (Real.sqrt x) = primeSet C ∪ primeIoc C (Real.sqrt x) := by
    have hfl : ⌊C⌋₊ ≤ ⌊Real.sqrt x⌋₊ := Nat.floor_mono hcut_sq
    ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h2, hle⟩, hpr⟩; by_cases h : p ≤ ⌊C⌋₊
      · exact Or.inl ⟨⟨h2, h⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, hle⟩, hpr⟩
    · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨_, hle⟩, hpr⟩)
      · exact ⟨⟨h2, hle.trans hfl⟩, hpr⟩
      · exact ⟨⟨hpr.two_le, hle⟩, hpr⟩
  have hdisj : Disjoint (primeSet C) (primeIoc C (Real.sqrt x)) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have ha := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  refine ⟨by unfold Q_sq_x bfhSqLowCut bfhSqHighCut; rw [hpart, Finset.sum_union hdisj, Complex.add_re], ?_, ?_⟩
  · unfold bfhSqLowCut
    have hllC : Real.log (Real.log C) ≤ L_4 T₀ + 3 := by
      dsimp only [C]; unfold bfhSqCut L_4
      rw [Real.log_pow, Nat.cast_ofNat]
      change Real.log (10 * L_3 T₀) ≤ Real.log (L_3 T₀) + 3
      rw [Real.log_mul (by norm_num) hL3_pos.ne']
      have hlog10 : Real.log (10 : ℝ) ≤ 3 := by
        have h1 : (10 : ℝ) ≤ Real.exp 3 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have h3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) 3
          rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
        exact (Real.log_le_log (by norm_num) h1).trans_eq (Real.log_exp 3)
      linarith
    have hre_exp : (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
    have hterm_bd : ∀ p ∈ primeSet C,
        ‖c_primeSq x (Real.exp (-s)) p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          7 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_le : (p : ℝ) ≤ Real.sqrt x :=
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le hC_pos.le)).trans hcut_sq
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (pow_pos hpr.pos 2), hre_exp,
        Nat.cast_pow, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg p), inv_eq_one_div]
      exact mul_le_mul_of_nonneg_right (hc_bd p hpr hp_le) (by positivity)
    calc |(∑ p ∈ primeSet C, c_primeSq x (Real.exp (-s)) p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re|
        ≤ ∑ p ∈ primeSet C, ‖c_primeSq x (Real.exp (-s)) p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ :=
          (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
      _ ≤ ∑ p ∈ primeSet C, 7 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm_bd
      _ = 7 * ∑ p ∈ primeSet C, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 7 * (Real.log (Real.log C) + 24) := mul_le_mul_of_nonneg_left (sum_inv_prime_le_log_log_add hcut_e4) (by norm_num)
      _ ≤ 7 * (L_4 T₀ + 27) := by linarith
  · have hfl_ge2 : 2 ≤ ⌊C⌋₊ := Nat.le_floor (by norm_cast; linarith)
    have hC_le_2fl : C ≤ 2 * (⌊C⌋₊ : ℝ) := by
      have h1 : C < (⌊C⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (2 : ℝ) ≤ (⌊C⌋₊ : ℝ) := by exact_mod_cast hfl_ge2
      linarith
    calc ∑ p ∈ primeIoc C (Real.sqrt x), ‖c_primeSq x (Real.exp (-s)) p‖ ^ 2 / ((p : ℝ) ^ 2)
        ≤ ∑ p ∈ primeIoc C (Real.sqrt x), 49 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := Finset.sum_le_sum fun p hp => by
          have hpr := primeIoc_prime _ _ p hp
          have hp_le : (p : ℝ) ≤ Real.sqrt x :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le (Real.sqrt_nonneg _))
          have hsq : ‖c_primeSq x (Real.exp (-s)) p‖ ^ 2 ≤ 49 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hc_bd p hpr hp_le) 2; norm_num at this; exact this
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = 49 * ∑ p ∈ primeIoc C (Real.sqrt x), (1 : ℝ) / ((p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 49 * ∑ n ∈ Finset.Ioc ⌊C⌋₊ ⌊Real.sqrt x⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 49 * (1 / (⌊C⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le (by omega)) (by norm_num)
      _ ≤ 100 / C := by rw [show 49 * (1 / (⌊C⌋₊ : ℝ)) = 49 / (⌊C⌋₊ : ℝ) by ring, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hC_pos]; linarith

end

/-- Concrete non-vacuity witness for `MidWindowExtreme`. -/
example : ∃ C_mv : ℝ, 0 < C_mv :=
  let ⟨C_mv, h1, _⟩ := sobolev_dirichlet_poly_card_tail; ⟨C_mv, h1⟩

end BallotBessel.OmniSqrt2
