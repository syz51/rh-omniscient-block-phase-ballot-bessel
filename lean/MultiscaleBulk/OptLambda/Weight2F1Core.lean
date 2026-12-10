/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.BFHWeightBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Paper B2-5 Wave 2A — Exact ${}_2F_1$ Weight Closure & Lipschitz Regularity (`Weight2F1Core`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`) core weight identities for `companion-result` Thm. 1(2):
`hypgeom2F1_1`, `w_lambda_eq_2F1`, `w_lambda_bfh_lemma22(_exp)`, and Lipschitz extensions
`w_lambda_ext`, `h_ratio_ext`, `h_var_ext` on `[0, 1]` (`h_var_ext_bounds_and_lip`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open MicroWindow.SeamC

namespace MultiscaleBulk.OptLambda

noncomputable section

/-! ## 1. Exact `${}_2F_1(1, a; a + 1; q)` Closed-Form Identity for `w_lambda` -/

/-- Exact Gauss hypergeometric series
`${}_2F_1(1, a; a + 1; q) = ∑_{n=0}^∞ \frac{a}{a + n} q^n` for `a > 0`, `|q| < 1`. -/
def hypgeom2F1_1 (a q : ℝ) : ℝ :=
  ∑' n : ℕ, (a / (a + (n : ℝ))) * q ^ n

lemma summable_hypgeom2F1_1 {a q : ℝ} (ha : 0 < a) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => (a / (a + (n : ℝ))) * q ^ n) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one hq0 hq1)
  have hle : a / (a + (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa using mul_le_mul_of_nonneg_right hle (pow_nonneg hq0 n)

lemma summable_inv_add_mul_pow {a q : ℝ} (ha : 0 < a) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => q ^ n / (a + (n : ℝ))) := by
  have h := (summable_hypgeom2F1_1 ha hq0 hq1).mul_left (1 / a)
  refine h.congr fun n => ?_
  field_simp [ha.ne']

lemma tsum_inv_add_eq_hypgeom {a q : ℝ} (ha : 0 < a) :
    (∑' n : ℕ, q ^ n / (a + (n : ℝ))) = (1 / a) * hypgeom2F1_1 a q := by
  unfold hypgeom2F1_1
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  field_simp [ha.ne']

/-- **Exact `${}_2F_1` Closed Form of the `BFH` [246] Lem. 2.1 Weight `w_λ(u)`:**
For every `lam > 0` and `u ∈ (0, 1]`, setting `q := exp (-lam)` and `em2 := exp (-2 lam (1 - u))`,
`w_λ(u) = e^{-λu} (1 + u [(1 - em2)/(1 - q) - 1 + ((1-u)/(u+1)) q {}_2F_1(1, u+1; u+2; q)
  + em2 ((1-u)/(2-u)) {}_2F_1(1, 2-u; 3-u; q)])`. -/
theorem w_lambda_eq_2F1 {lam u : ℝ} (hlam : 0 < lam) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    let q : ℝ := Real.exp (-lam)
    let em2 : ℝ := Real.exp (-(2 * lam * (1 - u)))
    w_lambda lam u =
      Real.exp (-(lam * u)) *
        (1 + u * ((1 - em2) / (1 - q) - 1 +
          ((1 - u) / (u + 1)) * q * hypgeom2F1_1 (u + 1) q +
          em2 * ((1 - u) / (2 - u)) * hypgeom2F1_1 (2 - u) q)) := by
  intro q em2
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := exp_neg_lt_one hlam
  have h1mq : 0 < 1 - q := by linarith
  have hpow_q : ∀ j : ℕ, Real.exp (-(lam * (j : ℝ))) = q ^ j := fun j => by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  let s1 : ℕ → ℝ := fun j => ((j : ℝ) + 1) * q ^ j / (u + (j : ℝ))
  let s2 : ℕ → ℝ := fun j => ((j : ℝ) + 1) * q ^ j / ((j : ℝ) + 2 - u)
  have hgeom := hasSum_geometric_of_lt_one hq0.le hq1
  have hsum_f1 := summable_inv_add_mul_pow (a := u + 1) (by linarith) hq0.le hq1
  have hsum_f2 := summable_inv_add_mul_pow (a := 2 - u) (by linarith) hq0.le hq1
  have hs1_shift : ∀ n : ℕ, s1 (n + 1) = q * q ^ n + (1 - u) * q * (q ^ n / ((u + 1) + (n : ℝ))) := fun n => by
    dsimp only [s1]; push_cast
    rw [pow_succ', show u + ((n : ℝ) + 1) = (u + 1) + (n : ℝ) by ring]
    have hden' : (u + 1) + (n : ℝ) ≠ 0 := by positivity
    field_simp [hden']; ring
  have hs1_succ_summ : Summable (fun n : ℕ => s1 (n + 1)) :=
    ((hgeom.summable.mul_left q).add (hsum_f1.mul_left ((1 - u) * q))).congr fun n => (hs1_shift n).symm
  have hs1_summ : Summable s1 := (summable_nat_add_iff 1).mp hs1_succ_summ
  have hs2_eq : ∀ j : ℕ, s2 j = q ^ j - (1 - u) * (q ^ j / ((2 - u) + (j : ℝ))) := fun j => by
    dsimp only [s2]
    rw [show (j : ℝ) + 2 - u = (2 - u) + (j : ℝ) by ring]
    have hden' : (2 - u) + (j : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    field_simp [hden']; ring
  have hs2_summ : Summable s2 := (hgeom.summable.sub (hsum_f2.mul_left (1 - u))).congr fun j => (hs2_eq j).symm
  have hs1_val : ∑' j : ℕ, s1 j = 1 / u + q / (1 - q) + ((1 - u) / (u + 1)) * q * hypgeom2F1_1 (u + 1) q := by
    rw [hs1_summ.tsum_eq_zero_add]
    have h0 : s1 0 = 1 / u := by dsimp only [s1]; simp
    rw [h0, tsum_congr hs1_shift,
      (hgeom.summable.mul_left q).tsum_add (hsum_f1.mul_left ((1 - u) * q)),
      tsum_mul_left, tsum_mul_left, hgeom.tsum_eq,
      tsum_inv_add_eq_hypgeom (a := u + 1) (by linarith)]
    ring
  have hs2_val : ∑' j : ℕ, s2 j = 1 / (1 - q) - ((1 - u) / (2 - u)) * hypgeom2F1_1 (2 - u) q := by
    rw [tsum_congr hs2_eq, hgeom.summable.tsum_sub (hsum_f2.mul_left (1 - u)),
      hgeom.tsum_eq, tsum_mul_left, tsum_inv_add_eq_hypgeom (a := 2 - u) (by linarith)]
    ring
  have hw_term_eq : ∀ j : ℕ, w_lambda_term lam u j = s1 j - em2 * s2 j := fun j => by
    unfold w_lambda_term; dsimp only [s1, s2, em2]; rw [hpow_q j]; ring
  have htsum : ∑' j : ℕ, w_lambda_term lam u j =
      1 / u + ((1 - em2) / (1 - q) - 1 +
        ((1 - u) / (u + 1)) * q * hypgeom2F1_1 (u + 1) q +
        em2 * ((1 - u) / (2 - u)) * hypgeom2F1_1 (2 - u) q) := by
    rw [tsum_congr hw_term_eq, hs1_summ.tsum_sub (hs2_summ.mul_left em2), tsum_mul_left, hs1_val, hs2_val]
    have hq_split : q / (1 - q) = 1 / (1 - q) - 1 := by field_simp [h1mq.ne']; ring
    rw [hq_split]; ring
  unfold w_lambda
  rw [htsum]
  field_simp [hu0.ne']

/-! ## 2. `BFH` [246] Lem. 2.2 Uniform Asymptotics -/

lemma Z_lam_sub_log_inv_bounds {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ Z_lam lam - Real.log (1 / lam) ∧ Z_lam lam - Real.log (1 / lam) ≤ lam := by
  have h1m : 0 < 1 - Real.exp (-lam) := one_sub_exp_neg_pos hlam
  have hlo : Real.log (1 / lam) ≤ Z_lam lam := by
    unfold Z_lam
    refine Real.log_le_log (one_div_pos.mpr hlam) (one_div_le_one_div_of_le h1m ?_)
    linarith [Real.add_one_le_exp (-lam)]
  have hhi : Z_lam lam ≤ Real.log (1 / lam) + lam := by
    have h1 := Z_lam_le_log_one_add_inv hlam
    have h2 : 1 + 1 / lam = (1 / lam) * (1 + lam) := by field_simp [hlam.ne']; ring
    rw [h2, Real.log_mul (one_div_pos.mpr hlam).ne' (by positivity)] at h1
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + lam)]
  exact ⟨by linarith, by linarith⟩

/-- **`BFH` [246] Lemma 2.2 (Exponential-Factor Form):**
For all `lam ∈ (0, 1]` and `u ∈ (0, 1]`,
`|w_λ(u) - e^{-λu} (1 + 2 u (1 - u) log(1/λ))| ≤ 12 u e^{-λu}`. -/
theorem w_lambda_bfh_lemma22_exp {lam u : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |w_lambda lam u - Real.exp (-(lam * u)) * (1 + 2 * u * (1 - u) * Real.log (1 / lam))| ≤
      12 * u * Real.exp (-(lam * u)) := by
  have hg := g_lambda_approx_uniform hlam0 hu0 hu1
  have hZ := Z_lam_sub_log_inv_bounds hlam0
  have hdiff : |g_lambda lam u - (1 + 2 * u * (1 - u) * Real.log (1 / lam))| ≤ 12 * u := by
    have hsplit : g_lambda lam u - (1 + 2 * u * (1 - u) * Real.log (1 / lam)) =
        (g_lambda lam u - 1 - 2 * u * (1 - u) * Z_lam lam) +
          2 * u * (1 - u) * (Z_lam lam - Real.log (1 / lam)) := by ring
    rw [hsplit]
    have htri := abs_add_le (g_lambda lam u - 1 - 2 * u * (1 - u) * Z_lam lam)
      (2 * u * (1 - u) * (Z_lam lam - Real.log (1 / lam)))
    have h2 : |2 * u * (1 - u) * (Z_lam lam - Real.log (1 / lam))| ≤ 2 * u := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0.le) (by linarith)) hZ.1)]
      have h1u : 2 * u * (1 - u) ≤ 2 * u := by nlinarith
      calc 2 * u * (1 - u) * (Z_lam lam - Real.log (1 / lam))
          ≤ (2 * u) * 1 := mul_le_mul h1u (hZ.2.trans hlam1) hZ.1 (by positivity)
        _ = 2 * u := mul_one _
    linarith
  rw [← g_lambda_mul_exp_neg, show g_lambda lam u * Real.exp (-(lam * u)) -
      Real.exp (-(lam * u)) * (1 + 2 * u * (1 - u) * Real.log (1 / lam)) =
      (g_lambda lam u - (1 + 2 * u * (1 - u) * Real.log (1 / lam))) * Real.exp (-(lam * u)) by ring,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right hdiff (Real.exp_pos _).le

/-- **`BFH` [246] Lemma 2.2 (Simplified Small-`λ` Form):**
For all `lam ∈ (0, 1]` and `u ∈ (0, 1]`,
`|w_λ(u) - (1 + 2 u (1 - u) log(1/λ))| ≤ 15 u`. -/
theorem w_lambda_bfh_lemma22 {lam u : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |w_lambda lam u - (1 + 2 * u * (1 - u) * Real.log (1 / lam))| ≤ 15 * u := by
  have hexp := w_lambda_bfh_lemma22_exp hlam0 hlam1 hu0 hu1
  have he_le1 : Real.exp (-(lam * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1me : 0 ≤ 1 - Real.exp (-(lam * u)) ∧ 1 - Real.exp (-(lam * u)) ≤ lam * u :=
    ⟨by linarith, by linarith [Real.add_one_le_exp (-(lam * u))]⟩
  have hL_nn : 0 ≤ Real.log (1 / lam) := Real.log_nonneg ((one_le_div hlam0).mpr hlam1)
  have hlamL : lam * Real.log (1 / lam) ≤ 1 := by
    have hlog : Real.log (1 / lam) ≤ 1 / lam := by linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hlam0)]
    calc lam * Real.log (1 / lam) ≤ lam * (1 / lam) := mul_le_mul_of_nonneg_left hlog hlam0.le
      _ = 1 := by field_simp [hlam0.ne']
  have h2u : 0 ≤ 2 * u * (1 - u) ∧ 2 * u * (1 - u) ≤ 1 := ⟨by nlinarith, by nlinarith [sq_nonneg (u - 1 / 2)]⟩
  have hdiff_exp : |(Real.exp (-(lam * u)) - 1) * (1 + 2 * u * (1 - u) * Real.log (1 / lam))| ≤ 3 * u := by
    rw [abs_mul, show |Real.exp (-(lam * u)) - 1| = 1 - Real.exp (-(lam * u)) by
        rw [abs_of_nonpos (by linarith)]; ring,
      abs_of_nonneg (by nlinarith)]
    calc (1 - Real.exp (-(lam * u))) * (1 + 2 * u * (1 - u) * Real.log (1 / lam))
        ≤ (lam * u) * (1 + 1 * Real.log (1 / lam)) :=
          mul_le_mul h1me.2 (by nlinarith) (by nlinarith) (by positivity)
      _ = lam * u + u * (lam * Real.log (1 / lam)) := by ring
      _ ≤ 1 * u + u * 1 := by nlinarith
      _ ≤ 3 * u := by linarith
  have hsplit : w_lambda lam u - (1 + 2 * u * (1 - u) * Real.log (1 / lam)) =
      (w_lambda lam u - Real.exp (-(lam * u)) * (1 + 2 * u * (1 - u) * Real.log (1 / lam))) +
        (Real.exp (-(lam * u)) - 1) * (1 + 2 * u * (1 - u) * Real.log (1 / lam)) := by ring
  rw [hsplit]
  have htri := abs_add_le (w_lambda lam u - Real.exp (-(lam * u)) * (1 + 2 * u * (1 - u) * Real.log (1 / lam)))
    ((Real.exp (-(lam * u)) - 1) * (1 + 2 * u * (1 - u) * Real.log (1 / lam)))
  nlinarith

/-! ## 3. Smooth/Lipschitz Extension `w_lambda_ext`, `h_var_ext` on `[0, 1]` -/

/-- Exact `${}_2F_1` bracket `B_λ(u)` so that `w_λ(u) = e^{-λu} (1 + u B_λ(u))` on `[0, 1]`. -/
def wBracket (lam u : ℝ) : ℝ :=
  let q : ℝ := Real.exp (-lam)
  let em2 : ℝ := Real.exp (-(2 * lam * (1 - u)))
  (1 - em2) / (1 - q) - 1 +
    ((1 - u) / (u + 1)) * q * hypgeom2F1_1 (u + 1) q +
    em2 * ((1 - u) / (2 - u)) * hypgeom2F1_1 (2 - u) q

/-- Smooth extension of `w_λ(u)` to `[0, 1]` via `wBracket` (`w_lambda_ext lam 0 = 1`). -/
def w_lambda_ext (lam u : ℝ) : ℝ :=
  Real.exp (-(lam * u)) * (1 + u * wBracket lam u)

/-- Smooth extension of `(w_λ(u) - 1) / u` to `[0, 1]`. -/
def h_ratio_ext (lam u : ℝ) : ℝ :=
  (if u = 0 then -lam else (Real.exp (-(lam * u)) - 1) / u) + Real.exp (-(lam * u)) * wBracket lam u

/-- Smooth extension of `(w_λ(u)² - 1) / u` to `[0, 1]`. -/
def h_var_ext (lam u : ℝ) : ℝ :=
  h_ratio_ext lam u * (w_lambda_ext lam u + 1)

lemma w_lambda_ext_eq_w_lambda {lam u : ℝ} (hlam : 0 < lam) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    w_lambda_ext lam u = w_lambda lam u :=
  (w_lambda_eq_2F1 hlam hu0 hu1).symm

lemma h_var_ext_eq_div {lam u : ℝ} (hlam : 0 < lam) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    h_var_ext lam u = (w_lambda lam u ^ 2 - 1) / u := by
  unfold h_var_ext h_ratio_ext
  rw [ite_eq_right_iff.mpr (fun h => absurd h hu0.ne'), w_lambda_ext_eq_w_lambda hlam hu0 hu1]
  have hw : w_lambda lam u = Real.exp (-(lam * u)) * (1 + u * wBracket lam u) :=
    (w_lambda_ext_eq_w_lambda hlam hu0 hu1).symm
  have h1 : (Real.exp (-(lam * u)) - 1) / u + Real.exp (-(lam * u)) * wBracket lam u =
      (w_lambda lam u - 1) / u := by
    rw [hw]; field_simp [hu0.ne']; ring
  rw [h1]; ring

private lemma sum_inv_succ_sq_le : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1) ^ 2)) ∧
    ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) ^ 2) ≤ 2 := by
  have htel : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le h1 (by linarith)
      linarith)]
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := fun N => by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hpart]
    have hlim : Tendsto (fun N : ℕ => 1 - 1 / ((N : ℝ) + 1)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using hlim
  have hle : ∀ n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) ^ 2) ≤ 2 * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := fun n => by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have htel_eq : (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [htel_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle (htel.summable.mul_left 2)
  refine ⟨hsumm, ?_⟩
  have hts := hsumm.tsum_le_tsum hle (htel.summable.mul_left 2)
  rw [(htel.mul_left 2).tsum_eq] at hts; linarith

private lemma tsum_q_div_add_bounds {lam a : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 2) (ha : 1 ≤ a) :
    0 ≤ ∑' n : ℕ, Real.exp (-lam) ^ n / (a + (n : ℝ)) ∧
    ∑' n : ℕ, Real.exp (-lam) ^ n / (a + (n : ℝ)) ≤ 2 * (Real.log (1 / lam) + 1) := by
  set q : ℝ := Real.exp (-lam)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := exp_neg_lt_one hlam
  have hsumm := summable_inv_add_mul_pow (a := a) (by linarith) hq0.le hq1
  refine ⟨tsum_nonneg fun n => by positivity, ?_⟩
  have hZ := Real.hasSum_pow_div_log_of_abs_lt_one (x := q) (by rw [abs_of_pos hq0]; exact hq1)
  have hZval : -Real.log (1 - q) = Z_lam lam := by unfold Z_lam; rw [one_div, Real.log_inv]
  rw [hZval] at hZ
  have hq_ge : 1 / 2 ≤ q := by linarith [Real.add_one_le_exp (-lam)]
  have hterm : ∀ n : ℕ, q ^ n / (a + (n : ℝ)) ≤ (1 / q) * (q ^ (n + 1) / ((n : ℝ) + 1)) := fun n => by
    rw [pow_succ']
    have heq : (1 / q) * (q * q ^ n / ((n : ℝ) + 1)) = q ^ n / ((n : ℝ) + 1) := by field_simp [hq0.ne']
    rw [heq]; exact div_le_div_of_nonneg_left (pow_nonneg hq0.le n) (by positivity) (by linarith)
  have hle := hsumm.tsum_le_tsum hterm (hZ.summable.mul_left (1 / q))
  rw [(hZ.mul_left (1 / q)).tsum_eq] at hle
  have hZle := (Z_lam_sub_log_inv_bounds hlam).2
  have hinvq : 1 / q ≤ 2 := (div_le_iff₀ hq0).mpr (by linarith)
  have hZnn : 0 ≤ Z_lam lam := Z_lam_nonneg hlam
  nlinarith

private lemma tsum_q_div_add_lip {lam a b : ℝ} (hlam : 0 < lam) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |(∑' n : ℕ, Real.exp (-lam) ^ n / (a + (n : ℝ))) -
     (∑' n : ℕ, Real.exp (-lam) ^ n / (b + (n : ℝ)))| ≤ 2 * |a - b| := by
  set q : ℝ := Real.exp (-lam)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := exp_neg_lt_one hlam
  have hsa := summable_inv_add_mul_pow (a := a) (by linarith) hq0.le hq1
  have hsb := summable_inv_add_mul_pow (a := b) (by linarith) hq0.le hq1
  rw [← hsa.tsum_sub hsb]
  obtain ⟨hinv2_summ, hinv2_le⟩ := sum_inv_succ_sq_le
  have hterm : ∀ n : ℕ, |q ^ n / (a + (n : ℝ)) - q ^ n / (b + (n : ℝ))| ≤
      |a - b| * (1 / (((n : ℝ) + 1) ^ 2)) := fun n => by
    have hda : 0 < a + (n : ℝ) := by positivity
    have hdb : 0 < b + (n : ℝ) := by positivity
    have hsub : q ^ n / (a + (n : ℝ)) - q ^ n / (b + (n : ℝ)) =
        q ^ n * (b - a) / ((a + (n : ℝ)) * (b + (n : ℝ))) := by field_simp [hda.ne', hdb.ne']; ring
    rw [hsub, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hq0.le n), abs_of_pos (mul_pos hda hdb), abs_sub_comm]
    have hqle : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hden : ((n : ℝ) + 1) ^ 2 ≤ (a + (n : ℝ)) * (b + (n : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc q ^ n * |a - b| / ((a + (n : ℝ)) * (b + (n : ℝ)))
        ≤ 1 * |a - b| / (((n : ℝ) + 1) ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hqle (abs_nonneg _)) (by positivity) hden
      _ = |a - b| * (1 / (((n : ℝ) + 1) ^ 2)) := by ring
  have hnorm_summ : Summable (fun n : ℕ => ‖q ^ n / (a + (n : ℝ)) - q ^ n / (b + (n : ℝ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hterm n)
      (hinv2_summ.mul_left |a - b|)
  have habs_le : |∑' n : ℕ, (q ^ n / (a + (n : ℝ)) - q ^ n / (b + (n : ℝ)))| ≤
      ∑' n : ℕ, |q ^ n / (a + (n : ℝ)) - q ^ n / (b + (n : ℝ))| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_summ
  have hts := hnorm_summ.tsum_le_tsum (fun n => by simpa [Real.norm_eq_abs] using hterm n)
    (hinv2_summ.mul_left |a - b|)
  rw [tsum_mul_left] at hts
  have hts' : (∑' n : ℕ, |q ^ n / (a + (n : ℝ)) - q ^ n / (b + (n : ℝ))|) ≤
      |a - b| * ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) ^ 2) := by simpa [Real.norm_eq_abs] using hts
  nlinarith [abs_nonneg (a - b)]

private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [h2]
  have h3 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [Real.exp_pos (-a), show 0 ≤ 1 - Real.exp (-(b - a)) by
    linarith [Real.exp_le_one_iff.mpr (show -(b - a) ≤ 0 by linarith)]]

private lemma wBracket_bounds_and_lip {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    let L : ℝ := Real.log (1 / lam)
    (∀ u ∈ Set.Icc (0 : ℝ) 1, |wBracket lam u| ≤ 4 * L + 9) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |wBracket lam u - wBracket lam v| ≤ (12 * L + 24) * |u - v|) := by
  intro L
  set q : ℝ := Real.exp (-lam)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := exp_neg_lt_one hlam0
  have h1mq_ge : lam / 2 ≤ 1 - q := by
    have h1 : 1 + lam ≤ Real.exp lam := by linarith [Real.add_one_le_exp lam]
    have h2 : q ≤ 1 / (1 + lam) := by
      dsimp only [q]; rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) h1
    have h3 : 1 - 1 / (1 + lam) = lam / (1 + lam) := by field_simp [(by linarith : 1 + lam ≠ 0)]; ring
    have h4 : lam / 2 ≤ lam / (1 + lam) := div_le_div_of_nonneg_left hlam0.le (by linarith) (by linarith)
    linarith
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hlam0).mpr (by linarith))
  have hrew : ∀ u ∈ Set.Icc (0 : ℝ) 1, wBracket lam u =
      ((1 - Real.exp (-(2 * lam * (1 - u)))) / (1 - q) - 1) +
        (1 - u) * q * (∑' n : ℕ, q ^ n / ((u + 1) + (n : ℝ))) +
        Real.exp (-(2 * lam * (1 - u))) * (1 - u) * (∑' n : ℕ, q ^ n / ((2 - u) + (n : ℝ))) := fun u hu => by
    unfold wBracket
    rw [tsum_inv_add_eq_hypgeom (a := u + 1) (by linarith [hu.1]),
        tsum_inv_add_eq_hypgeom (a := 2 - u) (by linarith [hu.2])]
    ring
  refine ⟨fun u hu => ?_, fun u hu v hv => ?_⟩
  · rw [hrew u hu]
    have hS1 := tsum_q_div_add_bounds hlam0 hlam1 (a := u + 1) (by linarith [hu.1])
    have hS2 := tsum_q_div_add_bounds hlam0 hlam1 (a := 2 - u) (by linarith [hu.2])
    have hem2_le1 : Real.exp (-(2 * lam * (1 - u))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.2])
    have h1me2 : 0 ≤ 1 - Real.exp (-(2 * lam * (1 - u))) ∧ 1 - Real.exp (-(2 * lam * (1 - u))) ≤ 2 * lam := by
      refine ⟨by linarith, ?_⟩
      have : 1 - 2 * lam * (1 - u) ≤ Real.exp (-(2 * lam * (1 - u))) := by linarith [Real.add_one_le_exp (-(2 * lam * (1 - u)))]
      nlinarith [hu.1]
    have ht1 : |(1 - Real.exp (-(2 * lam * (1 - u)))) / (1 - q) - 1| ≤ 4 := by
      have hdiv_le : (1 - Real.exp (-(2 * lam * (1 - u)))) / (1 - q) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hdiv_nn : 0 ≤ (1 - Real.exp (-(2 * lam * (1 - u)))) / (1 - q) := div_nonneg h1me2.1 (by linarith)
      rw [abs_le]; constructor <;> linarith
    have ht2 : |(1 - u) * q * (∑' n : ℕ, q ^ n / ((u + 1) + (n : ℝ)))| ≤ 2 * (L + 1) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith [hu.2]) hq0.le) hS1.1)]
      have h1u : (1 - u) * q ≤ 1 := by nlinarith [hu.1, hu.2]
      nlinarith [hS1.1, hS1.2]
    have ht3 : |Real.exp (-(2 * lam * (1 - u))) * (1 - u) * (∑' n : ℕ, q ^ n / ((2 - u) + (n : ℝ)))| ≤ 2 * (L + 1) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [hu.2])) hS2.1)]
      have h1u : Real.exp (-(2 * lam * (1 - u))) * (1 - u) ≤ 1 := by nlinarith [hu.1, hu.2, Real.exp_pos (-(2 * lam * (1 - u)))]
      nlinarith [hS2.1, hS2.2]
    have htri := abs_add_le (((1 - Real.exp (-(2 * lam * (1 - u)))) / (1 - q) - 1) +
        (1 - u) * q * (∑' n : ℕ, q ^ n / ((u + 1) + (n : ℝ))))
      (Real.exp (-(2 * lam * (1 - u))) * (1 - u) * (∑' n : ℕ, q ^ n / ((2 - u) + (n : ℝ))))
    have htri2 := abs_add_le ((1 - Real.exp (-(2 * lam * (1 - u)))) / (1 - q) - 1)
      ((1 - u) * q * (∑' n : ℕ, q ^ n / ((u + 1) + (n : ℝ))))
    linarith
  · rw [hrew u hu, hrew v hv]
    set S1u := ∑' n : ℕ, q ^ n / ((u + 1) + (n : ℝ))
    set S1v := ∑' n : ℕ, q ^ n / ((v + 1) + (n : ℝ))
    set S2u := ∑' n : ℕ, q ^ n / ((2 - u) + (n : ℝ))
    set S2v := ∑' n : ℕ, q ^ n / ((2 - v) + (n : ℝ))
    set eu := Real.exp (-(2 * lam * (1 - u)))
    set ev := Real.exp (-(2 * lam * (1 - v)))
    have hS1u := tsum_q_div_add_bounds hlam0 hlam1 (a := u + 1) (by linarith [hu.1])
    have hS2u := tsum_q_div_add_bounds hlam0 hlam1 (a := 2 - u) (by linarith [hu.2])
    have hS1_lip : |S1u - S1v| ≤ 2 * |u - v| := by
      have h := tsum_q_div_add_lip hlam0 (a := u + 1) (b := v + 1) (by linarith [hu.1]) (by linarith [hv.1])
      rwa [show u + 1 - (v + 1) = u - v by ring] at h
    have hS2_lip : |S2u - S2v| ≤ 2 * |u - v| := by
      have h := tsum_q_div_add_lip hlam0 (a := 2 - u) (b := 2 - v) (by linarith [hu.2]) (by linarith [hv.2])
      rwa [show 2 - u - (2 - v) = -(u - v) by ring, abs_neg] at h
    have he_lip : |eu - ev| ≤ 2 * lam * |u - v| := by
      have h := abs_exp_neg_sub_le (a := 2 * lam * (1 - u)) (b := 2 * lam * (1 - v))
        (by nlinarith [hu.2]) (by nlinarith [hv.2])
      rwa [show 2 * lam * (1 - u) - 2 * lam * (1 - v) = -(2 * lam * (u - v)) by ring,
        abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)] at h
    have ht1 : |((1 - eu) / (1 - q) - 1) - ((1 - ev) / (1 - q) - 1)| ≤ 4 * |u - v| := by
      have hsub : ((1 - eu) / (1 - q) - 1) - ((1 - ev) / (1 - q) - 1) = (ev - eu) / (1 - q) := by ring
      rw [hsub, abs_div, abs_sub_comm, abs_of_pos (by linarith : 0 < 1 - q), div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg (u - v)]
    have ht2 : |(1 - u) * q * S1u - (1 - v) * q * S1v| ≤ (2 * L + 4) * |u - v| := by
      have hsp : (1 - u) * q * S1u - (1 - v) * q * S1v =
          (v - u) * q * S1u + (1 - v) * q * (S1u - S1v) := by ring
      rw [hsp]
      have htri := abs_add_le ((v - u) * q * S1u) ((1 - v) * q * (S1u - S1v))
      have ha1 : |(v - u) * q * S1u| ≤ 2 * (L + 1) * |u - v| := by
        rw [abs_mul, abs_mul, abs_sub_comm, abs_of_pos hq0, abs_of_nonneg hS1u.1]
        have hqle : |u - v| * q ≤ |u - v| := mul_le_of_le_one_right (abs_nonneg _) hq1.le
        calc |u - v| * q * S1u ≤ |u - v| * (2 * (L + 1)) := mul_le_mul hqle hS1u.2 hS1u.1 (abs_nonneg _)
          _ = 2 * (L + 1) * |u - v| := by ring
      have ha2 : |(1 - v) * q * (S1u - S1v)| ≤ 2 * |u - v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - v by linarith [hv.2]), abs_of_pos hq0]
        have h1v : (1 - v) * q ≤ 1 := by nlinarith [hv.1, hv.2]
        calc (1 - v) * q * |S1u - S1v| ≤ 1 * (2 * |u - v|) := mul_le_mul h1v hS1_lip (abs_nonneg _) zero_le_one
          _ = 2 * |u - v| := one_mul _
      linarith
    have ht3 : |eu * (1 - u) * S2u - ev * (1 - v) * S2v| ≤ (4 * L + 6) * |u - v| := by
      have hsp : eu * (1 - u) * S2u - ev * (1 - v) * S2v =
          (eu - ev) * (1 - u) * S2u + ev * (v - u) * S2u + ev * (1 - v) * (S2u - S2v) := by ring
      rw [hsp]
      have hev_le1 : ev ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hv.2])
      have hev_pos : 0 < ev := Real.exp_pos _
      have htri1 := abs_add_le ((eu - ev) * (1 - u) * S2u + ev * (v - u) * S2u) (ev * (1 - v) * (S2u - S2v))
      have htri2 := abs_add_le ((eu - ev) * (1 - u) * S2u) (ev * (v - u) * S2u)
      have ha1 : |(eu - ev) * (1 - u) * S2u| ≤ 2 * (L + 1) * |u - v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - u by linarith [hu.2]), abs_of_nonneg hS2u.1]
        have h1 : |eu - ev| * (1 - u) ≤ |u - v| := by
          have h2lam : 2 * lam ≤ 1 := by linarith
          calc |eu - ev| * (1 - u) ≤ (2 * lam * |u - v|) * 1 :=
                mul_le_mul he_lip (by linarith [hu.1]) (by linarith [hu.2]) (by positivity)
            _ ≤ 1 * |u - v| := by rw [mul_one]; exact mul_le_mul_of_nonneg_right h2lam (abs_nonneg _)
            _ = |u - v| := one_mul _
        calc |eu - ev| * (1 - u) * S2u ≤ |u - v| * (2 * (L + 1)) := mul_le_mul h1 hS2u.2 hS2u.1 (abs_nonneg _)
          _ = 2 * (L + 1) * |u - v| := by ring
      have ha2 : |ev * (v - u) * S2u| ≤ 2 * (L + 1) * |u - v| := by
        rw [abs_mul, abs_mul, abs_of_pos hev_pos, abs_sub_comm, abs_of_nonneg hS2u.1]
        have h1 : ev * |u - v| ≤ |u - v| := mul_le_of_le_one_left (abs_nonneg _) hev_le1
        calc ev * |u - v| * S2u ≤ |u - v| * (2 * (L + 1)) := mul_le_mul h1 hS2u.2 hS2u.1 (abs_nonneg _)
          _ = 2 * (L + 1) * |u - v| := by ring
      have ha3 : |ev * (1 - v) * (S2u - S2v)| ≤ 2 * |u - v| := by
        rw [abs_mul, abs_mul, abs_of_pos hev_pos, abs_of_nonneg (show 0 ≤ 1 - v by linarith [hv.2])]
        have h1 : ev * (1 - v) ≤ 1 := by nlinarith [hv.1, hv.2]
        calc ev * (1 - v) * |S2u - S2v| ≤ 1 * (2 * |u - v|) := mul_le_mul h1 hS2_lip (abs_nonneg _) zero_le_one
          _ = 2 * |u - v| := one_mul _
      linarith
    have hsp : (((1 - eu) / (1 - q) - 1) + (1 - u) * q * S1u + eu * (1 - u) * S2u) -
        (((1 - ev) / (1 - q) - 1) + (1 - v) * q * S1v + ev * (1 - v) * S2v) =
        ((((1 - eu) / (1 - q) - 1) - ((1 - ev) / (1 - q) - 1)) +
          ((1 - u) * q * S1u - (1 - v) * q * S1v)) +
        (eu * (1 - u) * S2u - ev * (1 - v) * S2v) := by ring
    rw [hsp]
    have htri1 := abs_add_le ((((1 - eu) / (1 - q) - 1) - ((1 - ev) / (1 - q) - 1)) +
        ((1 - u) * q * S1u - (1 - v) * q * S1v)) (eu * (1 - u) * S2u - ev * (1 - v) * S2v)
    have htri2 := abs_add_le (((1 - eu) / (1 - q) - 1) - ((1 - ev) / (1 - q) - 1))
      ((1 - u) * q * S1u - (1 - v) * q * S1v)
    have hsum_c : 4 * |u - v| + (2 * L + 4) * |u - v| + (4 * L + 6) * |u - v| ≤ (12 * L + 24) * |u - v| := by
      have : 4 + (2 * L + 4) + (4 * L + 6) ≤ 12 * L + 24 := by linarith
      calc 4 * |u - v| + (2 * L + 4) * |u - v| + (4 * L + 6) * |u - v|
          = (4 + (2 * L + 4) + (4 * L + 6)) * |u - v| := by ring
        _ ≤ (12 * L + 24) * |u - v| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
    linarith

private lemma exp_ratio_bounds_and_lip {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    let f : ℝ → ℝ := fun u => if u = 0 then -lam else (Real.exp (-(lam * u)) - 1) / u
    (∀ u ∈ Set.Icc (0 : ℝ) 1, |f u| ≤ 1) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f u - f v| ≤ |u - v|) := by
  intro f
  have hrep : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u = -lam * ∫ t in (0 : ℝ)..1, Real.exp (-(lam * u * t)) := fun u hu => by
    by_cases hu0 : u = 0
    · simp [f, hu0]
    · dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h => absurd h hu0)]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => Real.exp (-(lam * u * s)) / (-(lam * u)))
            (Real.exp (-(lam * u * t))) t := fun t _ => by
        have hlin : HasDerivAt (fun s : ℝ => -(lam * u * s)) (-(lam * u)) t := by
          have := ((hasDerivAt_id t).const_mul (lam * u)).fun_neg
          simpa using this
        have hne : -(lam * u) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hlam0.ne' hu0)
        convert hlin.exp.div_const (-(lam * u)) using 1; field_simp [hne]
      have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-(lam * u * t))) volume 0 1 :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [mul_one, mul_zero, neg_zero, Real.exp_zero]
      field_simp [hlam0.ne', hu0]; ring
  refine ⟨fun u hu => ?_, fun u hu v hv => ?_⟩
  · rw [hrep u hu, abs_mul, abs_neg, abs_of_pos hlam0]
    have hint1 : IntervalIntegrable (fun t : ℝ => Real.exp (-(lam * u * t))) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable 0 1
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, Real.exp (-(lam * u * t)) :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => (Real.exp_pos _).le
    have hle : |∫ t in (0 : ℝ)..1, Real.exp (-(lam * u * t))| ≤ 1 := by
      rw [abs_of_nonneg hnn]
      calc ∫ t in (0 : ℝ)..1, Real.exp (-(lam * u * t))
          ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on zero_le_one hint1 (continuous_const.intervalIntegrable 0 1) fun t ht =>
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam0.le hu.1) ht.1))
        _ = 1 := by simp
    nlinarith
  · rw [hrep u hu, hrep v hv, ← mul_sub, abs_mul, abs_neg, abs_of_pos hlam0]
    have hintu : IntervalIntegrable (fun t : ℝ => Real.exp (-(lam * u * t))) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable 0 1
    have hintv : IntervalIntegrable (fun t : ℝ => Real.exp (-(lam * v * t))) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hintu hintv]
    have hle : |∫ t in (0 : ℝ)..1, (Real.exp (-(lam * u * t)) - Real.exp (-(lam * v * t)))| ≤ lam * |u - v| := by
      calc |∫ t in (0 : ℝ)..1, (Real.exp (-(lam * u * t)) - Real.exp (-(lam * v * t)))|
          ≤ ∫ t in (0 : ℝ)..1, |Real.exp (-(lam * u * t)) - Real.exp (-(lam * v * t))| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _t in (0 : ℝ)..1, lam * |u - v| := by
            refine intervalIntegral.integral_mono_on zero_le_one (hintu.sub hintv).abs (continuous_const.intervalIntegrable 0 1) fun t ht => ?_
            have h := abs_exp_neg_sub_le (a := lam * u * t) (b := lam * v * t)
              (mul_nonneg (mul_nonneg hlam0.le hu.1) ht.1) (mul_nonneg (mul_nonneg hlam0.le hv.1) ht.1)
            rw [show lam * u * t - lam * v * t = (lam * t) * (u - v) by ring, abs_mul,
              show |lam * t| = lam * t from abs_of_nonneg (mul_nonneg hlam0.le ht.1)] at h
            calc |Real.exp (-(lam * u * t)) - Real.exp (-(lam * v * t))|
                ≤ (lam * t) * |u - v| := h
              _ ≤ (lam * 1) * |u - v| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hlam0.le) (abs_nonneg _)
              _ = lam * |u - v| := by ring
        _ = lam * |u - v| := by simp
    calc lam * |∫ t in (0 : ℝ)..1, (Real.exp (-(lam * u * t)) - Real.exp (-(lam * v * t)))|
        ≤ lam * (lam * |u - v|) := mul_le_mul_of_nonneg_left hle hlam0.le
      _ ≤ (1 / 2) * ((1 / 2) * |u - v|) := mul_le_mul hlam1 (mul_le_mul_of_nonneg_right hlam1 (abs_nonneg _)) (mul_nonneg hlam0.le (abs_nonneg _)) (by norm_num)
      _ ≤ |u - v| := by linarith [abs_nonneg (u - v)]

lemma h_var_ext_bounds_and_lip {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    let K : ℝ := Real.log (1 / lam) + 1
    (∀ u ∈ Set.Icc (0 : ℝ) 1, |h_var_ext lam u| ≤ 120 * K ^ 2) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h_var_ext lam u - h_var_ext lam v| ≤ 800 * K ^ 2 * |u - v|) := by
  intro K
  have hL0 : 0 ≤ Real.log (1 / lam) := Real.log_nonneg ((one_le_div hlam0).mpr (by linarith))
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith
  obtain ⟨hB_bd, hB_lip⟩ := wBracket_bounds_and_lip hlam0 hlam1
  obtain ⟨hf_bd, hf_lip⟩ := exp_ratio_bounds_and_lip hlam0 hlam1
  have hhr_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |h_ratio_ext lam u| ≤ 10 * K := fun u hu => by
    unfold h_ratio_ext
    have he1 : Real.exp (-(lam * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    have htri := abs_add_le (if u = 0 then -lam else (Real.exp (-(lam * u)) - 1) / u)
      (Real.exp (-(lam * u)) * wBracket lam u)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at htri
    have h1 := hf_bd u hu; have h2 := hB_bd u hu
    have : Real.exp (-(lam * u)) * |wBracket lam u| ≤ |wBracket lam u| := by nlinarith [abs_nonneg (wBracket lam u)]
    dsimp only [K] at *; linarith
  have hw_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w_lambda_ext lam u + 1| ≤ 11 * K := fun u hu => by
    unfold w_lambda_ext
    have he1 : Real.exp (-(lam * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    have h2 := hB_bd u hu
    have h1 : |Real.exp (-(lam * u)) * (1 + u * wBracket lam u)| ≤ 1 + |wBracket lam u| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have htri := abs_add_le (1 : ℝ) (u * wBracket lam u)
      rw [abs_one, abs_mul, abs_of_nonneg hu.1] at htri
      have : u * |wBracket lam u| ≤ |wBracket lam u| := by nlinarith [hu.2, abs_nonneg (wBracket lam u)]
      have h1u : |1 + u * wBracket lam u| ≤ 1 + |wBracket lam u| := by linarith
      calc Real.exp (-(lam * u)) * |1 + u * wBracket lam u|
          ≤ 1 * (1 + |wBracket lam u|) := mul_le_mul he1 h1u (abs_nonneg _) zero_le_one
        _ = 1 + |wBracket lam u| := one_mul _
    have htri := abs_add_le (Real.exp (-(lam * u)) * (1 + u * wBracket lam u)) 1
    rw [abs_one] at htri; dsimp only [K] at *; linarith
  have hhr_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h_ratio_ext lam u - h_ratio_ext lam v| ≤ 30 * K * |u - v| := fun u hu v hv => by
    unfold h_ratio_ext
    set fu := if u = 0 then -lam else (Real.exp (-(lam * u)) - 1) / u
    set fv := if v = 0 then -lam else (Real.exp (-(lam * v)) - 1) / v
    set eu := Real.exp (-(lam * u)); set ev := Real.exp (-(lam * v))
    have he_lip : |eu - ev| ≤ (1 / 2 : ℝ) * |u - v| := by
      have h := abs_exp_neg_sub_le (a := lam * u) (b := lam * v) (by nlinarith [hu.1]) (by nlinarith [hv.1])
      rw [show lam * u - lam * v = lam * (u - v) by ring, abs_mul, abs_of_pos hlam0] at h
      exact h.trans (mul_le_mul_of_nonneg_right hlam1 (abs_nonneg _))
    have hsp : (fu + eu * wBracket lam u) - (fv + ev * wBracket lam v) =
        (fu - fv) + (eu - ev) * wBracket lam u + ev * (wBracket lam u - wBracket lam v) := by ring
    rw [hsp]
    have htri1 := abs_add_le ((fu - fv) + (eu - ev) * wBracket lam u) (ev * (wBracket lam u - wBracket lam v))
    have htri2 := abs_add_le (fu - fv) ((eu - ev) * wBracket lam u)
    have h1 := hf_lip u hu v hv
    have h2 : |(eu - ev) * wBracket lam u| ≤ (1 / 2) * (9 * K) * |u - v| := by
      rw [abs_mul]; have := hB_bd u hu
      have hBk : |wBracket lam u| ≤ 9 * K := by dsimp only [K] at *; linarith
      calc |eu - ev| * |wBracket lam u| ≤ ((1 / 2 : ℝ) * |u - v|) * (9 * K) :=
            mul_le_mul he_lip hBk (abs_nonneg _) (by positivity)
        _ = (1 / 2) * (9 * K) * |u - v| := by ring
    have h3 : |ev * (wBracket lam u - wBracket lam v)| ≤ 24 * K * |u - v| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hev1 : ev ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hv.1])
      have hBl := hB_lip u hu v hv
      have hBl2 : |wBracket lam u - wBracket lam v| ≤ 24 * K * |u - v| := by
        refine hBl.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        dsimp only [K]; linarith
      calc ev * |wBracket lam u - wBracket lam v| ≤ 1 * (24 * K * |u - v|) :=
            mul_le_mul hev1 hBl2 (abs_nonneg _) zero_le_one
        _ = 24 * K * |u - v| := one_mul _
    have hsum : |u - v| + (1 / 2) * (9 * K) * |u - v| + 24 * K * |u - v| ≤ 30 * K * |u - v| := by
      calc |u - v| + (1 / 2) * (9 * K) * |u - v| + 24 * K * |u - v|
          = (1 + 28.5 * K) * |u - v| := by ring
        _ ≤ (30 * K) * |u - v| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hw_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |(w_lambda_ext lam u + 1) - (w_lambda_ext lam v + 1)| ≤ 38 * K * |u - v| := fun u hu v hv => by
    rw [show (w_lambda_ext lam u + 1) - (w_lambda_ext lam v + 1) = w_lambda_ext lam u - w_lambda_ext lam v by ring]
    unfold w_lambda_ext
    set eu := Real.exp (-(lam * u)); set ev := Real.exp (-(lam * v))
    have he_lip : |eu - ev| ≤ (1 / 2 : ℝ) * |u - v| := by
      have h := abs_exp_neg_sub_le (a := lam * u) (b := lam * v) (by nlinarith [hu.1]) (by nlinarith [hv.1])
      rw [show lam * u - lam * v = lam * (u - v) by ring, abs_mul, abs_of_pos hlam0] at h
      exact h.trans (mul_le_mul_of_nonneg_right hlam1 (abs_nonneg _))
    have hsp : eu * (1 + u * wBracket lam u) - ev * (1 + v * wBracket lam v) =
        (eu - ev) * (1 + u * wBracket lam u) + ev * (u - v) * wBracket lam u +
          ev * v * (wBracket lam u - wBracket lam v) := by ring
    rw [hsp]
    have htri1 := abs_add_le ((eu - ev) * (1 + u * wBracket lam u) + ev * (u - v) * wBracket lam u)
      (ev * v * (wBracket lam u - wBracket lam v))
    have htri2 := abs_add_le ((eu - ev) * (1 + u * wBracket lam u)) (ev * (u - v) * wBracket lam u)
    have hBk : |wBracket lam u| ≤ 9 * K := by have := hB_bd u hu; dsimp only [K] at *; linarith
    have hev1 : ev ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hv.1])
    have hev0 : 0 < ev := Real.exp_pos _
    have h1 : |(eu - ev) * (1 + u * wBracket lam u)| ≤ 5 * K * |u - v| := by
      rw [abs_mul]
      have h1u : |1 + u * wBracket lam u| ≤ 10 * K := by
        have ht := abs_add_le (1 : ℝ) (u * wBracket lam u)
        rw [abs_one, abs_mul, abs_of_nonneg hu.1] at ht
        nlinarith [hu.2, abs_nonneg (wBracket lam u)]
      calc |eu - ev| * |1 + u * wBracket lam u| ≤ ((1 / 2 : ℝ) * |u - v|) * (10 * K) :=
            mul_le_mul he_lip h1u (abs_nonneg _) (by positivity)
        _ = 5 * K * |u - v| := by ring
    have h2 : |ev * (u - v) * wBracket lam u| ≤ 9 * K * |u - v| := by
      rw [abs_mul, abs_mul, abs_of_pos hev0]
      have heu : ev * |u - v| ≤ |u - v| := mul_le_of_le_one_left (abs_nonneg _) hev1
      calc ev * |u - v| * |wBracket lam u| ≤ |u - v| * (9 * K) := mul_le_mul heu hBk (abs_nonneg _) (abs_nonneg _)
        _ = 9 * K * |u - v| := by ring
    have h3 : |ev * v * (wBracket lam u - wBracket lam v)| ≤ 24 * K * |u - v| := by
      rw [abs_mul, abs_mul, abs_of_pos hev0, abs_of_nonneg hv.1]
      have hBl := hB_lip u hu v hv
      have hBl2 : |wBracket lam u - wBracket lam v| ≤ 24 * K * |u - v| := by
        refine hBl.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        dsimp only [K]; linarith
      have hevv : ev * v ≤ 1 := by nlinarith [hv.1, hv.2]
      calc ev * v * |wBracket lam u - wBracket lam v| ≤ 1 * (24 * K * |u - v|) :=
            mul_le_mul hevv hBl2 (abs_nonneg _) zero_le_one
        _ = 24 * K * |u - v| := one_mul _
    linarith
  refine ⟨fun u hu => ?_, fun u hu v hv => ?_⟩
  · unfold h_var_ext; rw [abs_mul]
    have := hhr_bd u hu; have := hw_bd u hu
    nlinarith [abs_nonneg (h_ratio_ext lam u), abs_nonneg (w_lambda_ext lam u + 1)]
  · unfold h_var_ext
    have hsp : h_ratio_ext lam u * (w_lambda_ext lam u + 1) - h_ratio_ext lam v * (w_lambda_ext lam v + 1) =
        (h_ratio_ext lam u - h_ratio_ext lam v) * (w_lambda_ext lam u + 1) +
          h_ratio_ext lam v * ((w_lambda_ext lam u + 1) - (w_lambda_ext lam v + 1)) := by ring
    rw [hsp]
    have htri := abs_add_le ((h_ratio_ext lam u - h_ratio_ext lam v) * (w_lambda_ext lam u + 1))
      (h_ratio_ext lam v * ((w_lambda_ext lam u + 1) - (w_lambda_ext lam v + 1)))
    rw [abs_mul, abs_mul] at htri
    have h1 := hhr_lip u hu v hv; have h2 := hw_bd u hu
    have h3 := hhr_bd v hv; have h4 := hw_lip u hu v hv
    have ha1 : |h_ratio_ext lam u - h_ratio_ext lam v| * |w_lambda_ext lam u + 1| ≤ 330 * K ^ 2 * |u - v| := by
      nlinarith [abs_nonneg (h_ratio_ext lam u - h_ratio_ext lam v), abs_nonneg (w_lambda_ext lam u + 1), abs_nonneg (u - v)]
    have ha2 : |h_ratio_ext lam v| * |(w_lambda_ext lam u + 1) - (w_lambda_ext lam v + 1)| ≤ 380 * K ^ 2 * |u - v| := by
      nlinarith [abs_nonneg (h_ratio_ext lam v), abs_nonneg ((w_lambda_ext lam u + 1) - (w_lambda_ext lam v + 1)), abs_nonneg (u - v)]
    nlinarith [abs_nonneg (u - v)]

lemma continuousOn_of_lipschitzOn_Icc {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f u - f v| ≤ C * |u - v|) :
    ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
  intro u hu; rw [Metric.continuousWithinAt_iff]; intro ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun v hv hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f v - f u| = |f u - f v| := abs_sub_comm _ _
    _ ≤ C * |u - v| := hlip u hu v hv
    _ = C * |v - u| := by rw [abs_sub_comm]
    _ ≤ (C + 1) * |v - u| := by nlinarith [abs_nonneg (v - u)]
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := by field_simp [(show C + 1 ≠ 0 by linarith)]

end

/-- Non-vacuity witness: exact `${}_2F_1` identity and `BFH` Lem. 2.2 uniform bound at `λ = 1/2, u = 1/2`. -/
example :
    w_lambda_ext (1 / 2) (1 / 2) = w_lambda (1 / 2) (1 / 2) ∧
    |w_lambda (1 / 2) (1 / 2) - (1 + 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * Real.log (1 / (1 / 2 : ℝ)))| ≤
      15 * (1 / 2 : ℝ) :=
  ⟨w_lambda_ext_eq_w_lambda (by norm_num) (by norm_num) (by norm_num),
   w_lambda_bfh_lemma22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end MultiscaleBulk.OptLambda
