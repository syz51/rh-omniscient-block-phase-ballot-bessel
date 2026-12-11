/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_ParsevalPart1b
import Foundations.LibANTGL1.DirichletPolyMeanValue

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Short-Interval Parseval (Part 2: Smoothing & High-Frequency Tail)

Proves the three analytic error bounds used in `mr_short_interval_mu_chi`:
1. `box_smooth_err_le`: pointwise error of replacing the sharp boxcar `boxInd δ` by `boxGaussKer δ σ`
2. `high_freq_gauss_tail_le`: Gaussian tail bound over `|t| > K / σ` via `dirichlet_poly_t_mean_value`
3. `additive_to_mult_block_err`: converting the additive short sum `(1/H) ∑_{x < n ≤ x + H} a_n`
   into the logarithmic boxcar sum on each sub-block `[X_m, X_m + X / M]`
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- Elementary Lipschitz lower bound for `log`: for `0 < u, w ≤ B`, `|u - w| / B ≤ |log u - log w|`. -/
lemma abs_sub_div_le_abs_log_sub {u w B : ℝ} (hu : 0 < u) (hw : 0 < w)
    (huB : u ≤ B) (hwB : w ≤ B) :
    |u - w| / B ≤ |Real.log u - Real.log w| := by
  have hB_pos : 0 < B := lt_of_lt_of_le hu huB
  have hcase : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ B → (b - a) / B ≤ Real.log b - Real.log a := fun a b ha hab hbB => by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hlog
    have h1 : (b - a) / b ≤ Real.log b - Real.log a := by
      have : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
      linarith
    exact (div_le_div_of_nonneg_left (by linarith) hb hbB).trans h1
  rcases le_total u w with hle | hle
  · rw [abs_of_nonpos (by linarith), neg_sub, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hu hle)), neg_sub]
    exact hcase u w hu hle hwB
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hw hle))]
    exact hcase w u hw hle huB

/-- Counting integers `n ∈ (X, 4X]` with `|log n - c| ≤ r`: at most `8 X r + 2`. -/
lemma card_Ioc_log_ball_le {X c r : ℝ} (hX : 16 ≤ X) (hr : 0 < r)
    (hc_hi : c ≤ Real.log (2 * X) + 1 / 4) :
    (((Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊).filter (fun n : ℕ => |Real.log (n : ℝ) - c| ≤ r)).card : ℝ) ≤
      8 * X * r + 2 := by
  have hX_pos : 0 < X := by linarith
  have hexp_le : Real.exp c ≤ 4 * X := by
    calc Real.exp c ≤ Real.exp (Real.log (2 * X) + 1 / 4) := Real.exp_le_exp.mpr hc_hi
      _ = 2 * X * Real.exp (1 / 4) := by rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ 2 * X * 2 := by
          have he : Real.exp (1 / 4 : ℝ) ≤ 2 := by
            have h1 : Real.exp (1 / 4 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
            have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 4 := by
              rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          nlinarith
      _ = 4 * X := by ring
  set S : Finset ℕ := (Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊).filter (fun n : ℕ => |Real.log (n : ℝ) - c| ≤ r)
  have hmem_bd : ∀ n ∈ S, |(n : ℝ) - Real.exp c| ≤ 4 * X * r := fun n hn => by
    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hlog := (Finset.mem_filter.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : X < (n : ℝ) := Nat.lt_of_floor_lt hI.1
      linarith
    have hn_le : (n : ℝ) ≤ 4 * X := (Nat.cast_le.mpr hI.2).trans (Nat.floor_le (by positivity))
    have hlip := abs_sub_div_le_abs_log_sub hn_pos (Real.exp_pos c) hn_le hexp_le
    rw [Real.log_exp] at hlip
    have h1 := (div_le_iff₀ (by positivity)).mp (hlip.trans hlog)
    linarith
  by_cases hlow : Real.exp c - 4 * X * r ≤ 0
  · have hsub : S ⊆ Finset.Icc 1 ⌊8 * X * r⌋₊ := fun n hn => by
      have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      have hbd := (abs_le.mp (hmem_bd n hn)).2
      refine Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (by linarith)⟩
    calc (S.card : ℝ) ≤ ((Finset.Icc 1 ⌊8 * X * r⌋₊).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (⌊8 * X * r⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 8 * X * r + 2 := by linarith [Nat.floor_le (show 0 ≤ 8 * X * r by positivity)]
  · push Not at hlow
    have hsub : S ⊆ Finset.Icc ⌊Real.exp c - 4 * X * r⌋₊ ⌊Real.exp c + 4 * X * r⌋₊ := fun n hn => by
      have hbd := abs_le.mp (hmem_bd n hn)
      refine Finset.mem_Icc.mpr ⟨Nat.floor_le_of_le (by linarith), Nat.le_floor (by linarith)⟩
    calc (S.card : ℝ) ≤ ((Finset.Icc ⌊Real.exp c - 4 * X * r⌋₊ ⌊Real.exp c + 4 * X * r⌋₊).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ (⌊Real.exp c + 4 * X * r⌋₊ : ℝ) - (⌊Real.exp c - 4 * X * r⌋₊ : ℝ) + 1 := by
          rw [Nat.card_Icc]
          have hle : ⌊Real.exp c - 4 * X * r⌋₊ ≤ ⌊Real.exp c + 4 * X * r⌋₊ :=
            Nat.floor_mono (by nlinarith)
          have hcast : ((⌊Real.exp c + 4 * X * r⌋₊ + 1 - ⌊Real.exp c - 4 * X * r⌋₊ : ℕ) : ℝ) =
              (⌊Real.exp c + 4 * X * r⌋₊ : ℝ) + 1 - (⌊Real.exp c - 4 * X * r⌋₊ : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          linarith
      _ ≤ 8 * X * r + 2 := by
          have h1 := Nat.floor_le (show 0 ≤ Real.exp c + 4 * X * r by nlinarith)
          have h2 := Nat.lt_floor_add_one (Real.exp c - 4 * X * r)
          linarith

/-- Dyadic-shell bound on `∑_{n ∈ (X, 4X]} (1/n) * min(1, σ² / (log n - c)²)`. -/
lemma sum_inv_tail_log_le {X c σ : ℝ} (hX : 16 ≤ X) (hσ : 0 < σ) (hσ_le : σ ≤ 1 / 4)
    (hc_lo : Real.log X ≤ c) (hc_hi : c ≤ Real.log (2 * X) + 1 / 4) :
    ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊,
      (1 / (n : ℝ)) * (if |Real.log (n : ℝ) - c| ≤ σ then (1 : ℝ) else σ ^ 2 / (Real.log (n : ℝ) - c) ^ 2) ≤
      40 * σ + 8 / X := by
  have hX_pos : 0 < X := by linarith
  set I : Finset ℕ := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  set S₀ : Finset ℕ := I.filter (fun n : ℕ => |Real.log (n : ℝ) - c| ≤ σ)
  set K : ℕ := ⌈2 / σ⌉₊ + 2
  set Sh : ℕ → Finset ℕ := fun k => I.filter (fun n => (2 : ℝ) ^ k * σ < |Real.log (n : ℝ) - c| ∧ |Real.log (n : ℝ) - c| ≤ (2 : ℝ) ^ (k + 1) * σ)
  have h2pow_ge : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ]; push_cast; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  have hcover : I ⊆ S₀ ∪ (Finset.range K).biUnion Sh := by
    intro n hn
    by_cases hle : |Real.log (n : ℝ) - c| ≤ σ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hle⟩)
    · push Not at hle
      refine Finset.mem_union_right _ ?_
      have hI := Finset.mem_Ioc.mp hn
      have hn_gt : X < (n : ℝ) := Nat.lt_of_floor_lt hI.1
      have hn_le : (n : ℝ) ≤ 4 * X := (Nat.cast_le.mpr hI.2).trans (Nat.floor_le (by positivity))
      have hlog_bd : |Real.log (n : ℝ) - c| ≤ 2 := by
        have hlo : Real.log X ≤ Real.log (n : ℝ) := Real.log_le_log hX_pos hn_gt.le
        have hhi : Real.log (n : ℝ) ≤ Real.log (4 * X) := Real.log_le_log (by linarith) hn_le
        have hlog4' : Real.log 4 ≤ 2 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h4e : (4 : ℝ) ≤ Real.exp 2 := by
            have : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith
          have := Real.log_le_log (by norm_num) h4e; rwa [Real.log_exp] at this
        have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [Real.log_mul (by norm_num) hX_pos.ne'] at hhi hc_hi
        rw [abs_le]; constructor <;> linarith
      have hex_k : ∃ k < K, (2 : ℝ) ^ k * σ < |Real.log (n : ℝ) - c| ∧ |Real.log (n : ℝ) - c| ≤ (2 : ℝ) ^ (k + 1) * σ := by
        have hK_big : |Real.log (n : ℝ) - c| ≤ (2 : ℝ) ^ K * σ := by
          have h1 : 2 / σ ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith [Nat.le_ceil (2 / σ)]
          have h2 : 2 ≤ (K : ℝ) * σ := (div_le_iff₀ hσ).mp h1
          have h3 : (K : ℝ) * σ ≤ (2 : ℝ) ^ K * σ := mul_le_mul_of_nonneg_right (h2pow_ge K) hσ.le
          linarith
        -- Choose smallest `m ≤ K` with `|log n - c| ≤ 2^m * σ`; since `m = 0` fails (`σ < |...|`), `k = m - 1` works!
        have hex : ∃ m, |Real.log (n : ℝ) - c| ≤ (2 : ℝ) ^ m * σ := ⟨K, hK_big⟩
        set m := Nat.find hex
        have hm_spec : |Real.log (n : ℝ) - c| ≤ (2 : ℝ) ^ m * σ := Nat.find_spec hex
        have hm_le : m ≤ K := Nat.find_min' hex hK_big
        have hm_pos : 0 < m := by
          by_contra h0; push Not at h0
          have hm0 : m = 0 := by omega
          rw [hm0, pow_zero, one_mul] at hm_spec; linarith
        refine ⟨m - 1, by omega, ?_, by rw [Nat.sub_add_cancel hm_pos]; exact hm_spec⟩
        exact lt_of_not_ge (Nat.find_min hex (by omega : m - 1 < m))
      obtain ⟨k, hk, h1, h2⟩ := hex_k
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, Finset.mem_filter.mpr ⟨hn, h1, h2⟩⟩
  let f : ℕ → ℝ := fun n => (1 / (n : ℝ)) * (if |Real.log (n : ℝ) - c| ≤ σ then (1 : ℝ) else σ ^ 2 / (Real.log (n : ℝ) - c) ^ 2)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n => by dsimp only [f]; split_ifs <;> positivity
  have hsum_le : ∑ n ∈ I, f n ≤ (∑ n ∈ S₀, f n) + ∑ k ∈ Finset.range K, ∑ n ∈ Sh k, f n := by
    have hdisj0 : Disjoint S₀ ((Finset.range K).biUnion Sh) := Finset.disjoint_left.mpr fun n h1 h2 => by
      have ha := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_biUnion.mp h2 with ⟨k, _, hk⟩
      have hb := (Finset.mem_filter.mp hk).2.1
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hdisjSh : Set.PairwiseDisjoint (Finset.range K : Set ℕ) Sh := fun k₁ _ k₂ _ hne =>
      Finset.disjoint_left.mpr fun n h1 h2 => by
        have ha := (Finset.mem_filter.mp h1).2
        have hb := (Finset.mem_filter.mp h2).2
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hp : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        · have hp : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
    calc ∑ n ∈ I, f n ≤ ∑ n ∈ S₀ ∪ (Finset.range K).biUnion Sh, f n :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun n _ _ => hf_nn n
      _ = (∑ n ∈ S₀, f n) + ∑ n ∈ (Finset.range K).biUnion Sh, f n := Finset.sum_union hdisj0
      _ = (∑ n ∈ S₀, f n) + ∑ k ∈ Finset.range K, ∑ n ∈ Sh k, f n := by rw [Finset.sum_biUnion hdisjSh]
  have hS₀_bd : ∑ n ∈ S₀, f n ≤ 8 * σ + 2 / X := by
    calc ∑ n ∈ S₀, f n ≤ ∑ _n ∈ S₀, (1 / X) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
          have hle := (Finset.mem_filter.mp hn).2
          have hn_gt : X < (n : ℝ) := Nat.lt_of_floor_lt hI.1
          dsimp only [f]; rw [ite_eq_left_iff.mpr fun hc => (hc hle).elim, mul_one]
          exact one_div_le_one_div_of_le hX_pos hn_gt.le
      _ = (S₀.card : ℝ) / X := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (8 * X * σ + 2) / X := div_le_div_of_nonneg_right (card_Ioc_log_ball_le hX hσ hc_hi) hX_pos.le
      _ = 8 * σ + 2 / X := by field_simp [hX_pos.ne']
  have hSh_bd : ∀ k ∈ Finset.range K, ∑ n ∈ Sh k, f n ≤ 16 * σ * (1 / 2 : ℝ) ^ k + (2 / X) * (1 / 4 : ℝ) ^ k := fun k _ => by
    have hcard : (Sh k).card ≤ (I.filter (fun n : ℕ => |Real.log (n : ℝ) - c| ≤ (2 : ℝ) ^ (k + 1) * σ)).card :=
      Finset.card_le_card fun n hn => by have hf := Finset.mem_filter.mp hn; exact Finset.mem_filter.mpr ⟨hf.1, hf.2.2⟩
    have hcard_r : ((Sh k).card : ℝ) ≤ 8 * X * ((2 : ℝ) ^ (k + 1) * σ) + 2 :=
      (Nat.cast_le.mpr hcard).trans (card_Ioc_log_ball_le hX (by positivity) hc_hi)
    calc ∑ n ∈ Sh k, f n ≤ ∑ _n ∈ Sh k, ((1 / X) * (1 / (4 : ℝ) ^ k)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
          have hlo := (Finset.mem_filter.mp hn).2.1
          have hn_gt : X < (n : ℝ) := Nat.lt_of_floor_lt hI.1
          have hgt_σ : σ < |Real.log (n : ℝ) - c| := lt_of_le_of_lt (by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); nlinarith) hlo
          dsimp only [f]; rw [ite_eq_right_iff.mpr fun hc => (not_le.mpr hgt_σ hc).elim]
          refine mul_le_mul (one_div_le_one_div_of_le hX_pos hn_gt.le) ?_ (by positivity) (by positivity)
          have hsq : ((2 : ℝ) ^ k * σ) ^ 2 ≤ (Real.log (n : ℝ) - c) ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) hlo.le 2
            rwa [sq_abs] at h1
          have hrew : ((2 : ℝ) ^ k * σ) ^ 2 = (4 : ℝ) ^ k * σ ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
          rw [hrew] at hsq
          rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) (by positivity)]
          linarith
      _ = ((Sh k).card : ℝ) * ((1 / X) * (1 / (4 : ℝ) ^ k)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * X * ((2 : ℝ) ^ (k + 1) * σ) + 2) * ((1 / X) * (1 / (4 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = 16 * σ * (1 / 2 : ℝ) ^ k + (2 / X) * (1 / 4 : ℝ) ^ k := by
          have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
          rw [pow_succ, one_div_pow, one_div_pow, h4k]
          field_simp [hX_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']; ring
  have hgeom2 : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
    have hex : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 * (1 - (1 / 2 : ℝ) ^ m) := fun m => by
      induction m with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hex K]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K by positivity]
  have hgeom4 : ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k ≤ 2 := by
    refine (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) k).trans hgeom2
  have hsum_Sh : ∑ k ∈ Finset.range K, ∑ n ∈ Sh k, f n ≤ 32 * σ + 4 / X := by
    calc ∑ k ∈ Finset.range K, ∑ n ∈ Sh k, f n
        ≤ ∑ k ∈ Finset.range K, (16 * σ * (1 / 2 : ℝ) ^ k + (2 / X) * (1 / 4 : ℝ) ^ k) := Finset.sum_le_sum hSh_bd
      _ = 16 * σ * (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) + (2 / X) * (∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 16 * σ * 2 + (2 / X) * 2 := by gcongr
      _ = 32 * σ + 4 / X := by ring
  have h2X_pos : 0 < 2 / X := by positivity
  have h8X : 8 * σ + 2 / X + (32 * σ + 4 / X) ≤ 40 * σ + 8 / X := by
    have h1 : 2 / X + 4 / X + 2 / X = 8 / X := by ring
    linarith only [h2X_pos, h1]
  linarith only [hsum_le, hS₀_bd, hsum_Sh, h8X]

/-- Pointwise smoothing error bound for replacing `boxInd δ` by `boxGaussKer δ σ`. -/
lemma box_smooth_err_le {X δ σ v : ℝ} (hX : 16 ≤ X) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hσ : 0 < σ) (hσ_le : σ ≤ δ) (hv_lo : Real.log X ≤ v) (hv_hi : v ≤ Real.log (2 * X)) :
    ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊,
      (1 / (n : ℝ)) * |boxInd δ (Real.log (n : ℝ) - v) - boxGaussKer δ σ (Real.log (n : ℝ) - v)| ≤
      80 * (σ / δ) + 16 / (δ * X) := by
  let t1 : ℕ → ℝ := fun n => if |Real.log (n : ℝ) - v| ≤ σ then (1 : ℝ) else σ ^ 2 / (Real.log (n : ℝ) - v) ^ 2
  let t2 : ℕ → ℝ := fun n => if |Real.log (n : ℝ) - (v + δ)| ≤ σ then (1 : ℝ) else σ ^ 2 / (Real.log (n : ℝ) - (v + δ)) ^ 2
  have hpt : ∀ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊,
      |boxInd δ (Real.log (n : ℝ) - v) - boxGaussKer δ σ (Real.log (n : ℝ) - v)| ≤ (1 / δ) * (t1 n + t2 n) := fun n _ => by
    set y := Real.log (n : ℝ) - v
    have hbd := boxGaussKer_bounds hδ hσ y
    have hyδ : Real.log (n : ℝ) - (v + δ) = y - δ := by dsimp only [y]; ring
    have ht1_nn : 0 ≤ t1 n := by dsimp only [t1]; split_ifs <;> positivity
    have ht2_nn : 0 ≤ t2 n := by dsimp only [t2]; split_ifs <;> positivity
    by_cases h1 : |y| ≤ σ
    · have ht1 : t1 n = 1 := ite_eq_left_iff.mpr fun hc => (hc h1).elim
      rw [ht1]; exact hbd.2.2.1.trans (by nlinarith [one_div_pos.mpr hδ])
    · by_cases h2 : |y - δ| ≤ σ
      · have ht2 : t2 n = 1 := by dsimp only [t2]; rw [hyδ]; exact ite_eq_left_iff.mpr fun hc => (hc h2).elim
        rw [ht2]; exact hbd.2.2.1.trans (by nlinarith [one_div_pos.mpr hδ])
      · have ht1 : t1 n = σ ^ 2 / y ^ 2 := ite_eq_right_iff.mpr fun hc => (h1 hc).elim
        have ht2 : t2 n = σ ^ 2 / (y - δ) ^ 2 := by dsimp only [t2]; rw [hyδ]; exact ite_eq_right_iff.mpr fun hc => (h2 hc).elim
        rw [ht1, ht2]
        rcases lt_or_ge y 0 with hy0 | hy0
        · exact (hbd.2.2.2.1 hy0).trans (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ σ ^ 2 / (y - δ) ^ 2 by positivity]) (by positivity))
        · rcases lt_or_ge δ y with hyδ' | hyδ'
          · exact (hbd.2.2.2.2.1 hyδ').trans (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ σ ^ 2 / y ^ 2 by positivity]) (by positivity))
          · have hy0_pos : 0 < y := by
              by_contra hle; have hyz : y = 0 := by linarith
              rw [hyz, abs_zero] at h1; exact h1 hσ.le
            have hyδ_lt : y < δ := by
              by_contra hge; have hyz : y - δ = 0 := by linarith
              rw [hyz, abs_zero] at h2; exact h2 hσ.le
            exact hbd.2.2.2.2.2 hy0_pos hyδ_lt
  have hsum1 := sum_inv_tail_log_le hX hσ (hσ_le.trans hδ_le) hv_lo (by linarith)
  have hsum2 := sum_inv_tail_log_le (c := v + δ) hX hσ (hσ_le.trans hδ_le) (by linarith) (by linarith)
  calc ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (1 / (n : ℝ)) * |boxInd δ (Real.log (n : ℝ) - v) - boxGaussKer δ σ (Real.log (n : ℝ) - v)|
      ≤ ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (1 / (n : ℝ)) * ((1 / δ) * (t1 n + t2 n)) :=
        Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hpt n hn) (by positivity)
    _ = (1 / δ) * ((∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (1 / (n : ℝ)) * t1 n) +
          ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (1 / (n : ℝ)) * t2 n) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ (1 / δ) * ((40 * σ + 8 / X) + (40 * σ + 8 / X)) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
    _ = 80 * (σ / δ) + 16 / (δ * X) := by field_simp [hδ.ne', (by linarith : X ≠ 0)]; ring

/-- High-frequency Gaussian tail bound over `|t| > K / σ` using `dirichlet_poly_t_mean_value`. -/
theorem high_freq_gauss_tail_le :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ (X σ K : ℝ) (c : ℕ → ℂ),
        16 ≤ X → 0 < σ → 2 ≤ σ * X → 1 ≤ K →
        (∀ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, ‖c n‖ ≤ 1 / (n : ℝ)) →
        ∫ t in {t : ℝ | K / σ < |t|},
          Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) *
            ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
          C_tail * Real.exp (-K ^ 2 / (2 * Real.pi)) := by
  obtain ⟨C_mv, hC_mv_pos, hmv_all⟩ := Foundations.LibANTGL1.dirichlet_poly_t_mean_value
  set B_blk : ℝ := 4 * (1 + 32 * C_mv)
  have hB_pos : 0 < B_blk := by dsimp only [B_blk]; positivity
  refine ⟨6 * B_blk, by positivity, fun X σ K c hX hσ hσX hK hc => ?_⟩
  have hX_pos : 0 < X := by linarith
  set S : Finset ℕ := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  set N : ℕ := ⌊4 * X⌋₊
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  let a : ℕ → ℂ := fun n => if n ∈ S then c n else 0
  let F : ℝ → ℂ := fun t => ∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hF_eq : ∀ t : ℝ, F t = Foundations.LibANTGL1.dirichletPoly N a t := fun t => by
    unfold Foundations.LibANTGL1.dirichletPoly
    have hsub : S ⊆ Finset.Icc 1 N := fun n hn => by
      have hI := Finset.mem_Ioc.mp hn
      have : 1 ≤ n := by
        have : 16 ≤ ⌊X⌋₊ := Nat.le_floor hX
        omega
      exact Finset.mem_Icc.mpr ⟨this, hI.2⟩
    calc ∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)
        = ∑ n ∈ S, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) :=
          Finset.sum_congr rfl fun n hn => by simp only [a, hn, ↓reduceIte]; congr 2; ring
      _ = ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) :=
          Finset.sum_subset hsub fun n _ hnot => by simp [a, hnot]
  have hl2_a : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ 4 / X := by
    have hsub : S ⊆ Finset.Icc 1 N := fun n hn => by
      have hI := Finset.mem_Ioc.mp hn; have : 16 ≤ ⌊X⌋₊ := Nat.le_floor hX; exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
    have h1 : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
      rw [← Finset.sum_subset hsub (fun n _ hnot => by simp [a, hnot])]
      exact Finset.sum_congr rfl fun n hn => by simp [a, hn]
    rw [h1]
    calc ∑ n ∈ S, ‖c n‖ ^ 2 ≤ ∑ _n ∈ S, (1 / X ^ 2) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_gt : X < (n : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hn).1
          have hle : ‖c n‖ ≤ 1 / X := (hc n hn).trans (one_div_le_one_div_of_le hX_pos hn_gt.le)
          simpa [one_div_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (S.card : ℝ) / X ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (4 * X) / X ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg X)
          have hcard : (S.card : ℝ) ≤ (⌊4 * X⌋₊ : ℝ) := by
            rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _
          exact hcard.trans (Nat.floor_le (by positivity))
      _ = 4 / X := by field_simp [hX_pos.ne']
  -- MV block bound on any `[u, u + X]`
  have hblock : ∀ u : ℝ, ∫ t in Set.Icc u (u + X), ‖F t‖ ^ 2 ≤ B_blk := fun u => by
    obtain ⟨θ, hθ, hmv⟩ := hmv_all N hN_ge1 a u (u + X) (by linarith)
    simp_rw [hF_eq]
    have hN_le : (N : ℝ) ≤ 4 * X := Nat.floor_le (by positivity)
    have hrew : (u + X - u) + θ * (2 * Real.pi * (N : ℝ)) ≤ (1 + 32 * C_mv) * X := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have h2piN : 2 * Real.pi * (N : ℝ) ≤ 32 * X := by nlinarith
      have hθ_le : θ ≤ C_mv := (abs_le.mp hθ).2
      have hmul : θ * (2 * Real.pi * (N : ℝ)) ≤ C_mv * (32 * X) := by
        calc θ * (2 * Real.pi * (N : ℝ)) ≤ C_mv * (2 * Real.pi * (N : ℝ)) := mul_le_mul_of_nonneg_right hθ_le (by positivity)
          _ ≤ C_mv * (32 * X) := mul_le_mul_of_nonneg_left h2piN hC_mv_pos.le
      linarith
    calc ∫ t in Set.Icc u (u + X), ‖Foundations.LibANTGL1.dirichletPoly N a t‖ ^ 2
        = ((u + X - u) + θ * (2 * Real.pi * (N : ℝ))) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hmv
      _ ≤ ((1 + 32 * C_mv) * X) * (4 / X) :=
          mul_le_mul hrew hl2_a (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = B_blk := by dsimp only [B_blk]; field_simp [hX_pos.ne']
  -- One-sided tail bound over `Set.Ici (K / σ)` via monotone exhaustion `[K/σ, K/σ + R * X]`
  have hF_bd : ∃ C_F : ℝ, 0 ≤ C_F ∧ ∀ t : ℝ, ‖F t‖ ≤ C_F := by
    refine ⟨∑ n ∈ S, ‖c n‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t => ?_⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hn).1; linarith
    have hunit : ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
        show (Real.log (n : ℝ) : ℂ) * (-(t : ℂ) * I) = ((-(Real.log (n : ℝ) * t) : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hunit, mul_one]
  obtain ⟨C_F, hCF_nn, hF_le⟩ := hF_bd
  let g : ℝ → ℝ := fun t => Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) * ‖F t‖ ^ 2
  have hg_cont : Continuous g := by
    have hF_cont : Continuous F := continuous_sum_finset _ fun n hn => Continuous.mul continuous_const <|
      Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)))
    exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2)).mul (hF_cont.norm.pow 2)
  have hg_int : Integrable g :=
    Integrable.mono' ((integrable_exp_neg_mul_sq (show 0 < σ ^ 2 / (2 * Real.pi) by positivity)).mul_const (C_F ^ 2))
      hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF_le t) 2) (Real.exp_pos _).le)
  have hexp_decay : ∀ k : ℕ, Real.exp (-(σ ^ 2 / (2 * Real.pi)) * (K / σ + (k : ℝ) * X) ^ 2) ≤
      Real.exp (-K ^ 2 / (2 * Real.pi)) * (2 / 3 : ℝ) ^ k := fun k => by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hstep : 1 / 2 ≤ σ ^ 2 * X ^ 2 / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h4 : 4 ≤ σ ^ 2 * X ^ 2 := by nlinarith
      nlinarith
    have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : k ≤ k * k := Nat.le_mul_self k
      rw [sq]; exact_mod_cast this
    have hexp_arg : -(σ ^ 2 / (2 * Real.pi)) * (K / σ + (k : ℝ) * X) ^ 2 ≤
        -K ^ 2 / (2 * Real.pi) + (-(1 / 2 : ℝ)) * (k : ℝ) := by
      have h1 : (K / σ + (k : ℝ) * X) ^ 2 ≥ (K / σ) ^ 2 + ((k : ℝ) * X) ^ 2 := by
        nlinarith [show 0 ≤ (K / σ) * ((k : ℝ) * X) by positivity]
      have h2 : (σ ^ 2 / (2 * Real.pi)) * ((K / σ) ^ 2 + ((k : ℝ) * X) ^ 2) =
          K ^ 2 / (2 * Real.pi) + (σ ^ 2 * X ^ 2 / (2 * Real.pi)) * (k : ℝ) ^ 2 := by
        field_simp [hσ.ne', Real.pi_ne_zero]
      have h3 : (1 / 2 : ℝ) * (k : ℝ) ≤ (σ ^ 2 * X ^ 2 / (2 * Real.pi)) * (k : ℝ) ^ 2 :=
        mul_le_mul hstep hk_le_sq (Nat.cast_nonneg k) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ σ ^ 2 / (2 * Real.pi) by positivity)
      have hneg : -(σ ^ 2 / (2 * Real.pi)) * (K / σ + (k : ℝ) * X) ^ 2 =
          -((σ ^ 2 / (2 * Real.pi)) * (K / σ + (k : ℝ) * X) ^ 2) := by ring
      have hneg2 : -K ^ 2 / (2 * Real.pi) = -(K ^ 2 / (2 * Real.pi)) := by ring
      linarith only [hneg, hneg2, h2, h3, h4]
    have hehalf : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    calc Real.exp (-(σ ^ 2 / (2 * Real.pi)) * (K / σ + (k : ℝ) * X) ^ 2)
        ≤ Real.exp (-K ^ 2 / (2 * Real.pi) + (-(1 / 2 : ℝ)) * (k : ℝ)) := Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (-K ^ 2 / (2 * Real.pi)) * (Real.exp (-(1 / 2 : ℝ))) ^ k := by
          rw [Real.exp_add, mul_comm (-(1 / 2 : ℝ)), Real.exp_nat_mul]
      _ ≤ Real.exp (-K ^ 2 / (2 * Real.pi)) * (2 / 3 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hehalf k) (Real.exp_pos _).le
  have hgeom23 : ∀ R : ℕ, ∑ k ∈ Finset.range R, (2 / 3 : ℝ) ^ k ≤ 3 := fun R => by
    have hex : ∀ m : ℕ, ∑ k ∈ Finset.range m, (2 / 3 : ℝ) ^ k = 3 * (1 - (2 / 3 : ℝ) ^ m) := fun m => by
      induction m with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hex R]; linarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ R by positivity]
  have hpos_tail : ∫ t in Set.Ici (K / σ), g t ≤ 3 * B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) := by
    have hfin : ∀ R : ℕ, ∫ t in Set.Icc (K / σ) (K / σ + (R : ℝ) * X), g t ≤ 3 * B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) := fun R => by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [show 0 ≤ (R : ℝ) * X by positivity])]
      have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := g) (a := fun k : ℕ => K / σ + (k : ℝ) * X) (n := R)
        (fun k _ => hg_cont.intervalIntegrable _ _)
      simp only [Nat.cast_zero, zero_mul, add_zero] at hsplit
      rw [← hsplit]
      have hper : ∀ k ∈ Finset.range R, ∫ t in (K / σ + (k : ℝ) * X)..(K / σ + ((k + 1 : ℕ) : ℝ) * X), g t ≤
          B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) * (2 / 3 : ℝ) ^ k := fun k _ => by
        have hstep_eq : K / σ + ((k + 1 : ℕ) : ℝ) * X = (K / σ + (k : ℝ) * X) + X := by push_cast; ring
        rw [hstep_eq, intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        have hle : ∫ t in Set.Icc (K / σ + (k : ℝ) * X) ((K / σ + (k : ℝ) * X) + X), g t ≤
            Real.exp (-(σ ^ 2 / (2 * Real.pi)) * (K / σ + (k : ℝ) * X) ^ 2) *
              ∫ t in Set.Icc (K / σ + (k : ℝ) * X) ((K / σ + (k : ℝ) * X) + X), ‖F t‖ ^ 2 := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on hg_cont.integrableOn_Icc ((continuous_const.mul ((continuous_sum_finset _ fun n hn => Continuous.mul continuous_const <|
              Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)))).norm.pow 2))).integrableOn_Icc
            measurableSet_Icc fun t ht => ?_
          dsimp only [g]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
          have hsq : (K / σ + (k : ℝ) * X) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht.1 2
          nlinarith [show 0 < σ ^ 2 / (2 * Real.pi) by positivity]
        calc _ ≤ Real.exp (-(σ ^ 2 / (2 * Real.pi)) * (K / σ + (k : ℝ) * X) ^ 2) * B_blk :=
              hle.trans (mul_le_mul_of_nonneg_left (hblock _) (Real.exp_pos _).le)
          _ ≤ (Real.exp (-K ^ 2 / (2 * Real.pi)) * (2 / 3 : ℝ) ^ k) * B_blk :=
              mul_le_mul_of_nonneg_right (hexp_decay k) hB_pos.le
          _ = _ := by ring
      calc ∑ k ∈ Finset.range R, ∫ t in (K / σ + (k : ℝ) * X)..(K / σ + ((k + 1 : ℕ) : ℝ) * X), g t
          ≤ ∑ k ∈ Finset.range R, (B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) * (2 / 3 : ℝ) ^ k) := Finset.sum_le_sum hper
        _ = B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) * ∑ k ∈ Finset.range R, (2 / 3 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) * 3 := mul_le_mul_of_nonneg_left (hgeom23 R) (by positivity)
        _ = 3 * B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) := by ring
    have htend : Filter.Tendsto (fun R : ℕ => ∫ t : ℝ, (Set.Icc (K / σ) (K / σ + (R : ℝ) * X)).indicator g t)
        Filter.atTop (nhds (∫ t : ℝ, (Set.Ici (K / σ)).indicator g t)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t => g t) ?_ hg_int ?_ ?_
      · intro R; exact hg_cont.aestronglyMeasurable.indicator measurableSet_Icc
      · intro R; refine Filter.Eventually.of_forall fun t => ?_
        have hg_nn : ∀ x, 0 ≤ g x := fun x => by dsimp only [g]; positivity
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun x _ => hg_nn x) _)]
        by_cases h : t ∈ Set.Icc (K / σ) (K / σ + (R : ℝ) * X) <;> simp [h, hg_nn t]
      · refine Filter.Eventually.of_forall fun t => ?_
        by_cases ht : K / σ ≤ t
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (⌈(t - K / σ) / X⌉₊ + 1)] with R hR
          have hle : t ≤ K / σ + (R : ℝ) * X := by
            have h1 : (t - K / σ) / X ≤ (R : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(t - K / σ) / X⌉₊ ≤ R))
            have := (div_le_iff₀ hX_pos).mp h1; linarith
          rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht, hle⟩), Set.indicator_of_mem ht]
        · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun R => ?_)
          dsimp only; rw [Set.indicator_of_notMem (fun h : t ∈ Set.Icc (K / σ) (K / σ + (R : ℝ) * X) => ht h.1), Set.indicator_of_notMem ht]
    have hlim := le_of_tendsto htend (Filter.Eventually.of_forall fun R => by
      rw [MeasureTheory.integral_indicator measurableSet_Icc]; exact hfin R)
    rwa [MeasureTheory.integral_indicator measurableSet_Ici] at hlim
  have hneg_tail : ∫ t in Set.Iic (-(K / σ)), g t ≤ 3 * B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) := by
    have hfin : ∀ R : ℕ, ∫ t in Set.Icc (-(K / σ) - (R : ℝ) * X) (-(K / σ)), g t ≤ 3 * B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) := fun R => by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [show 0 ≤ (R : ℝ) * X by positivity])]
      have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := g) (a := fun k : ℕ => -(K / σ) - ((R - k : ℕ) : ℝ) * X) (n := R)
        (fun k _ => hg_cont.intervalIntegrable _ _)
      simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero] at hsplit
      rw [← hsplit]
      have hper : ∀ k ∈ Finset.range R, ∫ t in (-(K / σ) - ((R - k : ℕ) : ℝ) * X)..(-(K / σ) - ((R - (k + 1) : ℕ) : ℝ) * X), g t ≤
          B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) * (2 / 3 : ℝ) ^ (R - 1 - k) := fun k hk => by
        have hkR : k < R := Finset.mem_range.mp hk
        set m := R - 1 - k
        have hstep_eq : -(K / σ) - ((R - (k + 1) : ℕ) : ℝ) * X = (-(K / σ) - ((R - k : ℕ) : ℝ) * X) + X := by
          have : R - k = (R - (k + 1)) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]; ring
        rw [hstep_eq, intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        have hm_eq : -(K / σ) - ((R - (k + 1) : ℕ) : ℝ) * X = -(K / σ + (m : ℝ) * X) := by
          have : R - (k + 1) = m := by omega
          rw [this]; ring
        have hle : ∫ t in Set.Icc (-(K / σ) - ((R - k : ℕ) : ℝ) * X) ((-(K / σ) - ((R - k : ℕ) : ℝ) * X) + X), g t ≤
            Real.exp (-(σ ^ 2 / (2 * Real.pi)) * (K / σ + (m : ℝ) * X) ^ 2) *
              ∫ t in Set.Icc (-(K / σ) - ((R - k : ℕ) : ℝ) * X) ((-(K / σ) - ((R - k : ℕ) : ℝ) * X) + X), ‖F t‖ ^ 2 := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on hg_cont.integrableOn_Icc ((continuous_const.mul ((continuous_sum_finset _ fun n hn => Continuous.mul continuous_const <|
              Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)))).norm.pow 2))).integrableOn_Icc
            measurableSet_Icc fun t ht => ?_
          dsimp only [g]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
          have ht_le : t ≤ -(K / σ + (m : ℝ) * X) := by linarith [ht.2, hstep_eq, hm_eq]
          have hsq : (K / σ + (m : ℝ) * X) ^ 2 ≤ t ^ 2 := by nlinarith [show 0 ≤ K / σ + (m : ℝ) * X by positivity]
          nlinarith [show 0 < σ ^ 2 / (2 * Real.pi) by positivity]
        calc _ ≤ Real.exp (-(σ ^ 2 / (2 * Real.pi)) * (K / σ + (m : ℝ) * X) ^ 2) * B_blk :=
              hle.trans (mul_le_mul_of_nonneg_left (hblock _) (Real.exp_pos _).le)
          _ ≤ (Real.exp (-K ^ 2 / (2 * Real.pi)) * (2 / 3 : ℝ) ^ m) * B_blk :=
              mul_le_mul_of_nonneg_right (hexp_decay m) hB_pos.le
          _ = _ := by ring
      have hrev : ∑ k ∈ Finset.range R, (2 / 3 : ℝ) ^ (R - 1 - k) = ∑ m ∈ Finset.range R, (2 / 3 : ℝ) ^ m := by
        refine Finset.sum_nbij (fun k => R - 1 - k) (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
          (fun k₁ h1 k₂ h2 heq => by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; dsimp only at heq; omega)
          (fun m hm => ⟨R - 1 - m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega), by dsimp only; have := Finset.mem_range.mp hm; omega⟩)
          (fun _ _ => rfl)
      calc _ ≤ ∑ k ∈ Finset.range R, (B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) * (2 / 3 : ℝ) ^ (R - 1 - k)) := Finset.sum_le_sum hper
        _ = B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) * ∑ k ∈ Finset.range R, (2 / 3 : ℝ) ^ (R - 1 - k) := (Finset.mul_sum _ _ _).symm
        _ = B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) * ∑ m ∈ Finset.range R, (2 / 3 : ℝ) ^ m := by rw [hrev]
        _ ≤ B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) * 3 := mul_le_mul_of_nonneg_left (hgeom23 R) (by positivity)
        _ = 3 * B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) := by ring
    have htend : Filter.Tendsto (fun R : ℕ => ∫ t : ℝ, (Set.Icc (-(K / σ) - (R : ℝ) * X) (-(K / σ))).indicator g t)
        Filter.atTop (nhds (∫ t : ℝ, (Set.Iic (-(K / σ))).indicator g t)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t => g t) ?_ hg_int ?_ ?_
      · intro R; exact hg_cont.aestronglyMeasurable.indicator measurableSet_Icc
      · intro R; refine Filter.Eventually.of_forall fun t => ?_
        have hg_nn : ∀ x, 0 ≤ g x := fun x => by dsimp only [g]; positivity
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun x _ => hg_nn x) _)]
        by_cases h : t ∈ Set.Icc (-(K / σ) - (R : ℝ) * X) (-(K / σ)) <;> simp [h, hg_nn t]
      · refine Filter.Eventually.of_forall fun t => ?_
        by_cases ht : t ≤ -(K / σ)
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (⌈(-(K / σ) - t) / X⌉₊ + 1)] with R hR
          have hle : -(K / σ) - (R : ℝ) * X ≤ t := by
            have h1 : (-(K / σ) - t) / X ≤ (R : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(-(K / σ) - t) / X⌉₊ ≤ R))
            have := (div_le_iff₀ hX_pos).mp h1; linarith
          rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hle, ht⟩), Set.indicator_of_mem ht]
        · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun R => ?_)
          dsimp only; rw [Set.indicator_of_notMem (fun h : t ∈ Set.Icc (-(K / σ) - (R : ℝ) * X) (-(K / σ)) => ht h.2), Set.indicator_of_notMem ht]
    have hlim := le_of_tendsto htend (Filter.Eventually.of_forall fun R => by
      rw [MeasureTheory.integral_indicator measurableSet_Icc]; exact hfin R)
    rwa [MeasureTheory.integral_indicator measurableSet_Iic] at hlim
  have hcov : {t : ℝ | K / σ < |t|} ⊆ Set.Iic (-(K / σ)) ∪ Set.Ici (K / σ) := by
    intro t ht; simp only [Set.mem_ofPred_eq, lt_abs] at ht
    rcases ht with hgt | hlt
    · exact Or.inr hgt.le
    · exact Or.inl (by simp only [Set.mem_Iic]; linarith)
  have hmono := setIntegral_mono_set hg_int.integrableOn
    (MeasureTheory.ae_of_all _ fun _ => by dsimp only [g]; positivity) (MeasureTheory.ae_of_all _ hcov)
  have hdisj : Disjoint (Set.Iic (-(K / σ))) (Set.Ici (K / σ)) :=
    Set.disjoint_left.mpr fun t h1 h2 => by
      simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2
      have hpos : 0 < K / σ := by positivity
      linarith
  have hunion := setIntegral_union hdisj measurableSet_Ici hg_int.integrableOn hg_int.integrableOn
  calc ∫ t in {t : ℝ | K / σ < |t|}, g t
      ≤ (∫ t in Set.Iic (-(K / σ)), g t) + ∫ t in Set.Ici (K / σ), g t := by rw [← hunion]; exact hmono
    _ ≤ 3 * B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) + 3 * B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) := add_le_add hneg_tail hpos_tail
    _ = 6 * B_blk * Real.exp (-K ^ 2 / (2 * Real.pi)) := by ring

/-- Non-vacuity witness for `T3D_MR_ParsevalPart2`. -/
example : |(2 : ℝ) - 1| / 2 ≤ |Real.log 2 - Real.log 1| :=
  abs_sub_div_le_abs_log_sub (by norm_num) (by norm_num) le_rfl (by norm_num)

end HardGapBarrier1.ShellLowerBound
