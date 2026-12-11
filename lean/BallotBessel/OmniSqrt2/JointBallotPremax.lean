/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.JointBallotPairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Pre-Maximum Piece 2 & Piece 3 Summation Bounds

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
summation of `JointBallotPairs.{premax_low_sb_pair_le_half, premax_low_sb_pair_gt_half}` over
`(b, a, s)` for large `kStar > k_small`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma log_le_rpow_quarter {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)).trans (by linarith)
  rw [Real.log_rpow hx_pos] at h1; linarith

lemma large_K_numeric_bounds {K : ℕ} (hK : 10 ^ 7 ≤ K) :
    let K_r : ℝ := (K : ℝ)
    let s_cut : ℕ := ⌊10 * Real.log (K_r + 2)⌋₊ + 1
    let k_small : ℕ := 800 * ⌊Real.log (K_r + 2)⌋₊ + 1
    (s_cut : ℝ) ≤ Real.sqrt (2 * K_r) / 5 ∧
    16 * Real.log K_r * (s_cut : ℝ) ≤ K_r ∧
    (k_small : ℝ) ≤ K_r / 2 ∧
    (K_r + 2) ^ 2 * Real.exp (-(K_r / (2 * (k_small : ℝ)))) ≤ 1 ∧
    4 * s_cut ≤ k_small / 10 := by
  intro K_r s_cut k_small
  have hKr : (10 ^ 7 : ℝ) ≤ K_r := by dsimp only [K_r]; exact_mod_cast hK
  have hK_pos : 0 < K_r := by linarith
  have hq4_ge : (56 : ℝ) ≤ K_r ^ (1 / 4 : ℝ) := by
    have h4 : (56 : ℝ) ^ (4 : ℕ) ≤ K_r := by norm_num; linarith
    have h := Real.rpow_le_rpow (by positivity) h4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast (56 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hsq_q4 : (K_r ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt K_r := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hK_pos.le, Real.sqrt_eq_rpow]; congr 1; norm_num
  have hq4_4 : (K_r ^ (1 / 4 : ℝ)) ^ 4 = K_r := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hK_pos.le]; norm_num
  have hlog_ge16 : 16 ≤ Real.log (K_r + 2) := by
    have he1 : Real.exp 1 ≤ 2.7183 := by linarith [Real.exp_one_lt_d9]
    have h16 : Real.exp 16 ≤ K_r + 2 := by
      calc Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.7183 : ℝ) ^ 16 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 16
        _ ≤ K_r + 2 := by linarith
    rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) h16
  have hlog_tight : Real.log (K_r + 2) ≤ (1 / 2 : ℝ) * K_r ^ (1 / 4 : ℝ) := by
    set ten7 : ℝ := (10 : ℝ) ^ 7
    have h1 : Real.log ((K_r + 2) / ten7) ≤ 4 * ((K_r + 2) / ten7) ^ (1 / 4 : ℝ) :=
      log_le_rpow_quarter (by rw [one_le_div (by positivity)]; dsimp only [ten7]; linarith)
    have h2 : Real.log (K_r + 2) = Real.log ((K_r + 2) / ten7) + Real.log ten7 := by
      rw [Real.log_div (by positivity) (by positivity)]; ring
    have hlog107 : Real.log ten7 ≤ 17 := by
      have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h17 : ten7 ≤ Real.exp 17 := by
        calc ten7 ≤ (2.718 : ℝ) ^ 17 := by dsimp only [ten7]; norm_num
          _ ≤ (Real.exp 1) ^ 17 := pow_le_pow_left₀ (by norm_num) he1 17
          _ = Real.exp 17 := by rw [← Real.exp_nat_mul]; norm_num
      rw [← Real.log_exp 17]; exact Real.log_le_log (by positivity) h17
    have hdiv4 : ((K_r + 2) / ten7) ^ (1 / 4 : ℝ) ≤ K_r ^ (1 / 4 : ℝ) / 25 := by
      have hle : (K_r + 2) / ten7 ≤ K_r / (25 : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; dsimp only [ten7]; linarith
      calc ((K_r + 2) / ten7) ^ (1 / 4 : ℝ)
          ≤ (K_r / (25 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = K_r ^ (1 / 4 : ℝ) / ((25 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := Real.div_rpow hK_pos.le (by positivity) _
        _ = K_r ^ (1 / 4 : ℝ) / 25 := by
            rw [← Real.rpow_natCast (25 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
    calc Real.log (K_r + 2)
        = Real.log ((K_r + 2) / ten7) + Real.log ten7 := h2
      _ ≤ 4 * ((K_r + 2) / ten7) ^ (1 / 4 : ℝ) + 17 := add_le_add h1 hlog107
      _ ≤ 4 * (K_r ^ (1 / 4 : ℝ) / 25) + 17 := by linarith [hdiv4]
      _ ≤ (1 / 2 : ℝ) * K_r ^ (1 / 4 : ℝ) := by linarith [hq4_ge]
  have hscut_le : (s_cut : ℝ) ≤ 10 * Real.log (K_r + 2) + 1 := by
    dsimp only [s_cut]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 10 * Real.log (K_r + 2))]
  have hfl_le : (⌊Real.log (K_r + 2)⌋₊ : ℝ) ≤ Real.log (K_r + 2) := Nat.floor_le (by linarith)
  have hks_le : (k_small : ℝ) ≤ 401 * K_r ^ (1 / 4 : ℝ) := by dsimp only [k_small]; push_cast; linarith
  have hlogK_le : Real.log K_r ≤ (1 / 2 : ℝ) * K_r ^ (1 / 4 : ℝ) :=
    (Real.log_le_log hK_pos (by linarith)).trans hlog_tight
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h5 : 5 * (s_cut : ℝ) ≤ (K_r ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
    rw [hsq_q4] at h5
    have hrt : Real.sqrt K_r ≤ Real.sqrt (2 * K_r) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · have hscut_q : (s_cut : ℝ) ≤ 6 * K_r ^ (1 / 4 : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log K_r := Real.log_nonneg (by linarith)
    have hmul : 16 * Real.log K_r * (s_cut : ℝ) ≤ 48 * (K_r ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
    nlinarith [hq4_4, sq_nonneg ((K_r ^ (1 / 4 : ℝ)) ^ 2)]
  · have h2 : (3136 : ℝ) ≤ (K_r ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
    have h3 : (802 : ℝ) * K_r ^ (1 / 4 : ℝ) ≤ (K_r ^ (1 / 4 : ℝ)) ^ 4 := by nlinarith
    linarith [hq4_4]
  · have hrat : 2 * Real.log (K_r + 2) ≤ K_r / (2 * (k_small : ℝ)) := by
      have hks_pos : (0 : ℝ) < (k_small : ℝ) := by dsimp only [k_small]; positivity
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * Real.log (K_r + 2) * (2 * (k_small : ℝ)) ≤ 802 * (K_r ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
      have h2 : (3136 : ℝ) ≤ (K_r ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
      nlinarith [hq4_4]
    have hK2_eq : (K_r + 2) ^ 2 = Real.exp (2 * Real.log (K_r + 2)) := by
      rw [show (2 : ℝ) * Real.log (K_r + 2) = ((2 : ℕ) : ℝ) * Real.log (K_r + 2) by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity)]
    rw [hK2_eq, ← Real.exp_add, Real.exp_le_one_iff]; linarith
  · have hfl_ge : 16 ≤ ⌊Real.log (K_r + 2)⌋₊ := Nat.le_floor hlog_ge16
    have h10fl : ⌊10 * Real.log (K_r + 2)⌋₊ ≤ 10 * (⌊Real.log (K_r + 2)⌋₊ + 1) := by
      have hlt : Real.log (K_r + 2) < (⌊Real.log (K_r + 2)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : 10 * Real.log (K_r + 2) ≤ ((10 * (⌊Real.log (K_r + 2)⌋₊ + 1) : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.floor_le_of_le hle
    dsimp only [s_cut, k_small]; omega

lemma exp_neg_le_inv_of_pos {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 1 / u := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ hu (by linarith [Real.add_one_le_exp u])

lemma premax_piece2_le_half_sum {K kStar s_cut : ℕ} (hk2 : 2 ≤ kStar) (hkK : kStar ≤ K)
    (h4scut_le : 4 * s_cut ≤ kStar / 10) {y : ℝ}
    (hy_lo : Real.sqrt (2 * (K : ℝ)) ≤ y) (hy_hi : y ≤ 2 * Real.sqrt ((K : ℝ) * Real.log (K : ℝ)))
    (h16log_scut : 16 * Real.log (K : ℝ) * (s_cut : ℝ) ≤ (K : ℝ)) (hK_ge4 : 4 ≤ K) :
    let G : Set (Fin kStar → ℝ) := {w | (∀ m ∈ Finset.Icc 1 kStar, 0 < walkSum w m) ∧ walkSum w kStar ∈ Ico y (y + 1)}
    ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
      ∫⁻ w, (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
        (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w ∂(stdWalkMeasure kStar) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 62 *
        ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ))) := by
  intro G
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (kStar : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hy_lo
  have hrtK_le_y : Real.sqrt (K : ℝ) ≤ y := (Real.sqrt_le_sqrt (by linarith)).trans hy_lo
  have hrtk_le_y : Real.sqrt (kStar : ℝ) ≤ y := (Real.sqrt_le_sqrt (by exact_mod_cast hkK)).trans hrtK_le_y
  have hK4_r : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge4
  have hterm_b : ∀ b ∈ Finset.range (kStar / 2 + 1), ∀ a ∈ Finset.range (b + 1), ∀ s ∈ Finset.range s_cut,
      ∫⁻ w, (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
        (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w ∂(stdWalkMeasure kStar) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 43 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
        ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
        (36 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)))) := by
    intro b hb a ha s hs
    have hb_h : b ≤ kStar / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hab : a ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hs_lt : s < s_cut := Finset.mem_range.mp hs
    have hpair := premax_low_sb_pair_le_half (s := s) hk2 hab hb_h hy_pos.le
    dsimp only at hpair
    have hset_eq : (G ∩ {w : Fin kStar → ℝ | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}) =
        {z : Fin kStar → ℝ | (∀ m ∈ Finset.Icc 1 kStar, 0 < walkSum z m) ∧
          walkSum z kStar ∈ Ico y (y + 1) ∧ walkSum z b ∈ Ico (s : ℝ) ((s : ℝ) + 1)} := by
      ext z; simp [G, and_assoc]
    rw [hset_eq]
    refine hpair.trans (ENNReal.ofReal_le_ofReal ?_)
    set m_s : ℕ := 4 * (s + 1)
    have hms_le : m_s ≤ kStar / 10 := le_trans (by dsimp only [m_s]; omega) h4scut_le
    have hms_r : (m_s : ℝ) ≤ (kStar : ℝ) / 10 := by
      have : 10 * m_s ≤ kStar := by omega
      have h' : (10 : ℝ) * (m_s : ℝ) ≤ (kStar : ℝ) := by exact_mod_cast this
      linarith
    have hkm_le : ((kStar + m_s : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * (kStar : ℝ) := by push_cast; linarith
    have hnum_le : ((y + 2) + Real.sqrt ((kStar + m_s : ℕ) : ℝ)) ≤ 4 * y := by
      have hrt : Real.sqrt ((kStar + m_s : ℕ) : ℝ) ≤ 2 * Real.sqrt (kStar : ℝ) := by
        calc Real.sqrt ((kStar + m_s : ℕ) : ℝ) ≤ Real.sqrt (4 * (kStar : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt 4 * Real.sqrt (kStar : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (kStar : ℝ) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hy2 : (2 : ℝ) ≤ y := by linarith [show (2 : ℝ) ≤ Real.sqrt (K : ℝ) by rw [Real.le_sqrt (by norm_num) hK_pos.le]; linarith]
      linarith
    have hk32 : (kStar : ℝ) ^ (3 / 2 : ℝ) = (kStar : ℝ) * Real.sqrt (kStar : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num)]; norm_num
    have hcore : (((y + 2) + Real.sqrt ((kStar + m_s : ℕ) : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
          Real.exp (-y ^ 2 / ((kStar + m_s : ℕ) : ℝ)) ≤
        36 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)) := by
      by_cases hkh : (kStar : ℝ) ≤ (K : ℝ) / 2
      · have hexp_s : Real.exp (-y ^ 2 / ((kStar + m_s : ℕ) : ℝ)) ≤
            Real.exp (-y ^ 2 / (3 * (kStar : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have h1 : (10 / 11 : ℝ) * (y ^ 2 / (kStar : ℝ)) ≤ y ^ 2 / ((kStar + m_s : ℕ) : ℝ) := by
            rw [show (10 / 11 : ℝ) * (y ^ 2 / (kStar : ℝ)) = y ^ 2 / ((11 / 10 : ℝ) * (kStar : ℝ)) by ring]
            exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) hkm_le
          have h2 : y ^ 2 / (K : ℝ) ≤ y ^ 2 / (2 * (kStar : ℝ)) :=
            div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
          have h3 : (1 / 2 : ℝ) * (y ^ 2 / (kStar : ℝ)) + (1 / 3 : ℝ) * (y ^ 2 / (kStar : ℝ)) ≤
              (10 / 11 : ℝ) * (y ^ 2 / (kStar : ℝ)) := by nlinarith [div_nonneg (sq_nonneg y) hk_pos.le]
          have h4 : y ^ 2 / (2 * (kStar : ℝ)) = (1 / 2 : ℝ) * (y ^ 2 / (kStar : ℝ)) := by ring
          have h5 : y ^ 2 / (3 * (kStar : ℝ)) = (1 / 3 : ℝ) * (y ^ 2 / (kStar : ℝ)) := by ring
          simp_rw [neg_div]; linarith
        have hinv3 : Real.exp (-y ^ 2 / (3 * (kStar : ℝ))) ≤ 3 * (kStar : ℝ) / y ^ 2 := by
          rw [show -y ^ 2 / (3 * (kStar : ℝ)) = -(y ^ 2 / (3 * (kStar : ℝ))) by ring]
          exact (exp_neg_le_inv_of_pos (by positivity)).trans (by rw [one_div_div])
        have hprod : (4 * y / ((kStar : ℝ) ^ (3 / 2 : ℝ))) * (3 * (kStar : ℝ) / y ^ 2) =
            12 * (1 / (y * Real.sqrt (kStar : ℝ))) := by
          rw [hk32]; field_simp [hk_pos.ne', hy_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']; ring
        calc (((y + 2) + Real.sqrt ((kStar + m_s : ℕ) : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
                Real.exp (-y ^ 2 / ((kStar + m_s : ℕ) : ℝ))
            ≤ (4 * y / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
                (Real.exp (-y ^ 2 / (3 * (kStar : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ))) :=
              mul_le_mul (div_le_div_of_nonneg_right hnum_le (by positivity)) hexp_s (Real.exp_pos _).le (by positivity)
          _ ≤ (4 * y / ((kStar : ℝ) ^ (3 / 2 : ℝ))) * ((3 * (kStar : ℝ) / y ^ 2) * Real.exp (-y ^ 2 / (K : ℝ))) := by
              gcongr
          _ = 12 * (1 / (y * Real.sqrt (kStar : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)) := by rw [← mul_assoc, hprod]
          _ ≤ 36 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              have hnn1 : 0 ≤ 1 / (y * Real.sqrt (kStar : ℝ)) := by positivity
              have hnn2 : 0 ≤ y / ((K : ℝ) ^ (3 / 2 : ℝ)) := by positivity
              nlinarith
      · push Not at hkh
        have hexp_K : Real.exp (-y ^ 2 / ((kStar + m_s : ℕ) : ℝ)) ≤ 3 * Real.exp (-y ^ 2 / (K : ℝ)) := by
          have hms_sc : (m_s : ℝ) ≤ 4 * (s_cut : ℝ) := by dsimp only [m_s]; exact_mod_cast (by omega : 4 * (s + 1) ≤ 4 * s_cut)
          have hdiff : y ^ 2 / (K : ℝ) - y ^ 2 / ((kStar + m_s : ℕ) : ℝ) ≤ 1 := by
            have hkm_K : ((kStar + m_s : ℕ) : ℝ) ≤ (K : ℝ) + 4 * (s_cut : ℝ) := by
              have hk_le : (kStar : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
              rw [Nat.cast_add]; linarith [hms_sc, hk_le]
            have h1 : y ^ 2 / ((K : ℝ) + 4 * (s_cut : ℝ)) ≤ y ^ 2 / ((kStar + m_s : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) hkm_K
            have h2 : y ^ 2 / (K : ℝ) - y ^ 2 / ((K : ℝ) + 4 * (s_cut : ℝ)) =
                y ^ 2 * (4 * (s_cut : ℝ)) / ((K : ℝ) * ((K : ℝ) + 4 * (s_cut : ℝ))) := by
              field_simp [hK_pos.ne', (show (0 : ℝ) < (K : ℝ) + 4 * (s_cut : ℝ) by positivity).ne']; ring
            have hy2_hi : y ^ 2 ≤ 4 * (K : ℝ) * Real.log (K : ℝ) := by
              have h := pow_le_pow_left₀ hy_pos.le hy_hi 2
              rw [mul_pow, Real.sq_sqrt (mul_nonneg hK_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))))] at h
              linarith
            have h3 : y ^ 2 * (4 * (s_cut : ℝ)) / ((K : ℝ) * ((K : ℝ) + 4 * (s_cut : ℝ))) ≤ 1 := by
              rw [div_le_one (by positivity)]
              have h4 : y ^ 2 * (4 * (s_cut : ℝ)) ≤ (4 * (K : ℝ) * Real.log (K : ℝ)) * (4 * (s_cut : ℝ)) :=
                mul_le_mul_of_nonneg_right hy2_hi (by positivity)
              have h5 : (4 * (K : ℝ) * Real.log (K : ℝ)) * (4 * (s_cut : ℝ)) = (K : ℝ) * (16 * Real.log (K : ℝ) * (s_cut : ℝ)) := by ring
              have h6 : (K : ℝ) * (16 * Real.log (K : ℝ) * (s_cut : ℝ)) ≤ (K : ℝ) * (K : ℝ) :=
                mul_le_mul_of_nonneg_left h16log_scut hK_pos.le
              nlinarith [show (0 : ℝ) ≤ (K : ℝ) * (4 * (s_cut : ℝ)) by positivity]
            linarith
          have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          calc Real.exp (-y ^ 2 / ((kStar + m_s : ℕ) : ℝ))
              ≤ Real.exp (1 + (-y ^ 2 / (K : ℝ))) := Real.exp_le_exp.mpr (by simp_rw [neg_div]; linarith)
            _ = Real.exp 1 * Real.exp (-y ^ 2 / (K : ℝ)) := Real.exp_add _ _
            _ ≤ 3 * Real.exp (-y ^ 2 / (K : ℝ)) := mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
        have hpow_K : (K : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * (kStar : ℝ) ^ (3 / 2 : ℝ) := by
          calc (K : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (kStar : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
            _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (kStar : ℝ) ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hk_pos.le
            _ ≤ 3 * (kStar : ℝ) ^ (3 / 2 : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
                nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
        have hfrac_K : 4 * y / ((kStar : ℝ) ^ (3 / 2 : ℝ)) ≤ 12 * (y / ((K : ℝ) ^ (3 / 2 : ℝ))) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc (((y + 2) + Real.sqrt ((kStar + m_s : ℕ) : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
                Real.exp (-y ^ 2 / ((kStar + m_s : ℕ) : ℝ))
            ≤ (12 * (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * (3 * Real.exp (-y ^ 2 / (K : ℝ))) :=
              mul_le_mul ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans hfrac_K) hexp_K (Real.exp_pos _).le (by positivity)
          _ = 36 * (y / ((K : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)) := by ring
          _ ≤ 36 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)) := by
              gcongr; linarith [show 0 ≤ 1 / (y * Real.sqrt (kStar : ℝ)) by positivity]
    calc (2 : ℝ) ^ 43 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) *
            (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (((y + 2) + Real.sqrt ((kStar + m_s : ℕ) : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
            Real.exp (-y ^ 2 / ((kStar + m_s : ℕ) : ℝ))
        = ((2 : ℝ) ^ 43 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) *
            (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
            ((((y + 2) + Real.sqrt ((kStar + m_s : ℕ) : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
              Real.exp (-y ^ 2 / ((kStar + m_s : ℕ) : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcore (by positivity)
  refine (Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun s hs =>
    hterm_b b hb a ha s hs).trans ?_
  have h1 : ∀ b ∈ Finset.range (kStar / 2 + 1), ∀ a ∈ Finset.range (b + 1),
      ∑ s ∈ Finset.range s_cut,
        ENNReal.ofReal ((2 : ℝ) ^ 43 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
          ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (36 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)))) =
      ENNReal.ofReal (∑ s ∈ Finset.range s_cut,
        (2 : ℝ) ^ 43 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
          ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (36 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)))) :=
    fun _ _ _ _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
  rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => h1 b hb a ha,
    Finset.sum_congr rfl fun b _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity]
  apply ENNReal.ofReal_le_ofReal
  set W : ℝ := 36 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ))
  have hsum_ab : ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1),
        (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 9 := by
    calc ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1),
            (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹
        ≤ (∑ a ∈ Finset.range (kStar / 2 + 1), (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
            (∑ d ∈ Finset.range (kStar / 2 + 1), (((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          rw [Finset.sum_mul]
          have hsw : ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1),
                (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ =
              ∑ a ∈ Finset.range (kStar / 2 + 1), ∑ b ∈ Finset.Ico a (kStar / 2 + 1),
                (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            have hl : ∀ b ∈ Finset.range (kStar / 2 + 1),
                ∑ a ∈ Finset.range (b + 1), (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ =
                ∑ a ∈ Finset.range (kStar / 2 + 1), if a ≤ b then (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ else 0 := fun b hb => by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
              ext a; simp only [Finset.mem_filter, Finset.mem_range]; have := Finset.mem_range.mp hb; omega
            rw [Finset.sum_congr rfl hl, Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hsw]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hbij : ∑ b ∈ Finset.Ico a (kStar / 2 + 1), (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ =
              ∑ d ∈ Finset.range (kStar / 2 + 1 - a), (((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
            Finset.sum_bij (fun b _ => b - a) (fun b hb => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hb; omega))
              (fun b₁ hb₁ b₂ hb₂ heq => by have := Finset.mem_Ico.mp hb₁; have := Finset.mem_Ico.mp hb₂; omega)
              (fun d hd => ⟨a + d, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hd; omega⟩, by omega⟩)
              (fun _ _ => rfl)
          rw [hbij]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) fun _ _ _ => by positivity
      _ ≤ 3 * 3 := mul_le_mul (sum_inv_three_halves_le _) (sum_inv_three_halves_le _)
          (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
      _ = 9 := by norm_num
  have hreord : ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
        (2 : ℝ) ^ 43 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) *
          (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * W ≤
      (2 : ℝ) ^ 43 * W * 400 * 9 := by
    have h1 : ∀ b ∈ Finset.range (kStar / 2 + 1), ∀ a ∈ Finset.range (b + 1),
        ∑ s ∈ Finset.range s_cut, (2 : ℝ) ^ 43 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
          ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * W ≤
        ((2 : ℝ) ^ 43 * W * 400) * ((((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := fun b _ a _ => by
      have heq : ∑ s ∈ Finset.range s_cut, (2 : ℝ) ^ 43 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
          ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * W =
          ((2 : ℝ) ^ 43 * W * ((((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)) *
          ∑ s ∈ Finset.range s_cut, Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [heq]
      calc ((2 : ℝ) ^ 43 * W * ((((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)) * _
          ≤ ((2 : ℝ) ^ 43 * W * ((((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)) * 400 :=
            mul_le_mul_of_nonneg_left (sum_exp_neg_three_quarter_poly_le s_cut) (by positivity)
        _ = _ := by ring
    calc ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1), _
        ≤ ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1),
            ((2 : ℝ) ^ 43 * W * 400) * ((((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun a ha => h1 b hb a ha
      _ = ((2 : ℝ) ^ 43 * W * 400) * ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1),
            (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          simp_rw [← Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ 43 * W * 400) * 9 := mul_le_mul_of_nonneg_left hsum_ab (by positivity)
      _ = _ := by ring
  refine hreord.trans ?_
  dsimp only [W]
  have hc : (2 : ℝ) ^ 43 * 36 * 400 * 9 ≤ (2 : ℝ) ^ 62 := by norm_num
  have hnn : 0 ≤ ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)) := by positivity
  calc (2 : ℝ) ^ 43 * (36 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ))) * 400 * 9
      = ((2 : ℝ) ^ 43 * 36 * 400 * 9) * (((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ))) := by ring
    _ ≤ (2 : ℝ) ^ 62 * _ := mul_le_mul_of_nonneg_right hc hnn
    _ = _ := by ring

lemma premax_piece3_gt_half_sum {K kStar s_cut : ℕ} (hk2 : 2 ≤ kStar) (hkK : kStar ≤ K)
    {y : ℝ} (hy_lo : Real.sqrt (2 * (K : ℝ)) ≤ y) (hscut_y : (s_cut : ℝ) ≤ Real.sqrt (2 * (K : ℝ)) / 5) :
    let G : Set (Fin kStar → ℝ) := {w | (∀ m ∈ Finset.Icc 1 kStar, 0 < walkSum w m) ∧ walkSum w kStar ∈ Ico y (y + 1)}
    ∑ b ∈ Finset.Ioo (kStar / 2) kStar, ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
      ∫⁻ w, (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
        (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w ∂(stdWalkMeasure kStar) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 56 *
        ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ))) := by
  intro G
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (kStar : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hy_lo
  have hrtK_le_y : Real.sqrt (K : ℝ) ≤ y := (Real.sqrt_le_sqrt (by linarith)).trans hy_lo
  have hrtk_le_y : Real.sqrt (kStar : ℝ) ≤ y := (Real.sqrt_le_sqrt (by exact_mod_cast hkK)).trans hrtK_le_y
  have hterm_b : ∀ b ∈ Finset.Ioo (kStar / 2) kStar, ∀ a ∈ Finset.range (b + 1), ∀ s ∈ Finset.range s_cut,
      ∫⁻ w, (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
        (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w ∂(stdWalkMeasure kStar) ≤
      ENNReal.ofReal (38000000 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) *
        (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
        (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) := by
    intro b hb a ha s hs
    have hb' := Finset.mem_Ioo.mp hb
    have hab : a ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hs_le : (s : ℝ) + 1 ≤ y / 5 := by
      have : (s : ℝ) + 1 ≤ (s_cut : ℝ) := by exact_mod_cast (Finset.mem_range.mp hs)
      linarith
    have hpair := premax_low_sb_pair_gt_half hab hb'.1 hb'.2 hy_pos.le hs_le
    have hset_eq : (G ∩ {w : Fin kStar → ℝ | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}) =
        {z : Fin kStar → ℝ | (∀ m ∈ Finset.Icc 1 kStar, 0 < walkSum z m) ∧
          walkSum z kStar ∈ Ico y (y + 1) ∧ walkSum z b ∈ Ico (s : ℝ) ((s : ℝ) + 1)} := by
      ext z; simp [G, and_assoc]
    rw [hset_eq]
    refine hpair.trans (ENNReal.ofReal_le_ofReal ?_)
    have he_s : Real.exp (-(s : ℝ)) ≤ Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) := by
      have h1 : Real.exp (-(s : ℝ)) ≤ Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) s])
      have h2 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) s]) (by norm_num)
      exact h1.trans (le_mul_of_one_le_right (Real.exp_pos _).le h2)
    have hnn : 0 ≤ 38000000 * ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
        (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) *
        Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) := by positivity
    calc 38000000 * Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) *
            Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))
        = Real.exp (-(s : ℝ)) * (38000000 * ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) *
            Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) := by ring
      _ ≤ (Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ)) * _ := mul_le_mul_of_nonneg_right he_s hnn
      _ = _ := by ring
  refine (Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun s hs =>
    hterm_b b hb a ha s hs).trans ?_
  have h1 : ∀ b ∈ Finset.Ioo (kStar / 2) kStar, ∀ a ∈ Finset.range (b + 1),
      ∑ s ∈ Finset.range s_cut,
        ENNReal.ofReal (38000000 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) *
          (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) =
      ENNReal.ofReal (∑ s ∈ Finset.range s_cut,
        38000000 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) *
          (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) :=
    fun _ _ _ _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
  rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => h1 b hb a ha,
    Finset.sum_congr rfl fun b _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity]
  apply ENNReal.ofReal_le_ofReal
  -- Sum over `s < s_cut` (≤ 400), over `a ≤ b` via `convolution_three_halves_le` (≤ 18 / (b+1)^{3/2} ≤ 54 / kStar^{3/2}), over `b` via `sum_inv_sqrt_Icc_le` (≤ 2 √kStar)
  have hconv_b : ∀ b ∈ Finset.Ioo (kStar / 2) kStar,
      ∑ a ∈ Finset.range (b + 1), (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
        54 / ((kStar : ℝ) ^ (3 / 2 : ℝ)) := fun b hb => by
    have hb' := Finset.mem_Ioo.mp hb
    have h1 := convolution_three_halves_le b
    have hk_le_2b : (kStar : ℝ) ≤ 2 * ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : kStar ≤ 2 * (b + 1))
    have hpow : (kStar : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * ((b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
      calc (kStar : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * ((b + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hk_le_2b (by norm_num)
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) * ((b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 3 * ((b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
            nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
    have h2 : 18 / (((b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤ 54 / ((kStar : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact h1.trans h2
  have hsum_b_inv : ∑ b ∈ Finset.Ioo (kStar / 2) kStar, (1 : ℝ) / Real.sqrt ((kStar - b : ℕ) : ℝ) ≤ 2 * Real.sqrt (kStar : ℝ) := by
    have hbij : ∑ b ∈ Finset.Ioo (kStar / 2) kStar, (1 : ℝ) / Real.sqrt ((kStar - b : ℕ) : ℝ) =
        ∑ n ∈ Finset.Icc 1 (kStar - (kStar / 2 + 1)), (1 : ℝ) / Real.sqrt (n : ℝ) :=
      Finset.sum_bij (fun b _ => kStar - b)
        (fun b hb => Finset.mem_Icc.mpr (by have := Finset.mem_Ioo.mp hb; omega))
        (fun b₁ hb₁ b₂ hb₂ heq => by have := Finset.mem_Ioo.mp hb₁; have := Finset.mem_Ioo.mp hb₂; omega)
        (fun n hn => ⟨kStar - n, Finset.mem_Ioo.mpr (by have := Finset.mem_Icc.mp hn; omega),
          by have := Finset.mem_Icc.mp hn; omega⟩)
        (fun _ _ => rfl)
    rw [hbij]
    exact (sum_inv_sqrt_Icc_le _).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le kStar _)) (by norm_num))
  have hsum_step : ∑ b ∈ Finset.Ioo (kStar / 2) kStar, ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
        38000000 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) *
          (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) ≤
      38000000 * 400 * 54 * 2 * (1 / (kStar : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) := by
    have hinner : ∀ b ∈ Finset.Ioo (kStar / 2) kStar,
        ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
          38000000 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) *
            (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) ≤
        (38000000 * 400 * (54 / ((kStar : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) *
          (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) := fun b hb => by
      have hs_bd : ∀ a ∈ Finset.range (b + 1),
          ∑ s ∈ Finset.range s_cut, 38000000 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
            ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) ≤
          (38000000 * 400 * (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) *
            ((((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := fun a _ => by
        have heq : ∑ s ∈ Finset.range s_cut, 38000000 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
            ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) =
            (38000000 * (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) *
              ((((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)) *
            ∑ s ∈ Finset.range s_cut, Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        rw [heq]
        calc _ ≤ (38000000 * (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) *
                ((((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)) * 400 :=
              mul_le_mul_of_nonneg_left (sum_exp_neg_three_quarter_poly_le s_cut) (by positivity)
          _ = _ := by ring
      calc ∑ a ∈ Finset.range (b + 1), _
          ≤ ∑ a ∈ Finset.range (b + 1),
              (38000000 * 400 * (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) *
                ((((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
            Finset.sum_le_sum hs_bd
        _ = (38000000 * 400 * (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) *
              ∑ a ∈ Finset.range (b + 1), (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (38000000 * 400 * (1 / Real.sqrt ((kStar - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) *
              (54 / ((kStar : ℝ) ^ (3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (hconv_b b hb) (by positivity)
        _ = _ := by ring
    have hk32 : (kStar : ℝ) ^ (3 / 2 : ℝ) = (kStar : ℝ) * Real.sqrt (kStar : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num)]; norm_num
    calc ∑ b ∈ Finset.Ioo (kStar / 2) kStar, _
        ≤ (38000000 * 400 * (54 / ((kStar : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) *
            ∑ b ∈ Finset.Ioo (kStar / 2) kStar, (1 : ℝ) / Real.sqrt ((kStar - b : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hinner
      _ ≤ (38000000 * 400 * (54 / ((kStar : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) *
            (2 * Real.sqrt (kStar : ℝ)) := mul_le_mul_of_nonneg_left hsum_b_inv (by positivity)
      _ = 38000000 * 400 * 54 * 2 * (1 / (kStar : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) := by
          rw [hk32]; field_simp [hk_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']
  have htail_k : (1 / (kStar : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) ≤
      2 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)) := by
    by_cases hkh : (kStar : ℝ) ≤ (K : ℝ) / 2
    · have hexp_s : Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) ≤
          Real.exp (-y ^ 2 / (2 * (kStar : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have h1 : y ^ 2 / (K : ℝ) ≤ y ^ 2 / (2 * (kStar : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
        have h2 : (1 / 2 : ℝ) * (y ^ 2 / (kStar : ℝ)) + (1 / 2 : ℝ) * (y ^ 2 / (kStar : ℝ)) ≤
            (32 / 25 : ℝ) * (y ^ 2 / (kStar : ℝ)) := by nlinarith [div_nonneg (sq_nonneg y) hk_pos.le]
        rw [show -(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ) = -((32 / 25 : ℝ) * (y ^ 2 / (kStar : ℝ))) by ring,
          neg_div, neg_div]
        linarith [show y ^ 2 / (2 * (kStar : ℝ)) = (1 / 2 : ℝ) * (y ^ 2 / (kStar : ℝ)) by ring]
      have hinv2 : Real.exp (-y ^ 2 / (2 * (kStar : ℝ))) ≤ 2 * (kStar : ℝ) / y ^ 2 := by
        rw [show -y ^ 2 / (2 * (kStar : ℝ)) = -(y ^ 2 / (2 * (kStar : ℝ))) by ring]
        exact (exp_neg_le_inv_of_pos (by positivity)).trans (by rw [one_div_div])
      have hy_bd : 2 / y ^ 2 ≤ 2 * (1 / (y * Real.sqrt (kStar : ℝ))) := by
        rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hy_pos) (by positivity)]; nlinarith
      calc (1 / (kStar : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))
          ≤ (1 / (kStar : ℝ)) * ((2 * (kStar : ℝ) / y ^ 2) * Real.exp (-y ^ 2 / (K : ℝ))) :=
            mul_le_mul_of_nonneg_left (hexp_s.trans (mul_le_mul_of_nonneg_right hinv2 (Real.exp_pos _).le)) (by positivity)
        _ = (2 / y ^ 2) * Real.exp (-y ^ 2 / (K : ℝ)) := by field_simp [hk_pos.ne', hy_pos.ne']
        _ ≤ 2 * (1 / (y * Real.sqrt (kStar : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right hy_bd (Real.exp_pos _).le
        _ ≤ 2 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)) := by
            gcongr; linarith [show 0 ≤ y / ((K : ℝ) ^ (3 / 2 : ℝ)) by positivity]
    · push Not at hkh
      have hexp_K : Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ)) ≤ Real.exp (-y ^ 2 / (K : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h1 : y ^ 2 / (K : ℝ) ≤ y ^ 2 / (kStar : ℝ) :=
          div_le_div_of_nonneg_left (sq_nonneg y) hk_pos (by exact_mod_cast hkK)
        rw [show -(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ) = -((32 / 25 : ℝ) * (y ^ 2 / (kStar : ℝ))) by ring,
          neg_div]
        nlinarith [div_nonneg (sq_nonneg y) hk_pos.le]
      have hinv_k : 1 / (kStar : ℝ) ≤ 2 * (y / ((K : ℝ) ^ (3 / 2 : ℝ))) := by
        have hK32 : (K : ℝ) ^ (3 / 2 : ℝ) = (K : ℝ) * Real.sqrt (K : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hK_pos.le (by norm_num)]; norm_num
        rw [hK32, mul_div_assoc', div_le_div_iff₀ hk_pos (by positivity)]
        nlinarith
      calc (1 / (kStar : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))
          ≤ (2 * (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)) :=
            mul_le_mul hinv_k hexp_K (Real.exp_pos _).le (by positivity)
        _ ≤ 2 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)) := by
            gcongr; linarith [show 0 ≤ 1 / (y * Real.sqrt (kStar : ℝ)) by positivity]
  refine hsum_step.trans ?_
  have hc : (38000000 * 400 * 54 * 2 * 2 : ℝ) ≤ (2 : ℝ) ^ 56 := by norm_num
  have hnn : 0 ≤ ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)) := by positivity
  calc 38000000 * 400 * 54 * 2 * (1 / (kStar : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))
      = (38000000 * 400 * 54 * 2 : ℝ) * ((1 / (kStar : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (kStar : ℝ))) := by ring
    _ ≤ (38000000 * 400 * 54 * 2 : ℝ) * (2 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ))) :=
        mul_le_mul_of_nonneg_left htail_k (by norm_num)
    _ = (38000000 * 400 * 54 * 2 * 2 : ℝ) * (((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ))) := by ring
    _ ≤ (2 : ℝ) ^ 56 * _ := mul_le_mul_of_nonneg_right hc hnn
    _ = _ := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `JointBallotPremax`: exercises `large_K_numeric_bounds` at `K = 10 ^ 7`. -/
example :
    ((⌊10 * Real.log (((10 ^ 7 : ℕ) : ℝ) + 2)⌋₊ + 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ)) / 5 :=
  (large_K_numeric_bounds (K := 10 ^ 7) le_rfl).1

end BallotBessel.OmniSqrt2
