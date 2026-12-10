/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart3

/-!
# Track 3B — Harper Block Definitions, Partitions & Unitarity (`T3B_PrimeMomentsPart4A`)

Defines Harper's dyadic prime blocks (`1305.4618` §3–§4) and prime-square dyadic shells:
1. Unified log-scale `logScale T₀ α := min (log T₀) (1 / max α (1 / log T₀))` (`sum_inv_prime_rpow_le_logScale`).
2. Parameters `harperBetaMax`, `harperBeta`, `harperI`, `harperCutoff`, `harperBlock`,
   `harperA`, `harperR`, `harperM`, `ccPrimeCoeff`, `ccPrimeSqCoeff`, `harperF`, `sqShell`, `harperQ`.
3. Exact partition identities (`ccPrimePoly_eq_sum_harperF`, `ccPrimeSqPoly_split_shells`) and
   golden-ratio coefficient unitarity (`norm_ccPrimeCoeff_le`, `norm_ccPrimeSqCoeff_le`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Unified Log-Scale `logScale T₀ α` -/

/-- Unified logarithmic scale covering both `α = 0` (`log T₀`) and `0 < α ≤ 1/2` (`min (log T₀) (1/α)`). -/
def logScale (T₀ α : ℝ) : ℝ :=
  min (Real.log T₀) (1 / max α (1 / Real.log T₀))

lemma logScale_eq_min {T₀ α : ℝ} (hT : Real.exp 1 ≤ T₀) (hα : 0 < α) :
    logScale T₀ α = min (Real.log T₀) (1 / α) := by
  unfold logScale
  have hlog : 1 ≤ Real.log T₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hT
  have hlog_pos : 0 < Real.log T₀ := by linarith
  by_cases h : α ≤ 1 / Real.log T₀
  · rw [max_eq_right h, one_div_one_div, min_self]
    have h1 : Real.log T₀ ≤ 1 / α := by
      rw [le_div_iff₀ hα]
      have := (le_div_iff₀ hlog_pos).mp h
      linarith
    exact (min_eq_left h1).symm
  · push Not at h
    rw [max_eq_left h.le]

lemma logScale_zero {T₀ : ℝ} (hT : Real.exp 1 ≤ T₀) :
    logScale T₀ 0 = Real.log T₀ := by
  unfold logScale
  have hlog_pos : 0 < Real.log T₀ := by
    have : 1 ≤ Real.log T₀ := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hT
    linarith
  rw [max_eq_right (div_nonneg zero_le_one hlog_pos.le), one_div_one_div, min_self]

lemma logScale_ge_two {T₀ α : ℝ} (hT : Real.exp 2 ≤ T₀) (hα_half : α ≤ 1 / 2) :
    2 ≤ logScale T₀ α := by
  have hlog : 2 ≤ Real.log T₀ := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hT
  unfold logScale
  refine le_min hlog ?_
  have hmax_pos : 0 < max α (1 / Real.log T₀) := lt_max_of_lt_right (div_pos one_pos (by linarith))
  have hmax_le : max α (1 / Real.log T₀) ≤ 1 / 2 :=
    max_le hα_half (one_div_le_one_div_of_le (by norm_num) hlog)
  exact (le_div_iff₀ hmax_pos).mpr (by linarith)

/-- Unified prime reciprocal power sum bound valid for ALL `0 ≤ α ≤ 1/2` (including `α = 0`). -/
theorem sum_inv_prime_rpow_le_logScale {T₀ x α : ℝ}
    (hT : Real.exp 2 ≤ T₀) (hx : 2 ≤ x) (hxT : x ≤ T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2) :
    ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, (p : ℝ) ^ (-(1 + 2 * α)) ≤
      Real.log (logScale T₀ α) + 90 := by
  have hT_e1 : Real.exp 1 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by norm_num)) hT
  have hlogT : 2 ≤ Real.log T₀ := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hT
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ Real.log T₀ := Real.log_le_log (by linarith) hxT
  by_cases hα_small : α ≤ 1 / Real.log T₀
  · have hls : logScale T₀ α = Real.log T₀ := by
      unfold logScale
      rw [max_eq_right hα_small, one_div_one_div, min_self]
    rw [hls]
    have hterm : ∀ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
        (p : ℝ) ^ (-(1 + 2 * α)) ≤ (1 : ℝ) / (p : ℝ) := fun p hp => by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hsum := (Finset.sum_le_sum hterm).trans (sum_inv_prime_le hx)
    have hll : Real.log (Real.log x) ≤ Real.log (Real.log T₀) := Real.log_le_log hlogx_pos hlogx_le
    linarith
  · push Not at hα_small
    have hα_pos : 0 < α := lt_trans (div_pos one_pos (by linarith)) hα_small
    rw [logScale_eq_min hT_e1 hα_pos]
    have hbase := sum_inv_prime_rpow_le hx hα_pos hα_half
    have hmin_pos : 0 < min (Real.log x) (1 / α) := lt_min hlogx_pos (div_pos one_pos hα_pos)
    have hmin_le : min (Real.log x) (1 / α) ≤ min (Real.log T₀) (1 / α) := min_le_min_right _ hlogx_le
    linarith [Real.log_le_log hmin_pos hmin_le]

/-! ## 2. Harper Dyadic Block & Prime-Square Shell Definitions -/

/-- Upper block exponent cap `β_max(k, C_sl) ≤ 10^{-10}` guaranteeing both exponential Chebyshev
decay (`1/(80 β) log(1/β) ≥ 160 k C_sl + 800`) and Dirichlet polynomial length `≤ T₀^{0.01}`. -/
def harperBetaMax (k C_sl : ℝ) : ℝ :=
  min (Real.exp (-(12800 * k * C_sl + 64000))) ((1 / (4800 * (2 * k + 1))) ^ 4)

lemma harperBetaMax_pos {k C_sl : ℝ} (hk : 0 < k) : 0 < harperBetaMax k C_sl := by
  unfold harperBetaMax
  exact lt_min (Real.exp_pos _) (by positivity)

lemma harperBetaMax_le_exp {k C_sl : ℝ} :
    harperBetaMax k C_sl ≤ Real.exp (-(12800 * k * C_sl + 64000)) :=
  min_le_left _ _

lemma harperBetaMax_le_pow {k C_sl : ℝ} :
    harperBetaMax k C_sl ≤ (1 / (4800 * (2 * k + 1))) ^ 4 :=
  min_le_right _ _

lemma harperBetaMax_le_small {k C_sl : ℝ} (hk : 0 < k) :
    harperBetaMax k C_sl ≤ (1 : ℝ) / 10 ^ 10 := by
  refine harperBetaMax_le_pow.trans ?_
  have h1 : (4800 : ℝ) ≤ 4800 * (2 * k + 1) := by nlinarith
  have h2 : 1 / (4800 * (2 * k + 1)) ≤ 1 / 4800 :=
    one_div_le_one_div_of_le (by norm_num) h1
  have h3 : (1 / (4800 * (2 * k + 1))) ^ 4 ≤ (1 / 4800 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h2 4
  have h4 : (1 / 4800 : ℝ) ^ 4 ≤ 1 / 10 ^ 10 := by norm_num
  linarith

/-- Harper dyadic exponent `β_i = 20^i / (log log T₀)^2` (`i = 0, 1, ..., I - 1`). -/
def harperBeta (T₀ : ℝ) (i : ℕ) : ℝ :=
  (20 : ℝ) ^ i / (Real.log (Real.log T₀)) ^ 2

/-- Number of Harper dyadic blocks `I = ⌊log(β_max (log log T₀)^2) / log 20⌋ + 1`. -/
def harperI (β_max T₀ : ℝ) : ℕ :=
  Nat.floor (Real.log (β_max * (Real.log (Real.log T₀)) ^ 2) / Real.log 20) + 1

/-- Block cutoff `x_i = T₀^{β_i}`. -/
def harperCutoff (T₀ : ℝ) (i : ℕ) : ℝ :=
  T₀ ^ (harperBeta T₀ i)

/-- Harper's `i`-th dyadic prime block `B_i`: primes in `[2, ⌊x_0⌋]` for `i = 0`, and
`(⌊x_{i-1}⌋, ⌊x_i⌋]` for `i ≥ 1`. -/
def harperBlock (T₀ : ℝ) : ℕ → Finset ℕ
  | 0 => (Finset.Icc 2 ⌊harperCutoff T₀ 0⌋₊).filter Nat.Prime
  | i + 1 => (Finset.Ioc ⌊harperCutoff T₀ i⌋₊ ⌊harperCutoff T₀ (i + 1)⌋₊).filter Nat.Prime

/-- Block amplitude threshold `A_i = β_i^{-3/4}`. -/
def harperA (T₀ : ℝ) (i : ℕ) : ℝ :=
  (harperBeta T₀ i) ^ (-(3 / 4 : ℝ))

/-- Truncation degree `R_i = ⌈20 (k + 1) A_i⌉ + 2` for `E_I(k)`. -/
def harperR (k T₀ : ℝ) (i : ℕ) : ℕ :=
  Nat.ceil (20 * (k + 1) * harperA T₀ i) + 2

/-- Homogeneous power `m_j = ⌊1 / (40 β_j)⌋` for block-`j` bad events (`2 m_j ≤ 1 / (20 β_j)`). -/
def harperM (T₀ : ℝ) (j : ℕ) : ℕ :=
  Nat.floor (1 / (40 * harperBeta T₀ j))

/-- Golden-ratio Carneiro–Chandee prime coefficient `-w_{α log x + λ_unit}(log p / log x)`. -/
def ccPrimeCoeff (x α : ℝ) (p : ℕ) : ℂ :=
  ((-w_lambda (α * Real.log x + lambda_unit) (Real.log (p : ℝ) / Real.log x) : ℝ) : ℂ)

/-- Golden-ratio Carneiro–Chandee prime-square coefficient `-(1/2) w_{α log x + λ_unit}(2 log p / log x)`. -/
def ccPrimeSqCoeff (x α : ℝ) (p : ℕ) : ℂ :=
  ((-(w_lambda (α * Real.log x + lambda_unit) (2 * Real.log (p : ℝ) / Real.log x) / 2) : ℝ) : ℂ)

/-- Holomorphic Dirichlet polynomial on block `i` with cutoff `x_ℓ`. -/
def harperF (T₀ α : ℝ) (ℓ i : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ harperBlock T₀ i, ccPrimeCoeff (harperCutoff T₀ ℓ) α p * (p : ℂ) ^ (-s)

/-- Dyadic prime-square shell `2^m < p ≤ min(2^{m+1}, ⌊√x⌋)`. -/
def sqShell (x : ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 ^ m) (min (2 ^ (m + 1)) ⌊Real.sqrt x⌋₊)).filter Nat.Prime

/-- Prime-square shell Dirichlet polynomial `Q_m(s) = ∑_{p ∈ sqShell x m} c_{p^2} (p^2)^{-s}`. -/
def harperQ (x α : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ sqShell x m, ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)

/-- Starting shell index `m₀(k) ≥ 8` so that `0.03 * m * 2^{m/8} ≥ 8 k + 1` for all `m ≥ m₀(k)`. -/
def sqStart (k : ℝ) : ℕ :=
  max 8 (8 * Nat.ceil (Real.log (1000 * (k + 1)) / Real.log 2))

/-- Top prime-square shell index `M_sq(x) = ⌊log₂ ⌊√x⌋⌋`. -/
def sqMax (x : ℝ) : ℕ :=
  Nat.log 2 ⌊Real.sqrt x⌋₊

/-! ## 3. Exact Prime-Block & Prime-Square Shell Partition Identities -/

lemma harperBlock_prime (T₀ : ℝ) (i : ℕ) : ∀ p ∈ harperBlock T₀ i, Nat.Prime p := by
  cases i with
  | zero => intro p hp; exact (Finset.mem_filter.mp hp).2
  | succ i => intro p hp; exact (Finset.mem_filter.mp hp).2

lemma harperCutoff_mono {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀) :
    Monotone (harperCutoff T₀) := by
  intro i j hij
  have hT1 : 1 ≤ T₀ := by
    have : 1 < Real.exp (Real.exp 1) := Real.one_lt_exp_iff.mpr (Real.exp_pos 1)
    linarith
  unfold harperCutoff harperBeta
  refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) (sq_nonneg _)

lemma harperBlock_disjoint {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀) :
    ∀ i j : ℕ, i ≠ j → Disjoint (harperBlock T₀ i) (harperBlock T₀ j) := by
  intro i j hne
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hmono : ∀ a b : ℕ, a ≤ b → ⌊harperCutoff T₀ a⌋₊ ≤ ⌊harperCutoff T₀ b⌋₊ := fun a b hab =>
    Nat.floor_mono (harperCutoff_mono hT hab)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · cases j with
    | zero => omega
    | succ j' =>
      have hp_gt : ⌊harperCutoff T₀ j'⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1).1
      have hp_le : p ≤ ⌊harperCutoff T₀ i⌋₊ := by
        cases i with
        | zero => exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hpi).1).2
        | succ i' => exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1).2
      have := hmono i j' (by omega)
      omega
  · cases i with
    | zero => omega
    | succ i' =>
      have hp_gt : ⌊harperCutoff T₀ i'⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1).1
      have hp_le : p ≤ ⌊harperCutoff T₀ j⌋₊ := by
        cases j with
        | zero => exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hpj).1).2
        | succ j' => exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1).2
      have := hmono j i' (by omega)
      omega

lemma harperBlock_biUnion_eq {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀) :
    ∀ ℓ : ℕ, (Finset.range (ℓ + 1)).biUnion (harperBlock T₀) =
      (Finset.Icc 2 ⌊harperCutoff T₀ ℓ⌋₊).filter Nat.Prime
  | 0 => by simp [harperBlock]
  | ℓ + 1 => by
    rw [Finset.range_add_one, Finset.biUnion_insert, harperBlock_biUnion_eq hT ℓ]
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, harperBlock]
    have hfl : ⌊harperCutoff T₀ ℓ⌋₊ ≤ ⌊harperCutoff T₀ (ℓ + 1)⌋₊ :=
      Nat.floor_mono (harperCutoff_mono hT (Nat.le_succ ℓ))
    constructor
    · rintro (⟨⟨hgt, hle⟩, hp⟩ | ⟨⟨h2, hle⟩, hp⟩)
      · exact ⟨⟨hp.two_le, hle⟩, hp⟩
      · exact ⟨⟨h2, hle.trans hfl⟩, hp⟩
    · rintro ⟨⟨h2, hle⟩, hp⟩
      by_cases h : p ≤ ⌊harperCutoff T₀ ℓ⌋₊
      · exact Or.inr ⟨⟨h2, h⟩, hp⟩
      · exact Or.inl ⟨⟨by omega, hle⟩, hp⟩

/-- Exact prime-block sum identity for `ccPrimePoly`. -/
theorem ccPrimePoly_eq_sum_harperF {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀)
    (α : ℝ) (ℓ : ℕ) (s : ℂ) :
    ccPrimePoly (harperCutoff T₀ ℓ) (α * Real.log (harperCutoff T₀ ℓ) + lambda_unit) s =
      ∑ i ∈ Finset.range (ℓ + 1), harperF T₀ α ℓ i s := by
  unfold ccPrimePoly harperF ccPrimeCoeff
  rw [← harperBlock_biUnion_eq hT ℓ, Finset.sum_biUnion]
  intro i _ j _ hne
  exact harperBlock_disjoint hT i j hne

lemma sqShell_prime (x : ℝ) (m : ℕ) : ∀ p ∈ sqShell x m, Nat.Prime p := fun _ hp =>
  (Finset.mem_filter.mp hp).2

lemma sqShell_disjoint (x : ℝ) : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → Disjoint (sqShell x m₁) (sqShell x m₂) := by
  intro m₁ m₂ hne
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
  have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : p ≤ 2 ^ (m₁ + 1) := h1.2.trans (min_le_left _ _)
    omega
  · have hpow : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : p ≤ 2 ^ (m₂ + 1) := h2.2.trans (min_le_left _ _)
    omega

/-- Exact decomposition of `ccPrimeSqPoly` into small primes `p ≤ 2^{m₀}` plus dyadic shells `m ∈ [m₀, M_sq]`. -/
theorem ccPrimeSqPoly_split_shells (x α : ℝ) (m₀ : ℕ) (s : ℂ) :
    ccPrimeSqPoly x (α * Real.log x + lambda_unit) s =
      (∑ p ∈ (Finset.Icc 2 (min (2 ^ m₀) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
        ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) +
      ∑ m ∈ Finset.Icc m₀ (sqMax x), harperQ x α m s := by
  unfold ccPrimeSqPoly harperQ ccPrimeSqCoeff
  set S_small := (Finset.Icc 2 (min (2 ^ m₀) ⌊Real.sqrt x⌋₊)).filter Nat.Prime
  set S_shells := (Finset.Icc m₀ (sqMax x)).biUnion (sqShell x)
  have hdisj_sh : Set.PairwiseDisjoint (Finset.Icc m₀ (sqMax x) : Set ℕ) (sqShell x) :=
    fun m₁ _ m₂ _ hne => sqShell_disjoint x m₁ m₂ hne
  rw [← Finset.sum_biUnion hdisj_sh]
  have hdisj : Disjoint S_small S_shells := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hle : p ≤ 2 ^ m₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2.trans (min_le_left _ _)
    obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp2
    have hgt : 2 ^ m < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpm).1).1
    have hpow : 2 ^ m₀ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hm).1
    omega
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [S_small, S_shells, sqShell, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_biUnion, Finset.mem_Ioc, le_min_iff]
  constructor
  · intro ⟨⟨h2, hle⟩, hp⟩
    by_cases hsm : p ≤ 2 ^ m₀
    · exact Or.inl ⟨⟨h2, hsm, hle⟩, hp⟩
    · refine Or.inr ⟨Nat.log 2 (p - 1), ⟨?_, ?_⟩, ⟨?_, ?_, hle⟩, hp⟩
      · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
      · unfold sqMax; exact Nat.log_mono_right (by omega)
      · have hge : 2 ^ Nat.log 2 (p - 1) ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
        omega
      · have hlt : p - 1 < 2 ^ (Nat.log 2 (p - 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
        omega
  · rintro (⟨⟨h2, _, hle⟩, hp⟩ | ⟨m, _, ⟨_, _, hle⟩, hp⟩)
    · exact ⟨⟨h2, hle⟩, hp⟩
    · exact ⟨⟨hp.two_le, hle⟩, hp⟩

/-! ## 4. Golden-Ratio Coefficient Unitarity Bounds -/

lemma norm_ccPrimeCoeff_le {x α : ℝ} (hx : 2 ≤ x) (hα : 0 ≤ α) {p : ℕ}
    (hp2 : 2 ≤ p) (hpx : p ≤ ⌊x⌋₊) :
    ‖ccPrimeCoeff x α p‖ ≤ (p : ℝ) ^ (-α) := by
  unfold ccPrimeCoeff
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hpx_r : (p : ℝ) ≤ x := le_trans (by exact_mod_cast hpx) (Nat.floor_le (by linarith))
  have hu0 : 0 < Real.log (p : ℝ) / Real.log x := div_pos hlogp hL
  have hu1 : Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one hL).mpr (Real.log_le_log hp_pos hpx_r)
  have hlam : 0 < α * Real.log x + lambda_unit := by linarith [mul_nonneg hα hL.le, lambda_unit_pos]
  have hw0 : 0 ≤ w_lambda (α * Real.log x + lambda_unit) (Real.log (p : ℝ) / Real.log x) :=
    w_lambda_nonneg hlam hu0 hu1
  have hunit := global_weight_unitarity_golden_all_A (α * Real.log x) (Real.log (p : ℝ) / Real.log x)
    (mul_nonneg hα hL.le) hu0 hu1
  have harg : α * Real.log x * (Real.log (p : ℝ) / Real.log x) = α * Real.log (p : ℝ) := by
    field_simp [hL.ne']
  rw [harg] at hunit
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hw0]
  rw [Real.rpow_def_of_pos hp_pos, show Real.log (p : ℝ) * -α = -(α * Real.log (p : ℝ)) by ring,
    Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  rwa [mul_comm]

lemma norm_ccPrimeCoeff_le_one {x α : ℝ} (hx : 2 ≤ x) (hα : 0 ≤ α) {p : ℕ}
    (hp2 : 2 ≤ p) (hpx : p ≤ ⌊x⌋₊) :
    ‖ccPrimeCoeff x α p‖ ≤ 1 := by
  refine (norm_ccPrimeCoeff_le hx hα hp2 hpx).trans ?_
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)

lemma norm_ccPrimeSqCoeff_le {x α : ℝ} (hx : 2 ≤ x) (hα : 0 ≤ α) {p : ℕ}
    (hp2 : 2 ≤ p) (hpx : p ≤ ⌊Real.sqrt x⌋₊) :
    ‖ccPrimeSqCoeff x α p‖ ≤ 1 / 2 := by
  unfold ccPrimeSqCoeff
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hp_sq : (p : ℝ) ^ 2 ≤ x := by
    have h1 : (p : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast hpx) (Nat.floor_le (Real.sqrt_nonneg _))
    calc (p : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ hp_pos.le h1 2
      _ = x := Real.sq_sqrt (by linarith)
  have h2log : 2 * Real.log (p : ℝ) ≤ Real.log x := by
    rw [show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by positivity) hp_sq
  have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log x := div_pos (by linarith) hL
  have hu1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one hL).mpr h2log
  have hlam : lambda_unit ≤ α * Real.log x + lambda_unit := by linarith [mul_nonneg hα hL.le]
  have hw0 : 0 ≤ w_lambda (α * Real.log x + lambda_unit) (2 * Real.log (p : ℝ) / Real.log x) :=
    w_lambda_nonneg (lt_of_lt_of_le lambda_unit_pos hlam) hu0 hu1
  have hw1 : w_lambda (α * Real.log x + lambda_unit) (2 * Real.log (p : ℝ) / Real.log x) ≤ 1 :=
    w_lambda_le_one_of_ge_lambda_unit hlam hu0 hu1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `harperBetaMax 1 1 > 0` and `harperBetaMax 1 1 ≤ 1 / 10^10`. -/
example : 0 < harperBetaMax 1 1 ∧ harperBetaMax 1 1 ≤ (1 : ℝ) / 10 ^ 10 :=
  ⟨harperBetaMax_pos one_pos, harperBetaMax_le_small one_pos⟩

end HardGapBarrier1.HarperComb
