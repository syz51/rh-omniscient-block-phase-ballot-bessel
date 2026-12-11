/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part1

/-!
# Unconditional `J = 20` Chain Parameters and Asymptotic Bounds (`QuantProp1Chain`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
parameter chain `[P_0, Q_0], ..., [P_{20}, Q_{20}]` + final interval `[P_*, Q_*]` for the
unconditional quantitative Matomäki–Radziwiłł Proposition 1 (`QuantProp1`):
- `chainExpA j = (7 / 4)^j / 160000`, `chainExpB j = (3 / 2) * chainExpA j`
- `chainP L j = ⌊exp(L^{chainExpA j})⌋₊`, `chainQ L j = ⌊exp(L^{chainExpB j})⌋₊`
- `chainAlpha j = (1 + j / 21) / (2 * 10^{11})`
- `starP L = ⌊exp(L^{1999 / 2000})⌋₊`, `starQ L = ⌊exp(L / (500 * log L))⌋₊`
- `chainDelta L = ⌈L^{1 / 1000}⌉₊`
- `goodPred L`, `omitPred L j`, `omitStarPred L` with exact prime-invariance lemmas
- Elementary asymptotic helpers `eventually_rpow_le_mul_rpow`, `eventually_log_pow_le_mul_rpow`,
  `eventually_exp_neg_rpow_le`, and `chain_basic_eventually` certifying all ordering/disjointness/
  sieve/gap/factorial/VK inequalities for all sufficiently large `L`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Real Filter
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

/-- Lower exponent `a_j = (7 / 4)^j / 160000` for the `j`-th prime interval (`0 ≤ j ≤ 20`). -/
noncomputable def chainExpA (j : ℕ) : ℝ := ((7 / 4 : ℝ) ^ j) / 160000

/-- Upper exponent `b_j = (3 / 2) * a_j` for the `j`-th prime interval (`0 ≤ j ≤ 20`). -/
noncomputable def chainExpB (j : ℕ) : ℝ := (3 / 2 : ℝ) * chainExpA j

/-- Lower prime cutoff `P_j(L) = ⌊exp(L^{a_j})⌋₊`. -/
noncomputable def chainP (L : ℝ) (j : ℕ) : ℕ := ⌊Real.exp (L ^ chainExpA j)⌋₊

/-- Upper prime cutoff `Q_j(L) = ⌊exp(L^{b_j})⌋₊`. -/
noncomputable def chainQ (L : ℝ) (j : ℕ) : ℕ := ⌊Real.exp (L ^ chainExpB j)⌋₊

/-- Threshold exponent `α_j = (1 + j / 21) / (2 * 10^{11})`. -/
noncomputable def chainAlpha (j : ℕ) : ℝ := (1 + (j : ℝ) / 21) / (2 * (10 : ℝ) ^ 11)

/-- Final interval lower cutoff `P_*(L) = ⌊exp(L^{1999 / 2000})⌋₊`. -/
noncomputable def starP (L : ℝ) : ℕ := ⌊Real.exp (L ^ (1999 / 2000 : ℝ))⌋₊

/-- Final interval upper cutoff `Q_*(L) = ⌊exp(L / (500 * log L))⌋₊`. -/
noncomputable def starQ (L : ℝ) : ℕ := ⌊Real.exp (L / (500 * Real.log L))⌋₊

/-- Bucket resolution `Δ(L) = ⌈L^{1 / 1000}⌉₊`. -/
noncomputable def chainDelta (L : ℝ) : ℕ := ⌈L ^ (1 / 1000 : ℝ)⌉₊

/-- Good integer predicate: has at least one prime divisor in every `[P_j, Q_j]` (`0 ≤ j ≤ 20`)
and in `[P_*, Q_*]`. -/
def goodPred (L : ℝ) (n : ℕ) : Prop :=
  (∀ j ∈ Finset.range 21, 1 ≤ omegaIcc (chainP L j) (chainQ L j) n) ∧
    1 ≤ omegaIcc (starP L) (starQ L) n

/-- Predicate omitting interval `j₀` (used for Ramaré on `[P_{j₀}, Q_{j₀}]`). -/
def omitPred (L : ℝ) (j₀ : ℕ) (n : ℕ) : Prop :=
  (∀ j ∈ (Finset.range 21).erase j₀, 1 ≤ omegaIcc (chainP L j) (chainQ L j) n) ∧
    1 ≤ omegaIcc (starP L) (starQ L) n

/-- Predicate omitting the final interval `[P_*, Q_*]`. -/
def omitStarPred (L : ℝ) (n : ℕ) : Prop :=
  ∀ j ∈ Finset.range 21, 1 ≤ omegaIcc (chainP L j) (chainQ L j) n

lemma goodPred_iff_omitPred {L : ℝ} {j₀ : ℕ} (hj₀ : j₀ ∈ Finset.range 21) (n : ℕ) :
    goodPred L n ↔ omitPred L j₀ n ∧ 1 ≤ omegaIcc (chainP L j₀) (chainQ L j₀) n := by
  unfold goodPred omitPred
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun j hj => h1 j (Finset.mem_of_mem_erase hj), h2⟩, h1 j₀ hj₀⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun j hj => ?_, h2⟩
    by_cases heq : j = j₀
    · exact heq ▸ h3
    · exact h1 j (Finset.mem_erase.mpr ⟨heq, hj⟩)

lemma goodPred_iff_omitStarPred (L : ℝ) (n : ℕ) :
    goodPred L n ↔ omitStarPred L n ∧ 1 ≤ omegaIcc (starP L) (starQ L) n := Iff.rfl

/-- `omegaIcc A B (p * m) = omegaIcc A B m` whenever `p` is prime and `p ∉ [A, B]`. -/
lemma omegaIcc_mul_prime_of_not_mem {A B p m : ℕ} (hp : p.Prime) (hnot : ¬ (A ≤ p ∧ p ≤ B)) :
    omegaIcc A B (p * m) = omegaIcc A B m := by
  unfold omegaIcc; congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hI, hr, hdvd⟩
    rcases hr.dvd_mul.mp hdvd with hrp | hrm
    · exfalso; exact hnot ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp ▸ hI)
    · exact ⟨hI, hr, hrm⟩
  · rintro ⟨hI, hr, hrm⟩; exact ⟨hI, hr, dvd_mul_of_dvd_right hrm p⟩

/-- `omegaIcc A B (d * m) = omegaIcc A B m` whenever `1 ≤ d < A`. -/
lemma omegaIcc_mul_of_lt {A B d m : ℕ} (hd1 : 1 ≤ d) (hdA : d < A) :
    omegaIcc A B (d * m) = omegaIcc A B m := by
  unfold omegaIcc; congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hI, hr, hdvd⟩
    rcases hr.dvd_mul.mp hdvd with hrd | hrm
    · exfalso; have := Nat.le_of_dvd (by omega) hrd; omega
    · exact ⟨hI, hr, hrm⟩
  · rintro ⟨hI, hr, hrm⟩; exact ⟨hI, hr, dvd_mul_of_dvd_right hrm d⟩

/-- Exact invariance of `goodPred L` under multiplication by any `1 ≤ d < chainP L 0`. -/
lemma goodPred_mul_of_lt {L : ℝ} {d m : ℕ} (hd1 : 1 ≤ d) (hdP0 : d < chainP L 0)
    (hP_mono : ∀ j ∈ Finset.range 21, chainP L 0 ≤ chainP L j) (hP_star : chainP L 0 ≤ starP L) :
    goodPred L (d * m) ↔ goodPred L m := by
  unfold goodPred
  have h1 : ∀ j ∈ Finset.range 21, omegaIcc (chainP L j) (chainQ L j) (d * m) =
      omegaIcc (chainP L j) (chainQ L j) m := fun j hj =>
    omegaIcc_mul_of_lt hd1 (lt_of_lt_of_le hdP0 (hP_mono j hj))
  have h2 : omegaIcc (starP L) (starQ L) (d * m) = omegaIcc (starP L) (starQ L) m :=
    omegaIcc_mul_of_lt hd1 (lt_of_lt_of_le hdP0 hP_star)
  constructor
  · rintro ⟨ha, hb⟩; exact ⟨fun j hj => by rw [← h1 j hj]; exact ha j hj, by rw [← h2]; exact hb⟩
  · rintro ⟨ha, hb⟩; exact ⟨fun j hj => by rw [h1 j hj]; exact ha j hj, by rw [h2]; exact hb⟩

/-- Numerical exponent invariants for `chainExpA`, `chainExpB`, `chainAlpha` (`0 ≤ j ≤ 20`). -/
lemma chainExp_props :
    (∀ j ∈ Finset.range 21, 1 / 160000 ≤ chainExpA j ∧ chainExpB j ≤ 7 / 10 ∧
      chainExpB j = (3 / 2 : ℝ) * chainExpA j) ∧
    (∀ j ∈ Finset.range 20, chainExpA (j + 1) - chainExpB j = (1 / 4 : ℝ) * chainExpA j ∧
      chainExpA j + chainExpA (j + 1) - chainExpB (j + 1) = (1 / 8 : ℝ) * chainExpA j) ∧
    (chainExpB 0 = 3 / 320000) ∧
    (∀ j ∈ Finset.range 21, 0 < chainAlpha j ∧ chainAlpha j < 1 / (10 : ℝ) ^ 11) ∧
    (∀ j ∈ Finset.range 20, chainAlpha (j + 1) - chainAlpha j = 1 / (42 * (10 : ℝ) ^ 11)) := by
  have hpow20 : (7 / 4 : ℝ) ^ (20 : ℕ) ≤ 74000 := by norm_num
  refine ⟨fun j hj => ?_, fun j _ => ?_, ?_, fun j hj => ?_, fun j _ => ?_⟩
  · have hj20 : j ≤ 20 := by have := Finset.mem_range.mp hj; omega
    have h1 : (1 : ℝ) ≤ (7 / 4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h2 : (7 / 4 : ℝ) ^ j ≤ (7 / 4 : ℝ) ^ (20 : ℕ) := pow_le_pow_right₀ (by norm_num) hj20
    unfold chainExpB chainExpA
    refine ⟨div_le_div_of_nonneg_right h1 (by norm_num), ?_, rfl⟩
    linarith [div_le_div_of_nonneg_right (h2.trans hpow20) (by norm_num : (0 : ℝ) ≤ 160000)]
  · unfold chainExpB chainExpA; rw [pow_succ]; constructor <;> ring
  · unfold chainExpB chainExpA; norm_num
  · have hj20 : (j : ℝ) ≤ 20 := by exact_mod_cast (show j ≤ 20 by have := Finset.mem_range.mp hj; omega)
    unfold chainAlpha
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  · unfold chainAlpha; push_cast; ring

/-- Helper: `L^a ≤ c * L^b` eventually whenever `a < b` and `0 < c`. -/
lemma eventually_rpow_le_mul_rpow {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, L ^ a ≤ c * L ^ b := by
  have ht : Tendsto (fun L : ℝ => L ^ (a - b)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < b - a)).congr fun L => by congr 1; ring
  filter_upwards [ht.eventually (gt_mem_nhds hc), eventually_gt_atTop (1 : ℝ)] with L hLt hL1
  have hL_pos : 0 < L := by linarith
  have hmul := mul_le_mul_of_nonneg_right hLt.le (Real.rpow_pos_of_pos hL_pos b).le
  rwa [← Real.rpow_add hL_pos, sub_add_cancel] at hmul

/-- Helper: `(Real.log L)^k ≤ c * L^ε` eventually for any `k : ℕ`, `0 < ε`, `0 < c`. -/
lemma eventually_log_pow_le_mul_rpow {k : ℕ} {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, (Real.log L) ^ k ≤ c * L ^ ε := by
  have h1 : ∀ᶠ L : ℝ in atTop, Real.log L ≤ L ^ (ε / (2 * ((k : ℝ) + 1))) := by
    have ht := (isLittleO_log_rpow_atTop (show 0 < ε / (2 * ((k : ℝ) + 1)) by positivity)).bound zero_lt_one
    filter_upwards [ht, eventually_gt_atTop (1 : ℝ)] with L hL hL1
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg hL1.le),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hL
    exact hL
  have h2 := eventually_rpow_le_mul_rpow (a := ε * ((k : ℝ) / (2 * ((k : ℝ) + 1)))) (b := ε) (c := c) (by
    have hlt : (k : ℝ) / (2 * ((k : ℝ) + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith) hc
  filter_upwards [h1, h2, eventually_gt_atTop (1 : ℝ)] with L hL1 hL2 hgt1
  have hL_pos : 0 < L := by linarith
  have hpow : (Real.log L) ^ k ≤ (L ^ (ε / (2 * ((k : ℝ) + 1)))) ^ k :=
    pow_le_pow_left₀ (Real.log_nonneg hgt1.le) hL1 k
  rw [← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL_pos.le] at hpow
  have hexp : ε / (2 * ((k : ℝ) + 1)) * (k : ℝ) = ε * ((k : ℝ) / (2 * ((k : ℝ) + 1))) := by ring
  rw [hexp] at hpow
  exact hpow.trans hL2

/-- Helper: `L^A * exp(-c * L^a) ≤ 1` eventually whenever `0 < a` and `0 < c`. -/
lemma eventually_rpow_mul_exp_neg_rpow_le_one {A a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, L ^ A * Real.exp (-c * L ^ a) ≤ 1 := by
  have hlog := eventually_log_pow_le_mul_rpow (k := 1) (ε := a) (c := c / (|A| + 1)) ha (by positivity)
  filter_upwards [hlog, eventually_gt_atTop (1 : ℝ)] with L hL hL1
  have hL_pos : 0 < L := by linarith
  simp only [pow_one] at hL
  have hAlog : A * Real.log L ≤ c * L ^ a := by
    have h1 : A * Real.log L ≤ (|A| + 1) * Real.log L :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (Real.log_nonneg hL1.le)
    have h2 : (|A| + 1) * Real.log L ≤ c * L ^ a := by
      have := mul_le_mul_of_nonneg_left hL (show 0 ≤ |A| + 1 by positivity)
      rwa [show (|A| + 1) * (c / (|A| + 1) * L ^ a) = c * L ^ a by field_simp [(by positivity : |A| + 1 ≠ 0)]] at this
    exact h1.trans h2
  rw [Real.rpow_def_of_pos hL_pos, ← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq Real.exp_zero

/-- Helper: for any `0 < u < v` and `c > 0`, `exp(u_const * L^u) ≤ c * exp(v_const * L^v)` eventually. -/
lemma eventually_exp_rpow_le {u v u_c v_c : ℝ} (huv : u < v) (hvc : 0 < v_c) :
    ∀ᶠ L : ℝ in atTop, Real.exp (u_c * L ^ u) ≤ Real.exp (v_c * L ^ v) := by
  filter_upwards [eventually_rpow_le_mul_rpow huv (show 0 < v_c / (|u_c| + 1) by positivity),
    eventually_gt_atTop (1 : ℝ)] with L hL hL1
  refine Real.exp_le_exp.mpr ?_
  have h1 : u_c * L ^ u ≤ (|u_c| + 1) * L ^ u :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self u_c]) (Real.rpow_nonneg (by linarith) _)
  have h2 := mul_le_mul_of_nonneg_left hL (show 0 ≤ |u_c| + 1 by positivity)
  rw [show (|u_c| + 1) * (v_c / (|u_c| + 1) * L ^ v) = v_c * L ^ v by field_simp [(by positivity : |u_c| + 1 ≠ 0)]] at h2
  exact h1.trans h2

/-- Helper: `L^a / 2 ≤ log ⌊exp(L^a)⌋₊ ≤ L^a` eventually for any `a > 0`. -/
lemma eventually_log_floor_exp_rpow {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop,
      (16 : ℕ) ≤ ⌊Real.exp (L ^ a)⌋₊ ∧
      L ^ a / 2 ≤ Real.log ((⌊Real.exp (L ^ a)⌋₊ : ℕ) : ℝ) ∧
      Real.log ((⌊Real.exp (L ^ a)⌋₊ : ℕ) : ℝ) ≤ L ^ a := by
  have ht : Tendsto (fun L : ℝ => L ^ a) atTop atTop := tendsto_rpow_atTop ha
  filter_upwards [ht.eventually (eventually_ge_atTop (4 : ℝ))] with L hLa
  have hexp_ge : (32 : ℝ) ≤ Real.exp (L ^ a) := by
    have h2 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 := pow_le_pow_left₀ (by norm_num) h2 4
    rw [← Real.exp_nat_mul] at h4; norm_num at h4
    exact (by linarith : (32 : ℝ) ≤ Real.exp 4).trans (Real.exp_le_exp.mpr hLa)
  have hfl_ge16 : 16 ≤ ⌊Real.exp (L ^ a)⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hfl_le : ((⌊Real.exp (L ^ a)⌋₊ : ℕ) : ℝ) ≤ Real.exp (L ^ a) := Nat.floor_le (Real.exp_pos _).le
  have hfl_ge_half : Real.exp (L ^ a) / 2 ≤ ((⌊Real.exp (L ^ a)⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp (L ^ a)); linarith
  refine ⟨hfl_ge16, ?_, ?_⟩
  · have h1 := Real.log_le_log (by positivity) hfl_ge_half
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · exact (Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊Real.exp (L ^ a)⌋₊)) hfl_le).trans_eq (Real.log_exp _)

/-- **Unified Chain Ordering & Asymptotic Thresholds (`chain_basic_eventually`):**
There exists an absolute constant `L₀ ≥ 100` such that for ALL `L ≥ L₀`:
1. Every `[P_j, Q_j]` (`j < 21`) and `[P_*, Q_*]` has `16 ≤ P ≤ Q`, `1 ≤ Δ`, `L^{1/10000} + 1 < P_0`.
2. Strict gaps: `3 * Q_j ≤ P_{j+1}` (`j < 20`) and `3 * Q_{20} ≤ P_*`.
3. `log` bounds: `L^{a_j} / 2 ≤ log P_j ≤ L^{a_j}`, `L^{b_j} / 2 ≤ log Q_j ≤ L^{b_j}`,
   `L^{1999/2000} / 2 ≤ log P_* ≤ L^{1999/2000}`, `L / (1000 * log L) ≤ log Q_* ≤ L / (500 * log L)`.
4. `3 * Q_0 ≤ exp((1 / 8) * L^{1 / 40000})`, `3 * Q_* ≤ exp(L / 400)`, and `1 ≤ Δ ≤ 2 * L^{1 / 1000}`. -/
theorem chain_basic_eventually :
    ∀ᶠ L : ℝ in atTop,
      100 ≤ L ∧
      ⌊L ^ (1 / 10000 : ℝ)⌋₊ + 1 < chainP L 0 ∧
      (∀ j ∈ Finset.range 21,
        16 ≤ chainP L j ∧ chainP L j ≤ chainQ L j ∧
        L ^ chainExpA j / 2 ≤ Real.log (chainP L j : ℝ) ∧ Real.log (chainP L j : ℝ) ≤ L ^ chainExpA j ∧
        L ^ chainExpB j / 2 ≤ Real.log (chainQ L j : ℝ) ∧ Real.log (chainQ L j : ℝ) ≤ L ^ chainExpB j) ∧
      (∀ j ∈ Finset.range 20, 3 * chainQ L j ≤ chainP L (j + 1)) ∧
      (16 ≤ starP L ∧ starP L ≤ starQ L ∧ 3 * chainQ L 20 ≤ starP L ∧
        L ^ (1999 / 2000 : ℝ) / 2 ≤ Real.log (starP L : ℝ) ∧ Real.log (starP L : ℝ) ≤ L ^ (1999 / 2000 : ℝ) ∧
        L / (1000 * Real.log L) ≤ Real.log (starQ L : ℝ) ∧ Real.log (starQ L : ℝ) ≤ L / (500 * Real.log L)) ∧
      (3 * (chainQ L 0 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ))) ∧
      (3 * (starQ L : ℝ) ≤ Real.exp (L / 400)) ∧
      (1 ≤ chainDelta L ∧ (chainDelta L : ℝ) ≤ 2 * L ^ (1 / 1000 : ℝ)) := by
  obtain ⟨hExpAB, hExpGap, hExpB0, _, _⟩ := chainExp_props
  -- Per-j log & bounds on `range 21`
  have hper21 : ∀ j ∈ Finset.range 21, ∀ᶠ L : ℝ in atTop,
      16 ≤ chainP L j ∧ chainP L j ≤ chainQ L j ∧
      L ^ chainExpA j / 2 ≤ Real.log (chainP L j : ℝ) ∧ Real.log (chainP L j : ℝ) ≤ L ^ chainExpA j ∧
      L ^ chainExpB j / 2 ≤ Real.log (chainQ L j : ℝ) ∧ Real.log (chainQ L j : ℝ) ≤ L ^ chainExpB j := fun j hj => by
    have hA_pos : 0 < chainExpA j := by linarith [(hExpAB j hj).1]
    have hB_pos : 0 < chainExpB j := by rw [(hExpAB j hj).2.2]; positivity
    filter_upwards [eventually_log_floor_exp_rpow hA_pos, eventually_log_floor_exp_rpow hB_pos,
      eventually_gt_atTop (1 : ℝ)] with L hP hQ hL1
    have hAB_le : L ^ chainExpA j ≤ L ^ chainExpB j :=
      Real.rpow_le_rpow_of_exponent_le hL1.le (by rw [(hExpAB j hj).2.2]; linarith)
    exact ⟨hP.1, Nat.floor_mono (Real.exp_le_exp.mpr hAB_le), hP.2.1, hP.2.2, hQ.2.1, hQ.2.2⟩
  -- Per-j gap on `range 20`
  have hgap20 : ∀ j ∈ Finset.range 20, ∀ᶠ L : ℝ in atTop, 3 * chainQ L j ≤ chainP L (j + 1) := fun j hj => by
    have hj21 : j ∈ Finset.range 21 := Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    have hB_pos : 0 < chainExpB j := by rw [(hExpAB j hj21).2.2]; linarith [(hExpAB j hj21).1]
    have hlt : chainExpB j < chainExpA (j + 1) := by
      have h1 := (hExpGap j hj).1; have h2 := (hExpAB j hj21).1; linarith
    have hA1_pos : 0 < chainExpA (j + 1) := by linarith
    filter_upwards [eventually_rpow_le_mul_rpow hlt (show (0 : ℝ) < 1 / 2 by norm_num),
      (tendsto_rpow_atTop hA1_pos).eventually (eventually_ge_atTop (4 : ℝ)),
      eventually_gt_atTop (10 : ℝ)] with L hpow hP1_ge4 hL10
    have h4exp : 3 * Real.exp (L ^ chainExpB j) + 1 ≤ Real.exp (L ^ chainExpA (j + 1)) := by
      have h1 : Real.exp (L ^ chainExpB j) ≤ Real.exp (L ^ chainExpA (j + 1) / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (4 : ℝ) ≤ Real.exp (L ^ chainExpA (j + 1) / 2) := by
        have h3 : (2 : ℝ) ≤ L ^ chainExpA (j + 1) / 2 := by linarith
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          linarith [mul_le_mul h5 h5 (by norm_num) (Real.exp_pos 1).le]
        exact h4.trans (Real.exp_le_exp.mpr h3)
      have hsq : Real.exp (L ^ chainExpA (j + 1) / 2) * Real.exp (L ^ chainExpA (j + 1) / 2) =
          Real.exp (L ^ chainExpA (j + 1)) := by rw [← Real.exp_add]; congr 1; ring
      have h3 : 4 * Real.exp (L ^ chainExpA (j + 1) / 2) ≤ Real.exp (L ^ chainExpA (j + 1)) := by
        rw [← hsq]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      have hge1 : 1 ≤ Real.exp (L ^ chainExpA (j + 1) / 2) := by linarith
      linarith
    have hle : ((3 * chainQ L j : ℕ) : ℝ) ≤ (chainP L (j + 1) : ℝ) := by
      push_cast
      have hq : (chainQ L j : ℝ) ≤ Real.exp (L ^ chainExpB j) := Nat.floor_le (Real.exp_pos (L ^ chainExpB j)).le
      have hp : Real.exp (L ^ chainExpA (j + 1)) < (chainP L (j + 1) : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp (L ^ chainExpA (j + 1)))
      linarith
    exact_mod_cast hle
  -- Combine finite families + star bounds
  have hall21 := (Filter.eventually_all_finset (Finset.range 21)).mpr hper21
  have hall20 := (Filter.eventually_all_finset (Finset.range 20)).mpr hgap20
  have hstar_log : ∀ᶠ L : ℝ in atTop,
      16 ≤ starQ L ∧ L / (1000 * Real.log L) ≤ Real.log (starQ L : ℝ) ∧
      Real.log (starQ L : ℝ) ≤ L / (500 * Real.log L) ∧
      L ^ (1999 / 2000 : ℝ) ≤ L / (500 * Real.log L) ∧
      3 * (starQ L : ℝ) ≤ Real.exp (L / 400) := by
    filter_upwards [eventually_log_pow_le_mul_rpow (k := 1) (ε := 1 / 2000) (c := 1 / 500) (by norm_num) (by norm_num),
      eventually_gt_atTop (Real.exp 20)] with L hlg hLe20
    have hL100 : 100 ≤ L := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h20 := pow_le_pow_left₀ (by norm_num) h2 20
      rw [← Real.exp_nat_mul] at h20; norm_num at h20; linarith
    have hL_pos : 0 < L := by linarith
    have hlogL_ge20 : 20 ≤ Real.log L := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hLe20.le
    have hlogL_pos : 0 < Real.log L := by linarith
    simp only [pow_one] at hlg
    have hPQ_exp : L ^ (1999 / 2000 : ℝ) ≤ L / (500 * Real.log L) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 500 * Real.log L ≤ L ^ (1 / 2000 : ℝ) := by linarith
      calc L ^ (1999 / 2000 : ℝ) * (500 * Real.log L) ≤ L ^ (1999 / 2000 : ℝ) * L ^ (1 / 2000 : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have hge4 : 4 ≤ L / (500 * Real.log L) := by
      have h1 : (4 : ℝ) ≤ L ^ (1999 / 2000 : ℝ) := by
        have h4 : (4 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
          have : (16 : ℝ) ≤ L := by linarith
          have := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
            rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          linarith
        exact h4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      exact h1.trans hPQ_exp
    have hexp_ge32 : (32 : ℝ) ≤ Real.exp (L / (500 * Real.log L)) := by
      have h2 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 := pow_le_pow_left₀ (by norm_num) h2 4
      rw [← Real.exp_nat_mul] at h4; norm_num at h4
      exact (by linarith : (32 : ℝ) ≤ Real.exp 4).trans (Real.exp_le_exp.mpr hge4)
    have hfl16 : 16 ≤ starQ L := Nat.le_floor (by push_cast; linarith)
    have hfl_le : (starQ L : ℝ) ≤ Real.exp (L / (500 * Real.log L)) := Nat.floor_le (Real.exp_pos _).le
    have hfl_half : Real.exp (L / (500 * Real.log L)) / 2 ≤ (starQ L : ℝ) := by
      have := Nat.lt_floor_add_one (Real.exp (L / (500 * Real.log L))); unfold starQ; linarith
    have hlog_lo : L / (1000 * Real.log L) ≤ Real.log (starQ L : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hfl_half
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hr : L / (500 * Real.log L) = 2 * (L / (1000 * Real.log L)) := by ring
      linarith
    have hlog_hi : Real.log (starQ L : ℝ) ≤ L / (500 * Real.log L) :=
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < starQ L)) hfl_le).trans_eq (Real.log_exp _)
    have h3starQ : 3 * (starQ L : ℝ) ≤ Real.exp (L / 400) := by
      have h1 : L / (500 * Real.log L) + 2 ≤ L / 400 := by
        have h2 : L / (500 * Real.log L) ≤ L / 10000 :=
          div_le_div_of_nonneg_left hL_pos.le (by norm_num) (by linarith)
        linarith
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith [mul_le_mul h5 h5 (by norm_num) (Real.exp_pos 1).le]
      calc 3 * (starQ L : ℝ) ≤ Real.exp 2 * Real.exp (L / (500 * Real.log L)) := mul_le_mul h3 hfl_le (Nat.cast_nonneg _) (Real.exp_pos 2).le
        _ = Real.exp (L / (500 * Real.log L) + 2) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (L / 400) := Real.exp_le_exp.mpr h1
    exact ⟨hfl16, hlog_lo, hlog_hi, hPQ_exp, h3starQ⟩
  filter_upwards [hall21, hall20, hstar_log,
    eventually_log_floor_exp_rpow (a := 1999 / 2000) (by norm_num),
    eventually_rpow_le_mul_rpow (a := 7 / 10) (b := 1999 / 2000) (c := 1 / 2) (by norm_num) (by norm_num),
    eventually_rpow_le_mul_rpow (a := 3 / 320000) (b := 1 / 40000) (c := 1 / 16) (by norm_num) (by norm_num),
    eventually_rpow_mul_exp_neg_rpow_le_one (A := 1 / 10000) (a := 1 / 160000) (c := 1 / 2) (by norm_num) (by norm_num),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40000 by norm_num)).eventually (eventually_ge_atTop (32 : ℝ)),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 160000 by norm_num)).eventually (eventually_ge_atTop (8 : ℝ)),
    eventually_ge_atTop (100 : ℝ)] with L h21 h20 hstQ hstP hgapS hQ0 hP0 hL40k hL160k hL100
  have hL_pos : 0 < L := by linarith
  have h3Q20 : 3 * chainQ L 20 ≤ starP L := by
    have hB20 : chainExpB 20 ≤ 7 / 10 := (hExpAB 20 (Finset.mem_range.mpr (by omega))).2.1
    have hL20 : L ^ chainExpB 20 ≤ L ^ (1999 / 2000 : ℝ) / 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hB20).trans (by linarith)
    have hge4 : 4 ≤ L ^ (1999 / 2000 : ℝ) := by
      have h1 : (4 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
        have := Real.rpow_le_rpow (by norm_num) (by linarith : (16 : ℝ) ≤ L) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
          rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have h4exp : 3 * Real.exp (L ^ chainExpB 20) + 1 ≤ Real.exp (L ^ (1999 / 2000 : ℝ)) := by
      have h1 : Real.exp (L ^ chainExpB 20) ≤ Real.exp (L ^ (1999 / 2000 : ℝ) / 2) := Real.exp_le_exp.mpr hL20
      have h2 : (4 : ℝ) ≤ Real.exp (L ^ (1999 / 2000 : ℝ) / 2) := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          linarith [mul_le_mul h5 h5 (by norm_num) (Real.exp_pos 1).le]
        exact h4.trans (Real.exp_le_exp.mpr (by linarith))
      have hsq : Real.exp (L ^ (1999 / 2000 : ℝ) / 2) * Real.exp (L ^ (1999 / 2000 : ℝ) / 2) =
          Real.exp (L ^ (1999 / 2000 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      have h3 : 4 * Real.exp (L ^ (1999 / 2000 : ℝ) / 2) ≤ Real.exp (L ^ (1999 / 2000 : ℝ)) := by
        rw [← hsq]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      linarith
    have hle : ((3 * chainQ L 20 : ℕ) : ℝ) ≤ (starP L : ℝ) := by
      push_cast
      have hq : (chainQ L 20 : ℝ) ≤ Real.exp (L ^ chainExpB 20) := Nat.floor_le (Real.exp_pos (L ^ chainExpB 20)).le
      have hp : Real.exp (L ^ (1999 / 2000 : ℝ)) < (starP L : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp (L ^ (1999 / 2000 : ℝ)))
      linarith
    exact_mod_cast hle
  have hQ0_bd : 3 * (chainQ L 0 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
    have h1 : (chainQ L 0 : ℝ) ≤ Real.exp (L ^ (3 / 320000 : ℝ)) := by
      unfold chainQ; rw [hExpB0]; exact Nat.floor_le (Real.exp_pos _).le
    have h3 : (3 : ℝ) ≤ Real.exp ((1 / 16 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
      have hge2 : (2 : ℝ) ≤ (1 / 16 : ℝ) * L ^ (1 / 40000 : ℝ) := by linarith
      linarith [Real.add_one_le_exp ((1 / 16 : ℝ) * L ^ (1 / 40000 : ℝ))]
    calc 3 * (chainQ L 0 : ℝ) ≤ Real.exp ((1 / 16 : ℝ) * L ^ (1 / 40000 : ℝ)) * Real.exp (L ^ (3 / 320000 : ℝ)) :=
          mul_le_mul h3 h1 (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((1 / 16 : ℝ) * L ^ (1 / 40000 : ℝ) + L ^ (3 / 320000 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hP0_big : ⌊L ^ (1 / 10000 : ℝ)⌋₊ + 1 < chainP L 0 := by
    have hA0 : chainExpA 0 = 1 / 160000 := by unfold chainExpA; norm_num
    have h1 : L ^ (1 / 10000 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hP0 (Real.exp_pos ((1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ))).le
      rw [mul_assoc, ← Real.exp_add, show -(1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ) + (1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ) = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at hmul
      exact hmul
    have hge4 : (4 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ)) := by
      linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ))]
    have hsq : Real.exp ((1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ)) * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ)) =
        Real.exp (L ^ (1 / 160000 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hlt : (⌊L ^ (1 / 10000 : ℝ)⌋₊ : ℝ) + 2 < Real.exp (L ^ chainExpA 0) := by
      rw [hA0]
      have hfl := Nat.floor_le (show 0 ≤ L ^ (1 / 10000 : ℝ) by positivity)
      have h4m : 4 * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ)) ≤ Real.exp (L ^ (1 / 160000 : ℝ)) := by
        rw [← hsq]; exact mul_le_mul_of_nonneg_right hge4 (Real.exp_pos _).le
      linarith
    have hflP : Real.exp (L ^ chainExpA 0) < (chainP L 0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt_r : ((⌊L ^ (1 / 10000 : ℝ)⌋₊ + 1 : ℕ) : ℝ) < (chainP L 0 : ℝ) := by push_cast; linarith
    exact_mod_cast hlt_r
  have hDelta : 1 ≤ chainDelta L ∧ (chainDelta L : ℝ) ≤ 2 * L ^ (1 / 1000 : ℝ) := by
    have hge1 : 1 ≤ L ^ (1 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    refine ⟨Nat.le_ceil _ |> fun h => by exact_mod_cast (hge1.trans h), ?_⟩
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ L ^ (1 / 1000 : ℝ) by positivity)
    unfold chainDelta; linarith
  exact ⟨hL100, hP0_big, h21, h20,
    ⟨hstP.1, Nat.floor_mono (Real.exp_le_exp.mpr hstQ.2.2.2.1), h3Q20, hstP.2.1, hstP.2.2, hstQ.2.1, hstQ.2.2.1⟩,
    hQ0_bd, hstQ.2.2.2.2, hDelta⟩

/-- Concrete non-vacuity witness for `QuantProp1Chain`. -/
example : chainExpB 0 = 3 / 320000 :=
  chainExp_props.2.2.1

end BallotBessel.ShortExpSum
