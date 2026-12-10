/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PeriodicCombPart1C
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart3

/-!
# Track 3B — Homogeneous Resonant Bounds & `HarperMeasureModel.ofComb` (`T3B_PeriodicCombPart1D`)

1. Proves `HasCombResonantBound` for the two homogeneous bad-event block families:
   - `hasCombResonantBound_blockHomCoeff`: `blockHomCoeff P m c` with `D = m! * S^m` (`1 ≤ S`, `m ≤ p`).
   - `hasCombResonantBound_sqHomCoeff`: `sqHomCoeff P r c` with `D = r! * (2^{-m})^r` (`r ≤ 2^m < p`).
2. Instantiates `HarperMeasureModel.ofComb` (`k = 1`, `W = T₀ * (1 + log T₀ / M)`, `W_unw = T₀`)
   for the no-cap periodic-comb integral `∫_{T₀}^{2 T₀} (L_{T₀} / M) Φ_K(ξ, t) f(t) dt` uniformly
   over all `1 ≤ M ≤ T₀^{3/20}` and `T₀ ≥ combMinT0` satisfying `HarperLargeT 1 C_sl C_maj T₀`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1 HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Shared Elementary Factorial & Coprime Square Helpers -/

private lemma inv_sqrt_mul_factor {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    1 / Real.sqrt ((u * v : ℕ) : ℝ) =
      ((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ) *
        ((u : ℝ) ^ (-(3 / 4 : ℝ)) * (v : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hup : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hvp : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  rw [Nat.cast_mul, Real.sqrt_mul hup.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    Real.div_rpow hup.le hvp.le, div_eq_mul_inv (1 : ℝ), div_eq_mul_inv ((u : ℝ) ^ (1 / 4 : ℝ)),
    ← Real.rpow_neg hvp.le]
  have h1 : (u : ℝ) ^ (1 / 4 : ℝ) * (u : ℝ) ^ (-(3 / 4 : ℝ)) = ((u : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hup, ← Real.rpow_neg hup.le]; norm_num
  have h2 : (v : ℝ) ^ (-(1 / 4 : ℝ)) * (v : ℝ) ^ (-(1 / 4 : ℝ)) = ((v : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hvp, ← Real.rpow_neg hvp.le]; norm_num
  calc 1 * ((u : ℝ) ^ (1 / 2 : ℝ) * (v : ℝ) ^ (1 / 2 : ℝ))⁻¹
      = ((u : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((v : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [one_mul, mul_inv]
    _ = ((u : ℝ) ^ (1 / 4 : ℝ) * (u : ℝ) ^ (-(3 / 4 : ℝ))) *
          ((v : ℝ) ^ (-(1 / 4 : ℝ)) * (v : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [h1, h2]
    _ = _ := by ring

private lemma factorial_sq_div_le {m s : ℕ} (hs : s ≤ m) :
    ((Nat.factorial m : ℝ) ^ 2) / (Nat.factorial (m - s) : ℝ) ≤
      (Nat.factorial m : ℝ) * (m : ℝ) ^ s := by
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos (m - s))]
  have hnat : Nat.factorial m ≤ Nat.factorial (m - s) * m ^ s := by
    have hstep : ∀ k : ℕ, k ≤ m → Nat.factorial m ≤ Nat.factorial (m - k) * m ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k ≤ m := by omega
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        calc Nat.factorial m ≤ Nat.factorial (m - k) * m ^ k := ih hk'
          _ = (m - (k + 1) + 1) * Nat.factorial (m - (k + 1)) * m ^ k := by
              rw [hsub, Nat.factorial_succ]
          _ ≤ m * Nat.factorial (m - (k + 1)) * m ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          _ = Nat.factorial (m - (k + 1)) * m ^ (k + 1) := by rw [pow_succ]; ring
    exact hstep s hs
  have hcast : (Nat.factorial m : ℝ) ≤ (Nat.factorial (m - s) : ℝ) * (m : ℝ) ^ s := by exact_mod_cast hnat
  nlinarith [show (0 : ℝ) ≤ (Nat.factorial m : ℝ) by positivity]

private lemma inv_sqrt_mul_le_of_lower {u v : ℕ} {B : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hB : 0 < B) (huB : B ≤ (u : ℝ)) (hvB : B ≤ (v : ℝ)) :
    1 / Real.sqrt ((u * v : ℕ) : ℝ) ≤ ((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ) * B⁻¹ := by
  rw [inv_sqrt_mul_factor hu hv]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  have hvp : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  calc (u : ℝ) ^ (-(3 / 4 : ℝ)) * (v : ℝ) ^ (-(1 / 4 : ℝ))
      ≤ B ^ (-(3 / 4 : ℝ)) * B ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hB huB (by norm_num))
          (Real.rpow_le_rpow_of_nonpos hB hvB (by norm_num))
          (Real.rpow_nonneg hvp.le _) (Real.rpow_nonneg hB.le _)
    _ = B ^ (-1 : ℝ) := by rw [← Real.rpow_add hB]; norm_num
    _ = B⁻¹ := Real.rpow_neg_one B

private lemma coprime_mul_isSquare {d u v a b : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) (ha : d * u = a ^ 2) (hb : d * v = b ^ 2) :
    ∃ d₀ u₀ v₀ : ℕ, d = d₀ ^ 2 ∧ u = u₀ ^ 2 ∧ v = v₀ ^ 2 ∧
      a = d₀ * u₀ ∧ b = d₀ * v₀ := by
  have h_even_of_sq : ∀ n q : ℕ, n ≠ 0 → n = q ^ 2 → ∀ p : ℕ, 2 ∣ n.factorization p := by
    intro n q _ rfl p
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; exact dvd_mul_right 2 _
  have hd0 : d ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  have hdu0 : d * u ≠ 0 := mul_ne_zero hd0 hu0
  have hdv0 : d * v ≠ 0 := mul_ne_zero hd0 hv0
  have hev_d : ∀ p : ℕ, 2 ∣ d.factorization p := fun p => by
    have h1 : 2 ∣ d.factorization p + u.factorization p := by
      have := h_even_of_sq (d * u) a hdu0 ha p
      rwa [Nat.factorization_mul hd0 hu0, Finsupp.coe_add, Pi.add_apply] at this
    have h2 : 2 ∣ d.factorization p + v.factorization p := by
      have := h_even_of_sq (d * v) b hdv0 hb p
      rwa [Nat.factorization_mul hd0 hv0, Finsupp.coe_add, Pi.add_apply] at this
    by_cases hup : u.factorization p = 0
    · simpa [hup] using h1
    · have hvp : v.factorization p = 0 := by
        by_contra hvne
        have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors (Nat.support_factorization u ▸ Finsupp.mem_support_iff.mpr hup)
        have hpd : p ∣ Nat.gcd u v := Nat.dvd_gcd (Nat.dvd_of_factorization_pos hup) (Nat.dvd_of_factorization_pos hvne)
        rw [hcop.gcd_eq_one] at hpd; exact hp_pr.ne_one (Nat.dvd_one.mp hpd)
      simpa [hvp] using h2
  have hev_u : ∀ p : ℕ, 2 ∣ u.factorization p := fun p => by
    have h1 : 2 ∣ d.factorization p + u.factorization p := by
      have := h_even_of_sq (d * u) a hdu0 ha p
      rwa [Nat.factorization_mul hd0 hu0, Finsupp.coe_add, Pi.add_apply] at this
    exact (Nat.dvd_add_right (hev_d p)).mp h1
  have hev_v : ∀ p : ℕ, 2 ∣ v.factorization p := fun p => by
    have h2 : 2 ∣ d.factorization p + v.factorization p := by
      have := h_even_of_sq (d * v) b hdv0 hb p
      rwa [Nat.factorization_mul hd0 hv0, Finsupp.coe_add, Pi.add_apply] at this
    exact (Nat.dvd_add_right (hev_d p)).mp h2
  have hmk : ∀ n : ℕ, n ≠ 0 → (∀ p, 2 ∣ n.factorization p) → ∃ r : ℕ, n = r ^ 2 := fun n hn0 hev => by
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    rw [← Finset.prod_pow]
    have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      simpa [Finsupp.prod, Nat.support_factorization] using h
    refine hfac.symm.trans (Finset.prod_congr rfl fun p _ => ?_)
    rw [← pow_mul, Nat.div_mul_cancel (hev p)]
  obtain ⟨d₀, hd₀⟩ := hmk d hd0 hev_d
  obtain ⟨u₀, hu₀⟩ := hmk u hu0 hev_u
  obtain ⟨v₀, hv₀⟩ := hmk v hv0 hev_v
  have ha_eq : a = d₀ * u₀ := by
    have hsq : a ^ 2 = (d₀ * u₀) ^ 2 := by rw [← ha, hd₀, hu₀, mul_pow]
    have := congrArg Nat.sqrt hsq
    simpa [sq, Nat.sqrt_eq] using this
  have hb_eq : b = d₀ * v₀ := by
    have hsq : b ^ 2 = (d₀ * v₀) ^ 2 := by rw [← hb, hd₀, hv₀, mul_pow]
    have := congrArg Nat.sqrt hsq
    simpa [sq, Nat.sqrt_eq] using this
  exact ⟨d₀, u₀, v₀, hd₀, hu₀, hv₀, ha_eq, hb_eq⟩

/-! ## 2. `HasCombResonantBound` for `blockHomCoeff` and `sqHomCoeff` -/

/-- `blockHomCoeff P m c` satisfies `HasCombResonantBound` with `D = m! * S^m` whenever
`‖c p‖ ≤ 1`, `∑_{p ∈ P} ‖c p‖² / p ≤ S` (`1 ≤ S`), and every `p ∈ P` satisfies `m ≤ p`. -/
theorem hasCombResonantBound_blockHomCoeff {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {m X : ℕ} {c : ℕ → ℂ} {S : ℝ} (hS1 : 1 ≤ S)
    (hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ m → n ≤ X)
    (hc : ∀ p ∈ P, ‖c p‖ ≤ 1)
    (hP_lo : ∀ p ∈ P, (m : ℝ) ≤ (p : ℝ))
    (hsum : ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) ≤ S) :
    HasCombResonantBound X (blockHomCoeff P m c) ((Nat.factorial m : ℝ) * S ^ m) := by
  have hS0 : 0 ≤ S := by linarith
  have hdiag : dirichletPolyDiag X (blockHomCoeff P m c) ≤ (Nat.factorial m : ℝ) * S ^ m :=
    (dirichletPolyDiag_blockHom_le hP m X c hX).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum m)
        (Nat.cast_nonneg _))
  refine ⟨by positivity, hdiag, fun u v hu hv _ => ?_⟩
  by_cases huv : isSmoothOn P u ∧ isSmoothOn P v ∧
      u.primeFactorsList.length = v.primeFactorsList.length ∧ u.primeFactorsList.length ≤ m
  · rcases huv with ⟨hsm_u, hsm_v, hlen_eq, hs_le⟩
    set s := u.primeFactorsList.length
    have hpow_uv : 1 / Real.sqrt ((u * v : ℕ) : ℝ) ≤
        ((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ) * ((m : ℝ) ^ s)⁻¹ := by
      by_cases hs0 : s = 0
      · rw [hs0, pow_zero, inv_one, mul_one]; exact inv_sqrt_mul_le_rpow_quarter hu hv
      · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        exact inv_sqrt_mul_le_of_lower hu hv (pow_pos hm_pos s)
          (smooth_pow_le_cast hm_pos.le hP_lo hsm_u)
          (by rw [hlen_eq]; exact smooth_pow_le_cast hm_pos.le hP_lo hsm_v)
    have hsum_d :
        ∑ d ∈ Finset.Icc 1 X, ‖blockHomCoeff P m c (d * u)‖ * ‖blockHomCoeff P m c (d * v)‖ / (d : ℝ) ≤
          ((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (m - s) : ℝ) ^ 2) *
            dirichletPolyDiag X (blockHomCoeff P (m - s) c) := by
      unfold dirichletPolyDiag; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      by_cases hcond : isSmoothOn P (d * u) ∧ (d * u).primeFactorsList.length = m
      · have hdu_len : (d * u).primeFactorsList.length = d.primeFactorsList.length + s := by
          simpa [s, List.length_append] using
            (Nat.perm_primeFactorsList_mul (by omega : d ≠ 0) (by omega : u ≠ 0)).length_eq
        have hdv_len : (d * v).primeFactorsList.length = m := by
          have := (Nat.perm_primeFactorsList_mul (by omega : d ≠ 0) (by omega : v ≠ 0)).length_eq
          simp only [List.length_append] at this; omega
        have hsm_d : isSmoothOn P d := isSmoothOn_dvd hd1 (dvd_mul_right d u) hcond.1
        have hcond_d : isSmoothOn P d ∧ d.primeFactorsList.length = m - s := ⟨hsm_d, by omega⟩
        have hcond_v : isSmoothOn P (d * v) ∧ (d * v).primeFactorsList.length = m :=
          ⟨by simpa only [Finset.union_idempotent] using isSmoothOn_mul hsm_d hsm_v, hdv_len⟩
        unfold blockHomCoeff
        simp only [hcond, hcond_v, hcond_d, and_self, ↓reduceIte, norm_mul, Complex.norm_natCast,
          Complex.norm_real, Real.norm_of_nonneg (multNu_pos _).le]
        rw [multPow_mul_eq c hd1 hu, multPow_mul_eq c hd1 hv, norm_mul, norm_mul]
        have hfac_ne : (Nat.factorial (m - s) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hu_le : ‖multPow c d‖ * ‖multPow c u‖ * multNu (d * u) ≤ ‖multPow c d‖ * multNu d :=
          mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (norm_multPow_le_one hc hsm_u))
            (multNu_mul_le hd1 hu) (multNu_pos _).le (norm_nonneg _)
        have hv_le : ‖multPow c d‖ * ‖multPow c v‖ * multNu (d * v) ≤ ‖multPow c d‖ * multNu d :=
          mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (norm_multPow_le_one hc hsm_v))
            (multNu_mul_le hd1 hv) (multNu_pos _).le (norm_nonneg _)
        have hprod_le :
            (Nat.factorial m : ℝ) * (‖multPow c d‖ * ‖multPow c u‖) * multNu (d * u) *
              ((Nat.factorial m : ℝ) * (‖multPow c d‖ * ‖multPow c v‖) * multNu (d * v)) ≤
            (Nat.factorial m : ℝ) ^ 2 * (‖multPow c d‖ * multNu d) ^ 2 := by
          have h1 : (‖multPow c d‖ * ‖multPow c u‖ * multNu (d * u)) *
              (‖multPow c d‖ * ‖multPow c v‖ * multNu (d * v)) ≤ (‖multPow c d‖ * multNu d) ^ 2 := by
            rw [sq]
            exact mul_le_mul hu_le hv_le
              (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (multNu_pos _).le)
              (mul_nonneg (norm_nonneg _) (multNu_pos _).le)
          nlinarith [sq_nonneg (Nat.factorial m : ℝ)]
        have hrhs : (Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (m - s) : ℝ) ^ 2 *
            (((Nat.factorial (m - s) : ℝ) * ‖multPow c d‖ * multNu d) ^ 2 / (d : ℝ)) =
            (Nat.factorial m : ℝ) ^ 2 * (‖multPow c d‖ * multNu d) ^ 2 / (d : ℝ) := by
          field_simp [hfac_ne]
        rw [hrhs]; exact div_le_div_of_nonneg_right hprod_le (Nat.cast_nonneg d)
      · unfold blockHomCoeff; simp only [hcond, ↓reduceIte, norm_zero, zero_mul, zero_div]; positivity
    have hdiag_ms : dirichletPolyDiag X (blockHomCoeff P (m - s) c) ≤
        (Nat.factorial (m - s) : ℝ) * S ^ (m - s) :=
      (dirichletPolyDiag_blockHom_le hP (m - s) X c fun n hn hl => hX n hn (hl.trans (Nat.sub_le m s))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum _)
          (Nat.cast_nonneg _))
    have hS_mono : S ^ (m - s) ≤ S ^ m := pow_le_pow_right₀ hS1 (Nat.sub_le m s)
    calc ∑ d ∈ Finset.Icc 1 X,
          ‖blockHomCoeff P m c (d * u)‖ * ‖blockHomCoeff P m c (d * v)‖ /
            ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ))
        = (1 / Real.sqrt ((u * v : ℕ) : ℝ)) *
            ∑ d ∈ Finset.Icc 1 X, ‖blockHomCoeff P m c (d * u)‖ * ‖blockHomCoeff P m c (d * v)‖ / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ) * ((m : ℝ) ^ s)⁻¹) *
            (((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (m - s) : ℝ) ^ 2) *
              ((Nat.factorial (m - s) : ℝ) * S ^ (m - s))) :=
          mul_le_mul hpow_uv (hsum_d.trans (mul_le_mul_of_nonneg_left hdiag_ms (by positivity)))
            (Finset.sum_nonneg fun _ _ => by positivity)
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))
      _ = ((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ) *
            (((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (m - s) : ℝ)) * ((m : ℝ) ^ s)⁻¹ * S ^ (m - s)) := by
          have hne : (Nat.factorial (m - s) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
          field_simp [hne]
      _ ≤ ((u : ℝ) / (v : ℝ)) ^ (1 / 4 : ℝ) * ((Nat.factorial m : ℝ) * S ^ m) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
          by_cases hs0 : s = 0
          · rw [hs0, Nat.sub_zero, pow_zero, inv_one, mul_one]
            have hne : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
            have hsq : (Nat.factorial m : ℝ) ^ 2 / (Nat.factorial m : ℝ) = (Nat.factorial m : ℝ) := by
              field_simp [hne]
            rw [hsq]
          · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
            have h1 : ((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (m - s) : ℝ)) * ((m : ℝ) ^ s)⁻¹ ≤
                (Nat.factorial m : ℝ) := by
              calc _ ≤ ((Nat.factorial m : ℝ) * (m : ℝ) ^ s) * ((m : ℝ) ^ s)⁻¹ :=
                    mul_le_mul_of_nonneg_right (factorial_sq_div_le hs_le) (by positivity)
                _ = (Nat.factorial m : ℝ) := by field_simp [(pow_pos hm_pos s).ne']
            exact mul_le_mul h1 hS_mono (pow_nonneg hS0 _) (Nat.cast_nonneg _)
  · have h0 : ∑ d ∈ Finset.Icc 1 X,
        ‖blockHomCoeff P m c (d * u)‖ * ‖blockHomCoeff P m c (d * v)‖ /
          ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun d hd => by
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        by_cases h1 : blockHomCoeff P m c (d * u) = 0
        · simp [h1]
        · by_cases h2 : blockHomCoeff P m c (d * v) = 0
          · simp [h2]
          · exfalso; apply huv
            have hcu : isSmoothOn P (d * u) ∧ (d * u).primeFactorsList.length = m := by
              by_contra hn; exact h1 (by unfold blockHomCoeff; simp [hn])
            have hcv : isSmoothOn P (d * v) ∧ (d * v).primeFactorsList.length = m := by
              by_contra hn; exact h2 (by unfold blockHomCoeff; simp [hn])
            have hlu := (Nat.perm_primeFactorsList_mul (by omega : d ≠ 0) (by omega : u ≠ 0)).length_eq
            have hlv := (Nat.perm_primeFactorsList_mul (by omega : d ≠ 0) (by omega : v ≠ 0)).length_eq
            simp only [List.length_append] at hlu hlv
            exact ⟨isSmoothOn_dvd hu (dvd_mul_left u d) hcu.1,
              isSmoothOn_dvd hv (dvd_mul_left v d) hcv.1, by omega, by omega⟩
    rw [h0]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)

/-- `sqHomCoeff P r c` satisfies `HasCombResonantBound` with `D = r! * (2^{-m})^r` whenever
`‖c p‖ ≤ 1`, `∑_{p ∈ P} ‖c p‖² / p² ≤ 2^{-m}`, `(r : ℝ) ≤ 2^m`, and every `p ∈ P` has `2^m ≤ p`. -/
theorem hasCombResonantBound_sqHomCoeff {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {r m X : ℕ} {c : ℕ → ℂ}
    (hX : ∀ q : ℕ, isSmoothOn P q → q.primeFactorsList.length ≤ r → q ^ 2 ≤ X)
    (hc : ∀ p ∈ P, ‖c p‖ ≤ 1)
    (hr_le : (r : ℝ) ≤ (2 : ℝ) ^ m)
    (hP_lo : ∀ p ∈ P, (2 : ℝ) ^ m ≤ (p : ℝ))
    (hsum : ∑ p ∈ P, ‖c p‖ ^ 2 / ((p ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ))) :
    HasCombResonantBound X (sqHomCoeff P r c)
      ((Nat.factorial r : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ r) := by
  set S := (2 : ℝ) ^ (-(m : ℝ))
  have hS_pos : 0 < S := Real.rpow_pos_of_pos (by norm_num) _
  have hsum' : ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) ^ 2 ≤ S := by simpa [Nat.cast_pow] using hsum
  have hdiag : dirichletPolyDiag X (sqHomCoeff P r c) ≤ (Nat.factorial r : ℝ) * S ^ r :=
    (dirichletPolyDiag_sqHom_le hP r X c hX).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum' r)
        (Nat.cast_nonneg _))
  refine ⟨by positivity, hdiag, fun u v hu hv hcop => ?_⟩
  by_cases huv : ∃ u₀ v₀ : ℕ, u = u₀ ^ 2 ∧ v = v₀ ^ 2 ∧ isSmoothOn P u₀ ∧ isSmoothOn P v₀ ∧
      u₀.primeFactorsList.length = v₀.primeFactorsList.length ∧ u₀.primeFactorsList.length ≤ r
  · rcases huv with ⟨u₀, v₀, rfl, rfl, hsm_u, hsm_v, hlen_eq, hs_le⟩
    set s := u₀.primeFactorsList.length
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpow_uv : 1 / Real.sqrt ((u₀ ^ 2 * v₀ ^ 2 : ℕ) : ℝ) ≤
        (((u₀ ^ 2 : ℕ) : ℝ) / ((v₀ ^ 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) * (((2 : ℝ) ^ m) ^ (2 * s))⁻¹ := by
      have hu0_ge : ((2 : ℝ) ^ m) ^ s ≤ (u₀ : ℝ) := smooth_pow_le_cast h2m_pos.le hP_lo hsm_u
      have hv0_ge : ((2 : ℝ) ^ m) ^ s ≤ (v₀ : ℝ) := by
        rw [hlen_eq]; exact smooth_pow_le_cast h2m_pos.le hP_lo hsm_v
      have hu_ge : ((2 : ℝ) ^ m) ^ (2 * s) ≤ ((u₀ ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, mul_comm 2 s, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hu0_ge 2
      have hv_ge : ((2 : ℝ) ^ m) ^ (2 * s) ≤ ((v₀ ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, mul_comm 2 s, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hv0_ge 2
      exact inv_sqrt_mul_le_of_lower hu hv (pow_pos h2m_pos (2 * s)) hu_ge hv_ge
    have hsum_d :
        ∑ d ∈ Finset.Icc 1 X, ‖sqHomCoeff P r c (d * u₀ ^ 2)‖ * ‖sqHomCoeff P r c (d * v₀ ^ 2)‖ / (d : ℝ) ≤
          ((Nat.factorial r : ℝ) ^ 2 / (Nat.factorial (r - s) : ℝ) ^ 2) *
            dirichletPolyDiag X (sqHomCoeff P (r - s) c) := by
      unfold dirichletPolyDiag; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      by_cases hcond : (∃ a : ℕ, d * u₀ ^ 2 = a ^ 2 ∧ isSmoothOn P a ∧ a.primeFactorsList.length = r) ∧
          (∃ b : ℕ, d * v₀ ^ 2 = b ^ 2 ∧ isSmoothOn P b ∧ b.primeFactorsList.length = r)
      · rcases hcond with ⟨⟨a, ha_eq, ha_sm, ha_len⟩, ⟨b, hb_eq, hb_sm, hb_len⟩⟩
        obtain ⟨d₀, u₁, v₁, hd₀, hu₁, hv₁, rfl, rfl⟩ := coprime_mul_isSquare hd1 hu hv hcop ha_eq hb_eq
        have hu1_eq : u₁ = u₀ := by
          have := congrArg Nat.sqrt hu₁.symm; simpa [sq, Nat.sqrt_eq] using this
        have hv1_eq : v₁ = v₀ := by
          have := congrArg Nat.sqrt hv₁.symm; simpa [sq, Nat.sqrt_eq] using this
        subst u₁; subst v₁
        have hd0_1 : 1 ≤ d₀ := by
          by_contra h0
          have hd0z : d₀ = 0 := by omega
          subst hd0z; simp at hd₀; omega
        have hsm_d : isSmoothOn P d₀ := isSmoothOn_dvd hd0_1 (dvd_mul_right d₀ u₀) ha_sm
        have hd0_len : d₀.primeFactorsList.length = r - s := by
          have := (Nat.perm_primeFactorsList_mul (by omega : d₀ ≠ 0) (by have := hsm_u.1; omega : u₀ ≠ 0)).length_eq
          simp only [List.length_append] at this; omega
        have hcond_u : ∃ q : ℕ, d * u₀ ^ 2 = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = r :=
          ⟨d₀ * u₀, ha_eq, ha_sm, ha_len⟩
        have hcond_v : ∃ q : ℕ, d * v₀ ^ 2 = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = r :=
          ⟨d₀ * v₀, hb_eq, hb_sm, hb_len⟩
        have hcond_d : ∃ q : ℕ, d = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = r - s :=
          ⟨d₀, hd₀, hsm_d, hd0_len⟩
        have hsq_u : Nat.sqrt (d * u₀ ^ 2) = d₀ * u₀ := by rw [ha_eq, sq]; exact Nat.sqrt_eq _
        have hsq_v : Nat.sqrt (d * v₀ ^ 2) = d₀ * v₀ := by rw [hb_eq, sq]; exact Nat.sqrt_eq _
        have hsq_d : Nat.sqrt d = d₀ := by rw [hd₀, sq]; exact Nat.sqrt_eq _
        unfold sqHomCoeff
        simp only [hcond_u, hcond_v, hcond_d, ↓reduceIte, hsq_u, hsq_v, hsq_d, norm_mul,
          Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (multNu_pos _).le]
        rw [multPow_mul_eq c hd0_1 hsm_u.1, multPow_mul_eq c hd0_1 hsm_v.1, norm_mul, norm_mul]
        have hfac_ne : (Nat.factorial (r - s) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hu_le : ‖multPow c d₀‖ * ‖multPow c u₀‖ * multNu (d₀ * u₀) ≤ ‖multPow c d₀‖ * multNu d₀ :=
          mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (norm_multPow_le_one hc hsm_u))
            (multNu_mul_le hd0_1 hsm_u.1) (multNu_pos _).le (norm_nonneg _)
        have hv_le : ‖multPow c d₀‖ * ‖multPow c v₀‖ * multNu (d₀ * v₀) ≤ ‖multPow c d₀‖ * multNu d₀ :=
          mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (norm_multPow_le_one hc hsm_v))
            (multNu_mul_le hd0_1 hsm_v.1) (multNu_pos _).le (norm_nonneg _)
        have hprod_le :
            (Nat.factorial r : ℝ) * (‖multPow c d₀‖ * ‖multPow c u₀‖) * multNu (d₀ * u₀) *
              ((Nat.factorial r : ℝ) * (‖multPow c d₀‖ * ‖multPow c v₀‖) * multNu (d₀ * v₀)) ≤
            (Nat.factorial r : ℝ) ^ 2 * (‖multPow c d₀‖ * multNu d₀) ^ 2 := by
          have h1 : (‖multPow c d₀‖ * ‖multPow c u₀‖ * multNu (d₀ * u₀)) *
              (‖multPow c d₀‖ * ‖multPow c v₀‖ * multNu (d₀ * v₀)) ≤ (‖multPow c d₀‖ * multNu d₀) ^ 2 := by
            rw [sq]
            exact mul_le_mul hu_le hv_le
              (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (multNu_pos _).le)
              (mul_nonneg (norm_nonneg _) (multNu_pos _).le)
          nlinarith [sq_nonneg (Nat.factorial r : ℝ)]
        have hrhs : (Nat.factorial r : ℝ) ^ 2 / (Nat.factorial (r - s) : ℝ) ^ 2 *
            (((Nat.factorial (r - s) : ℝ) * ‖multPow c d₀‖ * multNu d₀) ^ 2 / (d : ℝ)) =
            (Nat.factorial r : ℝ) ^ 2 * (‖multPow c d₀‖ * multNu d₀) ^ 2 / (d : ℝ) := by
          field_simp [hfac_ne]
        rw [hrhs]; exact div_le_div_of_nonneg_right hprod_le (Nat.cast_nonneg d)
      · rw [not_and_or] at hcond
        rcases hcond with h1 | h2
        · unfold sqHomCoeff; simp only [h1, ↓reduceIte, norm_zero, zero_mul, zero_div]; positivity
        · unfold sqHomCoeff; simp only [h2, ↓reduceIte, norm_zero, mul_zero, zero_div]; positivity
    have hdiag_rs : dirichletPolyDiag X (sqHomCoeff P (r - s) c) ≤
        (Nat.factorial (r - s) : ℝ) * S ^ (r - s) :=
      (dirichletPolyDiag_sqHom_le hP (r - s) X c fun q hq hl => hX q hq (hl.trans (Nat.sub_le r s))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum' _)
          (Nat.cast_nonneg _))
    have hpow_S : (r : ℝ) ^ s * (((2 : ℝ) ^ m) ^ (2 * s))⁻¹ ≤ S ^ s := by
      have hS_eq : S = ((2 : ℝ) ^ m)⁻¹ := by
        simp only [S]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [hS_eq, inv_pow, two_mul, pow_add, mul_inv]
      have h1 : (r : ℝ) ^ s ≤ ((2 : ℝ) ^ m) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le s
      calc (r : ℝ) ^ s * ((((2 : ℝ) ^ m) ^ s)⁻¹ * (((2 : ℝ) ^ m) ^ s)⁻¹)
          ≤ ((2 : ℝ) ^ m) ^ s * ((((2 : ℝ) ^ m) ^ s)⁻¹ * (((2 : ℝ) ^ m) ^ s)⁻¹) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (((2 : ℝ) ^ m) ^ s)⁻¹ := by field_simp [(pow_pos h2m_pos s).ne']
    calc ∑ d ∈ Finset.Icc 1 X,
          ‖sqHomCoeff P r c (d * u₀ ^ 2)‖ * ‖sqHomCoeff P r c (d * v₀ ^ 2)‖ /
            ((d : ℝ) * Real.sqrt ((u₀ ^ 2 * v₀ ^ 2 : ℕ) : ℝ))
        = (1 / Real.sqrt ((u₀ ^ 2 * v₀ ^ 2 : ℕ) : ℝ)) *
            ∑ d ∈ Finset.Icc 1 X, ‖sqHomCoeff P r c (d * u₀ ^ 2)‖ * ‖sqHomCoeff P r c (d * v₀ ^ 2)‖ / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ ((((u₀ ^ 2 : ℕ) : ℝ) / ((v₀ ^ 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) * (((2 : ℝ) ^ m) ^ (2 * s))⁻¹) *
            (((Nat.factorial r : ℝ) ^ 2 / (Nat.factorial (r - s) : ℝ) ^ 2) *
              ((Nat.factorial (r - s) : ℝ) * S ^ (r - s))) :=
          mul_le_mul hpow_uv (hsum_d.trans (mul_le_mul_of_nonneg_left hdiag_rs (by positivity)))
            (Finset.sum_nonneg fun _ _ => by positivity)
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))
      _ = (((u₀ ^ 2 : ℕ) : ℝ) / ((v₀ ^ 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) *
            (((Nat.factorial r : ℝ) ^ 2 / (Nat.factorial (r - s) : ℝ)) * (((2 : ℝ) ^ m) ^ (2 * s))⁻¹ * S ^ (r - s)) := by
          have hne : (Nat.factorial (r - s) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
          field_simp [hne]
      _ ≤ (((u₀ ^ 2 : ℕ) : ℝ) / ((v₀ ^ 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) * ((Nat.factorial r : ℝ) * S ^ r) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
          calc ((Nat.factorial r : ℝ) ^ 2 / (Nat.factorial (r - s) : ℝ)) * (((2 : ℝ) ^ m) ^ (2 * s))⁻¹ * S ^ (r - s)
              ≤ ((Nat.factorial r : ℝ) * (r : ℝ) ^ s) * (((2 : ℝ) ^ m) ^ (2 * s))⁻¹ * S ^ (r - s) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (factorial_sq_div_le hs_le) (by positivity)) (by positivity)
            _ = (Nat.factorial r : ℝ) * ((r : ℝ) ^ s * (((2 : ℝ) ^ m) ^ (2 * s))⁻¹) * S ^ (r - s) := by ring
            _ ≤ (Nat.factorial r : ℝ) * S ^ s * S ^ (r - s) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_S (Nat.cast_nonneg _)) (by positivity)
            _ = (Nat.factorial r : ℝ) * (S ^ s * S ^ (r - s)) := by ring
            _ = (Nat.factorial r : ℝ) * S ^ r := by rw [← pow_add, Nat.add_sub_of_le hs_le]
  · have h0 : ∑ d ∈ Finset.Icc 1 X,
        ‖sqHomCoeff P r c (d * u)‖ * ‖sqHomCoeff P r c (d * v)‖ /
          ((d : ℝ) * Real.sqrt ((u * v : ℕ) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun d hd => by
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        by_cases h1 : sqHomCoeff P r c (d * u) = 0
        · simp [h1]
        · by_cases h2 : sqHomCoeff P r c (d * v) = 0
          · simp [h2]
          · exfalso; apply huv
            have hcu : ∃ a : ℕ, d * u = a ^ 2 ∧ isSmoothOn P a ∧ a.primeFactorsList.length = r := by
              by_contra hn; exact h1 (by unfold sqHomCoeff; simp [hn])
            have hcv : ∃ b : ℕ, d * v = b ^ 2 ∧ isSmoothOn P b ∧ b.primeFactorsList.length = r := by
              by_contra hn; exact h2 (by unfold sqHomCoeff; simp [hn])
            rcases hcu with ⟨a, ha_eq, ha_sm, ha_len⟩
            rcases hcv with ⟨b, hb_eq, hb_sm, hb_len⟩
            obtain ⟨d₀, u₀, v₀, hd₀, hu₀, hv₀, rfl, rfl⟩ := coprime_mul_isSquare hd1 hu hv hcop ha_eq hb_eq
            have hd0_1 : 1 ≤ d₀ := by
              by_contra h0; have hz : d₀ = 0 := by omega
              subst hz; simp at hd₀; omega
            have hu0_1 : 1 ≤ u₀ := by
              by_contra h0; have hz : u₀ = 0 := by omega
              subst hz; simp at hu₀; omega
            have hv0_1 : 1 ≤ v₀ := by
              by_contra h0; have hz : v₀ = 0 := by omega
              subst hz; simp at hv₀; omega
            have hlu := (Nat.perm_primeFactorsList_mul (by omega : d₀ ≠ 0) (by omega : u₀ ≠ 0)).length_eq
            have hlv := (Nat.perm_primeFactorsList_mul (by omega : d₀ ≠ 0) (by omega : v₀ ≠ 0)).length_eq
            simp only [List.length_append] at hlu hlv
            exact ⟨u₀, v₀, hu₀, hv₀, isSmoothOn_dvd hu0_1 (dvd_mul_left u₀ d₀) ha_sm,
              isSmoothOn_dvd hv0_1 (dvd_mul_left v₀ d₀) hb_sm, by omega, by omega⟩
    rw [h0]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `hasCombResonantBound_blockHomCoeff` instantiates at `P = ∅, m = 0, X = 1`. -/
example : HasCombResonantBound 1 (blockHomCoeff ∅ 0 (fun _ => 0)) ((Nat.factorial 0 : ℝ) * (1 : ℝ) ^ 0) :=
  hasCombResonantBound_blockHomCoeff (fun _ h => absurd h (Finset.notMem_empty _)) le_rfl
    (fun n hn hl => by
      have : n = 1 := by
        have := Nat.prod_primeFactorsList (by have := hn.1; omega : n ≠ 0)
        rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)] at this; simpa using this.symm
      omega)
    (fun _ h => absurd h (Finset.notMem_empty _))
    (fun _ h => absurd h (Finset.notMem_empty _)) (by simp)

end HardGapBarrier1.HarperComb
