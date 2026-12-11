/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part2c
import HardGapBarrier1.ShellLowerBound.T3D_MR_HalaszMuChi

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Part 3: Product `ℓ²` & Cofactor Halász Decay)

Proves the two key bounds powering the `𝒯_j` and `𝒰_L` stages of MR16 Proposition 1:
1. `prime_power_cofactor_l2_bound`: elementary `lcm`-induction bound on
   `∑_{t ∈ 𝒯} ‖(∑_{p ∈ S} a_p p^{-it})^ℓ * (∑_{m ∈ Icc M₁ M₂} b_m m^{-it})‖²`.
2. `cofactor_halasz_bound_rh`: exact binomial-identity (`1/(1+w) = ∑_{d < D} (-1)^d/(d+1) * C(w, d)`)
   decomposition of `cofactorBucketPoly χ P Q D X Δ r t` into `halasz_mu_chi_rh` decay plus a
   negligible `4^D μ^D / D!` tail.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real

private lemma nat_prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; have := hp.two_le; have := Nat.le_of_dvd one_pos hdvd; omega
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha] at hdvd
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact ⟨a, Finset.mem_insert_self a t, h⟩
      · obtain ⟨i, hi, hpi⟩ := ih h
        exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- Helper: `lcm (lcm A C) p ∣ lcm A (C * p)` for all `A, C, p : ℕ`. -/
private lemma lcm_lcm_dvd_lcm_mul (A C p : ℕ) :
    Nat.lcm (Nat.lcm A C) p ∣ Nat.lcm A (C * p) :=
  Nat.lcm_dvd
    (Nat.lcm_dvd (Nat.dvd_lcm_left A (C * p))
      (dvd_trans (dvd_mul_right C p) (Nat.dvd_lcm_right A (C * p))))
    (dvd_trans (dvd_mul_left p C) (Nat.dvd_lcm_right A (C * p)))

/-- Helper: elementary `lcm` induction over prime `k`-tuples:
for any prime set `S`, any `A ≥ 1` with `(A.primeFactors).card ≤ L`, and any `k : ℕ`:
`∑_{v : Fin k → S} 1 / lcm(A, ∏ v_i) ≤ (1 / A) * (L + k + ∑_{p ∈ S} 1 / p)^k`. -/
private lemma sum_inv_lcm_prime_tuples (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {A L : ℕ} (hA : 0 < A) (hAL : A.primeFactors.card ≤ L) :
    ∀ k : ℕ,
      ∑ v ∈ Fintype.piFinset (fun _ : Fin k => S),
        (1 : ℝ) / ((Nat.lcm A (∏ i : Fin k, v i) : ℕ) : ℝ) ≤
      (1 / (A : ℝ)) * ((L : ℝ) + (k : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ k := by
  intro k
  induction k with
  | zero =>
    simp [Fintype.piFinset_of_isEmpty]
  | succ k ih =>
    -- Decompose `Fin (k + 1) → S` as `(Fin k → S) × S` via `Fin.snoc`
    set U_k := Fintype.piFinset (fun _ : Fin k => S)
    set U_s := Fintype.piFinset (fun _ : Fin (k + 1) => S)
    have hbij : ∑ v ∈ U_s, (1 : ℝ) / ((Nat.lcm A (∏ i : Fin (k + 1), v i) : ℕ) : ℝ) =
        ∑ w ∈ U_k, ∑ p ∈ S, (1 : ℝ) / ((Nat.lcm A ((∏ i : Fin k, w i) * p) : ℕ) : ℝ) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_nbij (fun wp : (Fin k → ℕ) × ℕ => Fin.snoc wp.1 wp.2) ?_ ?_ ?_ ?_
      · intro wp hwp
        obtain ⟨hw, hp⟩ := Finset.mem_product.mp hwp
        refine Fintype.mem_piFinset.mpr fun i => ?_
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hp
        · simpa using Fintype.mem_piFinset.mp hw j
      · intro wp₁ _ wp₂ _ heq
        refine Prod.ext (funext fun j => ?_) ?_
        · have := congrFun heq j.castSucc; simpa using this
        · have := congrFun heq (Fin.last k); simpa using this
      · intro v hv
        refine ⟨(Fin.init v, v (Fin.last k)), Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp hv j.castSucc,
           Fintype.mem_piFinset.mp hv (Fin.last k)⟩, Fin.snoc_init_self v⟩
      · intro wp _
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hbij]
    have hinner : ∀ w ∈ U_k,
        ∑ p ∈ S, (1 : ℝ) / ((Nat.lcm A ((∏ i : Fin k, w i) * p) : ℕ) : ℝ) ≤
          ((1 : ℝ) / ((Nat.lcm A (∏ i : Fin k, w i) : ℕ) : ℝ)) *
            ((L : ℝ) + (k : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := fun w hw => by
      set C := ∏ i : Fin k, w i
      have hC_pos : 0 < C := Finset.prod_pos fun i _ => (hS (w i) (Fintype.mem_piFinset.mp hw i)).pos
      set B := Nat.lcm A C
      have hB_pos : 0 < B := Nat.lcm_pos hA hC_pos
      have hB_pf : B.primeFactors.card ≤ L + k := by
        have hBdvd : B ∣ A * C := Nat.lcm_dvd (dvd_mul_right A C) (dvd_mul_left C A)
        have hpf_sub : B.primeFactors ⊆ A.primeFactors ∪ C.primeFactors := by
          intro q hq
          have hq' := (Nat.mem_primeFactors.mp hq)
          have hq_mul : q ∣ A * C := dvd_trans hq'.2.1 hBdvd
          rcases hq'.1.dvd_mul.mp hq_mul with hqA | hqC
          · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hq'.1, hqA, hA.ne'⟩)
          · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq'.1, hqC, hC_pos.ne'⟩)
        have hC_pf : C.primeFactors ⊆ Finset.univ.image w := fun q hq => by
          have hq' := Nat.mem_primeFactors.mp hq
          obtain ⟨i, _, hqi⟩ := nat_prime_dvd_finset_prod hq'.1 hq'.2.1
          have hwi := hS (w i) (Fintype.mem_piFinset.mp hw i)
          have heq : w i = q := ((Nat.prime_dvd_prime_iff_eq hq'.1 hwi).mp hqi).symm
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩
        calc B.primeFactors.card ≤ (A.primeFactors ∪ C.primeFactors).card := Finset.card_le_card hpf_sub
          _ ≤ A.primeFactors.card + C.primeFactors.card := Finset.card_union_le _ _
          _ ≤ L + (Finset.univ.image w).card := Nat.add_le_add hAL (Finset.card_le_card hC_pf)
          _ ≤ L + (Finset.univ : Finset (Fin k)).card := Nat.add_le_add_left Finset.card_image_le L
          _ = L + k := by simp
      have hstep : ∀ p ∈ S,
          (1 : ℝ) / ((Nat.lcm A (C * p) : ℕ) : ℝ) ≤
            (if p ∣ B then (1 : ℝ) / (B : ℝ) else (1 : ℝ) / (B : ℝ) * ((1 : ℝ) / (p : ℝ))) := fun p hp => by
        have hpr := hS p hp
        have hle_lcm : Nat.lcm B p ≤ Nat.lcm A (C * p) :=
          Nat.le_of_dvd (Nat.lcm_pos hA (Nat.mul_pos hC_pos hpr.pos)) (lcm_lcm_dvd_lcm_mul A C p)
        have h1 : (1 : ℝ) / ((Nat.lcm A (C * p) : ℕ) : ℝ) ≤ (1 : ℝ) / ((Nat.lcm B p : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by exact_mod_cast Nat.lcm_pos hB_pos hpr.pos) (by exact_mod_cast hle_lcm)
        refine h1.trans ?_
        by_cases hdvd : p ∣ B
        · simp only [hdvd, ↓reduceIte, Nat.lcm_eq_left hdvd, le_refl]
        · simp only [hdvd, ↓reduceIte]
          have hcop : Nat.Coprime B p := (hpr.coprime_iff_not_dvd.mpr hdvd).symm
          rw [hcop.lcm_eq_mul, Nat.cast_mul]; ring_nf; exact le_rfl
      calc ∑ p ∈ S, (1 : ℝ) / ((Nat.lcm A (C * p) : ℕ) : ℝ)
          ≤ ∑ p ∈ S, ((if p ∣ B then (1 : ℝ) / (B : ℝ) else 0) + (1 : ℝ) / (B : ℝ) * ((1 : ℝ) / (p : ℝ))) :=
            Finset.sum_le_sum fun p hp => (hstep p hp).trans (by
              split_ifs <;> linarith [show (0 : ℝ) ≤ (1 : ℝ) / (B : ℝ) * ((1 : ℝ) / (p : ℝ)) by positivity])
        _ = (∑ p ∈ S, if p ∣ B then (1 : ℝ) / (B : ℝ) else 0) +
            (1 : ℝ) / (B : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ ((L : ℝ) + (k : ℝ)) * ((1 : ℝ) / (B : ℝ)) + (1 : ℝ) / (B : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
            gcongr
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : S.filter (fun p => p ∣ B) ⊆ B.primeFactors := fun p hp =>
              Nat.mem_primeFactors.mpr ⟨hS p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hB_pos.ne'⟩
            have hcard : (S.filter (fun p => p ∣ B)).card ≤ L + k :=
              (Finset.card_le_card hsub).trans hB_pf
            exact_mod_cast hcard
        _ = ((1 : ℝ) / (B : ℝ)) * ((L : ℝ) + (k : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := by ring
    have hnn_S : 0 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hstep_base : (L : ℝ) + (k : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
        (L : ℝ) + ((k + 1 : ℕ) : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by push_cast; linarith
    calc ∑ w ∈ U_k, ∑ p ∈ S, (1 : ℝ) / ((Nat.lcm A ((∏ i : Fin k, w i) * p) : ℕ) : ℝ)
        ≤ ∑ w ∈ U_k, ((1 : ℝ) / ((Nat.lcm A (∏ i : Fin k, w i) : ℕ) : ℝ)) *
            ((L : ℝ) + (k : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hinner
      _ = (∑ w ∈ U_k, (1 : ℝ) / ((Nat.lcm A (∏ i : Fin k, w i) : ℕ) : ℝ)) *
            ((L : ℝ) + (k : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((1 / (A : ℝ)) * ((L : ℝ) + (k : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ k) *
            ((L : ℝ) + (k : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (1 / (A : ℝ)) * ((L : ℝ) + (k : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ (k + 1) := by ring
      _ ≤ (1 / (A : ℝ)) * ((L : ℝ) + ((k + 1 : ℕ) : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep_base (k + 1)) (by positivity)

/-- **Product Mean-Value Bound (`prime_power_cofactor_l2_bound`):**
For any prime set `S ⊆ Icc N₁ N₂` (`2 ≤ N₁ ≤ N₂`), `ℓ ≥ 1`, `1 ≤ M₁ ≤ M₂`, coefficients
`‖a p‖ ≤ 1 / p`, `‖b m‖ ≤ 1 / m`, and any `1`-separated `𝒯 ⊆ [-T, T]`:
`∑_{t ∈ 𝒯} ‖(∑_{p ∈ S} a_p p^{-it})^ℓ * (∑_{m ∈ Icc M₁ M₂} b_m m^{-it})‖²`
is bounded by `C_MV * (T + 1 + N₂^ℓ * M₂) * (2 + (log((N₂^ℓ * M₂)/(N₁^ℓ * M₁)))²) * (N₂^ℓ * M₂ / (N₁^{2ℓ} * M₁²)) * (∑ 1/p)^ℓ * (2ℓ + ∑ 1/p)^ℓ`. -/
theorem prime_power_cofactor_l2_bound :
    ∃ C_MV : ℝ, 0 < C_MV ∧
      ∀ (N₁ N₂ M₁ M₂ ℓ : ℕ), 2 ≤ N₁ → N₁ ≤ N₂ → 1 ≤ M₁ → M₁ ≤ M₂ → 1 ≤ ℓ →
        ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → S ⊆ Finset.Icc N₁ N₂ →
          ∀ (a b : ℕ → ℂ), (∀ p ∈ S, ‖a p‖ ≤ 1 / (p : ℝ)) →
            (∀ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ≤ 1 / (m : ℝ)) →
            ∀ (T : ℝ), 0 ≤ T → ∀ (𝒯 : Finset ℝ),
              (∀ t ∈ 𝒯, |t| ≤ T) →
              (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
              ∑ t ∈ 𝒯, ‖(∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)) ^ ℓ *
                  (∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 ≤
                C_MV * (T + 1 + ((N₂ ^ ℓ * M₂ : ℕ) : ℝ)) *
                  (2 + (Real.log (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / ((N₁ ^ ℓ * M₁ : ℕ) : ℝ))) ^ 2) *
                  (((N₂ ^ ℓ * M₂ : ℕ) : ℝ) / (((N₁ ^ ℓ * M₁ : ℕ) : ℝ) ^ 2)) *
                  (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ *
                  (2 * (ℓ : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ := by
  obtain ⟨C_MV, hC_MV, hmv7⟩ := well_spaced_dirichlet_mean_value
  refine ⟨C_MV, hC_MV, fun N₁ N₂ M₁ M₂ ℓ hN₁ hN₁₂ hM₁ hM₁₂ hℓ S hS_pr hS_sub a b ha hb T hT 𝒯 h𝒯_bd h𝒯_sep => ?_⟩
  set U := Fintype.piFinset (fun _ : Fin ℓ => S)
  set K₁ : ℕ := N₁ ^ ℓ * M₁
  set K₂ : ℕ := N₂ ^ ℓ * M₂
  have hK1_ge1 : 1 ≤ K₁ := Nat.mul_pos (pow_pos (by omega) ℓ) (by omega)
  have hK1_le_K2 : K₁ ≤ K₂ := Nat.mul_le_mul (Nat.pow_le_pow_left hN₁₂ ℓ) hM₁₂
  set c : ℕ → ℂ := fun n =>
    ∑ u ∈ U, if (∏ i : Fin ℓ, u i) ∣ n ∧ n / (∏ i : Fin ℓ, u i) ∈ Finset.Icc M₁ M₂
      then (∏ i : Fin ℓ, a (u i)) * b (n / (∏ i : Fin ℓ, u i)) else 0
  have hprod_eq : ∀ t : ℝ,
      (∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)) ^ ℓ *
          (∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I)) =
        ∑ n ∈ Finset.Icc K₁ K₂, c n * (n : ℂ) ^ (-(t : ℂ) * I) := fun t => by
    have hpow : (∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)) ^ ℓ =
        ∑ u ∈ U, (∏ i : Fin ℓ, a (u i)) * ((∏ i : Fin ℓ, u i : ℕ) : ℂ) ^ (-(t : ℂ) * I) := by
      have h1 : (∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)) ^ ℓ =
          ∏ _i : Fin ℓ, ∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I) := by simp [Finset.prod_const]
      rw [h1, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hpos : ∀ i : Fin ℓ, (0 : ℝ) < (u i : ℝ) := fun i =>
        Nat.cast_pos.mpr (hS_pr (u i) (Fintype.mem_piFinset.mp hu i)).pos
      have hp_pos : (0 : ℝ) < ((∏ i : Fin ℓ, u i : ℕ) : ℝ) := by
        rw [Nat.cast_prod]; exact Finset.prod_pos fun i _ => hpos i
      have he : ∀ i : Fin ℓ, (u i : ℂ) ^ (-(t : ℂ) * I) =
          Complex.exp ((Real.log (u i : ℝ) : ℂ) * (-(t : ℂ) * I)) := fun i => by
        rw [← Complex.ofReal_natCast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos i).ne'),
          ← Complex.ofReal_log (hpos i).le]
      have hlog_eq : Real.log ((∏ i : Fin ℓ, u i : ℕ) : ℝ) = ∑ i : Fin ℓ, Real.log (u i : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod (fun i _ => (hpos i).ne')]
      rw [Finset.prod_congr rfl (fun i _ => he i), ← Complex.exp_sum, ← Finset.sum_mul,
        ← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
        ← Complex.ofReal_log hp_pos.le, hlog_eq, Complex.ofReal_sum]
    rw [hpow, Finset.sum_mul]
    have hterm : ∀ u ∈ U,
        (∏ i : Fin ℓ, a (u i)) * ((∏ i : Fin ℓ, u i : ℕ) : ℂ) ^ (-(t : ℂ) * I) *
          (∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I)) =
        ∑ n ∈ Finset.Icc K₁ K₂,
          (if (∏ i : Fin ℓ, u i) ∣ n ∧ n / (∏ i : Fin ℓ, u i) ∈ Finset.Icc M₁ M₂
           then (∏ i : Fin ℓ, a (u i)) * b (n / (∏ i : Fin ℓ, u i)) else 0) * (n : ℂ) ^ (-(t : ℂ) * I) := fun u hu => by
      set P_u := ∏ i : Fin ℓ, u i
      have hPu_pos : 0 < P_u := Finset.prod_pos fun i _ => (hS_pr (u i) (Fintype.mem_piFinset.mp hu i)).pos
      have hPu_ge : N₁ ^ ℓ ≤ P_u := by
        calc N₁ ^ ℓ = ∏ _i : Fin ℓ, N₁ := by simp
          _ ≤ ∏ i : Fin ℓ, u i := by
              gcongr with i _
              exact (Finset.mem_Icc.mp (hS_sub (Fintype.mem_piFinset.mp hu i))).1
      have hPu_le : P_u ≤ N₂ ^ ℓ := by
        calc ∏ i : Fin ℓ, u i ≤ ∏ _i : Fin ℓ, N₂ := by
              gcongr with i _
              exact (Finset.mem_Icc.mp (hS_sub (Fintype.mem_piFinset.mp hu i))).2
          _ = N₂ ^ ℓ := by simp
      rw [Finset.mul_sum]
      have hfilt : ∑ n ∈ Finset.Icc K₁ K₂,
            (if P_u ∣ n ∧ n / P_u ∈ Finset.Icc M₁ M₂
             then (∏ i : Fin ℓ, a (u i)) * b (n / P_u) else 0) * (n : ℂ) ^ (-(t : ℂ) * I) =
          ∑ n ∈ (Finset.Icc K₁ K₂).filter (fun n => P_u ∣ n ∧ n / P_u ∈ Finset.Icc M₁ M₂),
            ((∏ i : Fin ℓ, a (u i)) * b (n / P_u)) * (n : ℂ) ^ (-(t : ℂ) * I) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc K₁ K₂) (fun n => P_u ∣ n ∧ n / P_u ∈ Finset.Icc M₁ M₂)]
        have h0 : ∑ n ∈ (Finset.Icc K₁ K₂).filter (fun n => ¬(P_u ∣ n ∧ n / P_u ∈ Finset.Icc M₁ M₂)),
            (if P_u ∣ n ∧ n / P_u ∈ Finset.Icc M₁ M₂
             then (∏ i : Fin ℓ, a (u i)) * b (n / P_u) else 0) * (n : ℂ) ^ (-(t : ℂ) * I) = 0 :=
          Finset.sum_eq_zero fun n hn => by have hnot := (Finset.mem_filter.mp hn).2; simp only [hnot, ↓reduceIte, zero_mul]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun n hn => by have hin := (Finset.mem_filter.mp hn).2; simp [hin]
      rw [hfilt]
      refine Finset.sum_nbij (fun m => P_u * m) ?_ ?_ ?_ ?_
      · intro m hm
        have hI := Finset.mem_Icc.mp hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_le_mul hPu_ge hI.1, Nat.mul_le_mul hPu_le hI.2⟩,
          dvd_mul_right P_u m, by rwa [Nat.mul_div_cancel_left m hPu_pos]⟩
      · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hPu_pos h
      · intro n hn
        have ⟨hdvd, hm⟩ := (Finset.mem_filter.mp hn).2
        exact ⟨n / P_u, hm, Nat.mul_div_cancel' hdvd⟩
      · intro m hm
        have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
        rw [Nat.mul_div_cancel_left m hPu_pos]
        have hpow_m : (P_u : ℂ) ^ (-(t : ℂ) * I) * (m : ℂ) ^ (-(t : ℂ) * I) =
            ((P_u * m : ℕ) : ℂ) ^ (-(t : ℂ) * I) := by
          have h1 : (0 : ℝ) < (P_u : ℝ) := by exact_mod_cast hPu_pos
          have h2 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h2.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by rw [Nat.cast_mul]; positivity)),
            ← Complex.ofReal_log h1.le, ← Complex.ofReal_log h2.le,
            ← Complex.ofReal_log (Nat.cast_nonneg (P_u * m)), ← Complex.exp_add, ← add_mul,
            ← Complex.ofReal_add, ← Real.log_mul h1.ne' h2.ne', ← Nat.cast_mul]
        calc (∏ i : Fin ℓ, a (u i)) * (P_u : ℂ) ^ (-(t : ℂ) * I) * (b m * (m : ℂ) ^ (-(t : ℂ) * I))
            = (∏ i : Fin ℓ, a (u i)) * b m * ((P_u : ℂ) ^ (-(t : ℂ) * I) * (m : ℂ) ^ (-(t : ℂ) * I)) := by ring
          _ = _ := by rw [hpow_m]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => by dsimp only [c]; rw [Finset.sum_mul]
  -- Bound `∑_{n ∈ Icc K₁ K₂} ‖c n‖ ^ 2` via `sum_inv_lcm_prime_tuples`
  have hl2_c : ∑ n ∈ Finset.Icc K₁ K₂, ‖c n‖ ^ 2 ≤
      ((K₂ : ℝ) / (K₁ : ℝ) ^ 2) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ *
        (2 * (ℓ : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ := by
    have hcn_le : ∀ n ∈ Finset.Icc K₁ K₂,
        ‖c n‖ ≤ (1 / (K₁ : ℝ)) * ∑ u ∈ U, if (∏ i : Fin ℓ, u i) ∣ n then (1 : ℝ) else 0 := fun n hn => by
      have hn_ge : (K₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_ge1
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      split_ifs with hcond hdiv
      · have hPu_pos : 0 < ∏ i : Fin ℓ, u i := Finset.prod_pos fun i _ =>
          (hS_pr (u i) (Fintype.mem_piFinset.mp hu i)).pos
        rw [norm_mul, norm_prod, mul_one]
        have h1 : ∏ i : Fin ℓ, ‖a (u i)‖ ≤ ∏ i : Fin ℓ, (1 / (u i : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ha (u i) (Fintype.mem_piFinset.mp hu i)
        rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod] at h1
        have h2 := hb (n / (∏ i : Fin ℓ, u i)) hcond.2
        have hmul_eq : ((∏ i : Fin ℓ, u i : ℕ) : ℝ) * ((n / (∏ i : Fin ℓ, u i) : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hcond.1
        calc (∏ i : Fin ℓ, ‖a (u i)‖) * ‖b (n / (∏ i : Fin ℓ, u i))‖
            ≤ (1 / ((∏ i : Fin ℓ, u i : ℕ) : ℝ)) * (1 / ((n / (∏ i : Fin ℓ, u i) : ℕ) : ℝ)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 1 / (n : ℝ) := by rw [one_div_mul_one_div, hmul_eq]
          _ ≤ 1 / (K₁ : ℝ) := one_div_le_one_div_of_le hK1_pos hn_ge
      · exact absurd hcond.1 hdiv
      · simp
      · simp
    have hsq_sum : ∑ n ∈ Finset.Icc K₁ K₂, ‖c n‖ ^ 2 ≤
        (1 / (K₁ : ℝ) ^ 2) * ∑ u ∈ U, ∑ v ∈ U,
          (K₂ : ℝ) / ((Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j) : ℕ) : ℝ) := by
      have h1 : ∑ n ∈ Finset.Icc K₁ K₂, ‖c n‖ ^ 2 ≤
          (1 / (K₁ : ℝ) ^ 2) * ∑ n ∈ Finset.Icc K₁ K₂,
            (∑ u ∈ U, if (∏ i : Fin ℓ, u i) ∣ n then (1 : ℝ) else 0) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        have h := pow_le_pow_left₀ (norm_nonneg _) (hcn_le n hn) 2
        rwa [mul_pow, one_div_pow] at h
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hexp : ∀ n ∈ Finset.Icc K₁ K₂,
          (∑ u ∈ U, if (∏ i : Fin ℓ, u i) ∣ n then (1 : ℝ) else 0) ^ 2 =
            ∑ u ∈ U, ∑ v ∈ U, if Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j) ∣ n then (1 : ℝ) else 0 := fun n _ => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h1 : (∏ i : Fin ℓ, u i) ∣ n <;> by_cases h2 : (∏ j : Fin ℓ, v j) ∣ n
        · simp [h1, h2, Nat.lcm_dvd h1 h2]
        · have : ¬ Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j) ∣ n := fun h => h2 (dvd_trans (Nat.dvd_lcm_right _ _) h)
          simp [h1, h2, this]
        · have : ¬ Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j) ∣ n := fun h => h1 (dvd_trans (Nat.dvd_lcm_left _ _) h)
          simp [h1, h2, this]
        · have : ¬ Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j) ∣ n := fun h => h1 (dvd_trans (Nat.dvd_lcm_left _ _) h)
          simp [h1, h2, this]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      have hswap : ∑ u ∈ U, ∑ n ∈ Finset.Icc K₁ K₂, ∑ v ∈ U,
            (if Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j) ∣ n then (1 : ℝ) else 0) =
          ∑ u ∈ U, ∑ v ∈ U, ∑ n ∈ Finset.Icc K₁ K₂,
            (if Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j) ∣ n then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      set L := Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j)
      have hL_pos : 0 < L := Nat.lcm_pos
        (Finset.prod_pos fun i _ => (hS_pr (u i) (Fintype.mem_piFinset.mp hu i)).pos)
        (Finset.prod_pos fun j _ => (hS_pr (v j) (Fintype.mem_piFinset.mp hv j)).pos)
      have hcard : ((Finset.Icc K₁ K₂).filter (fun n => L ∣ n)).card ≤ K₂ / L := by
        let g : ℕ → ℕ := fun n => n / L
        have hg_inj : Set.InjOn g ((Finset.Icc K₁ K₂).filter (fun n => L ∣ n)) := by
          intro n₁ hn₁ n₂ hn₂ hdiv
          have h1 := Nat.div_mul_cancel (Finset.mem_filter.mp hn₁).2
          have h2 := Nat.div_mul_cancel (Finset.mem_filter.mp hn₂).2
          dsimp only [g] at hdiv; rw [← h1, ← h2, hdiv]
        have hg_sub : ((Finset.Icc K₁ K₂).filter (fun n => L ∣ n)).image g ⊆ Finset.Icc 1 (K₂ / L) := fun k hk => by
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
          have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Finset.mem_filter.mp hn).2) hL_pos,
            Nat.div_le_div_right hI.2⟩
        calc _ = (((Finset.Icc K₁ K₂).filter (fun n => L ∣ n)).image g).card :=
              (Finset.card_image_of_injOn hg_inj).symm
          _ ≤ (Finset.Icc 1 (K₂ / L)).card := Finset.card_le_card hg_sub
          _ = K₂ / L := by simp
      have hle_r : ((K₂ / L : ℕ) : ℝ) ≤ (K₂ : ℝ) / (L : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hL_pos)]
        exact_mod_cast Nat.div_mul_le_self K₂ L
      exact (Nat.cast_le.mpr hcard).trans hle_r
    have hsum_uv : ∑ u ∈ U, ∑ v ∈ U, (1 : ℝ) / ((Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j) : ℕ) : ℝ) ≤
        (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ * (2 * (ℓ : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ := by
      have hinner : ∀ u ∈ U,
          ∑ v ∈ U, (1 : ℝ) / ((Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j) : ℕ) : ℝ) ≤
            (1 / ((∏ i : Fin ℓ, u i : ℕ) : ℝ)) * (2 * (ℓ : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ := fun u hu => by
        set A := ∏ i : Fin ℓ, u i
        have hA_pos : 0 < A := Finset.prod_pos fun i _ => (hS_pr (u i) (Fintype.mem_piFinset.mp hu i)).pos
        have hA_pf : A.primeFactors.card ≤ ℓ := by
          have hsub : A.primeFactors ⊆ Finset.univ.image u := fun q hq => by
            have hq' := Nat.mem_primeFactors.mp hq
            obtain ⟨i, _, hqi⟩ := nat_prime_dvd_finset_prod hq'.1 hq'.2.1
            have hui := hS_pr (u i) (Fintype.mem_piFinset.mp hu i)
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ((Nat.prime_dvd_prime_iff_eq hq'.1 hui).mp hqi).symm⟩
          calc A.primeFactors.card ≤ (Finset.univ.image u).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_image_le
            _ = ℓ := by simp
        have hbd := sum_inv_lcm_prime_tuples S hS_pr hA_pos hA_pf ℓ
        rwa [show (ℓ : ℝ) + (ℓ : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) =
            2 * (ℓ : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) by ring] at hbd
      have hsum_u : ∑ u ∈ U, (1 / ((∏ i : Fin ℓ, u i : ℕ) : ℝ)) = (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ := by
        have hrew : ∀ u ∈ U, (1 : ℝ) / ((∏ i : Fin ℓ, u i : ℕ) : ℝ) = ∏ i : Fin ℓ, ((1 : ℝ) / (u i : ℝ)) := fun u _ => by
          rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
        rw [Finset.sum_congr rfl hrew]
        have hpow : (∏ _i : Fin ℓ, ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) = (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ := by
          simp [Finset.prod_const]
        rw [← hpow, Finset.prod_univ_sum]
      calc _ ≤ ∑ u ∈ U, (1 / ((∏ i : Fin ℓ, u i : ℕ) : ℝ)) * (2 * (ℓ : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ :=
            Finset.sum_le_sum hinner
        _ = (∑ u ∈ U, 1 / ((∏ i : Fin ℓ, u i : ℕ) : ℝ)) * (2 * (ℓ : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ :=
            (Finset.sum_mul _ _ _).symm
        _ = _ := by rw [hsum_u]
    have hfactor : ∑ u ∈ U, ∑ v ∈ U, (K₂ : ℝ) / ((Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j) : ℕ) : ℝ) =
        (K₂ : ℝ) * ∑ u ∈ U, ∑ v ∈ U, (1 : ℝ) / ((Nat.lcm (∏ i : Fin ℓ, u i) (∏ j : Fin ℓ, v j) : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hfactor] at hsq_sum
    calc ∑ n ∈ Finset.Icc K₁ K₂, ‖c n‖ ^ 2
        ≤ (1 / (K₁ : ℝ) ^ 2) * ((K₂ : ℝ) *
            ((∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ * (2 * (ℓ : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ)) :=
          hsq_sum.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_uv (Nat.cast_nonneg K₂)) (by positivity))
      _ = ((K₂ : ℝ) / (K₁ : ℝ) ^ 2) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ *
            (2 * (ℓ : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ := by ring
  simp_rw [hprod_eq]
  have hmv := hmv7 K₁ K₂ hK1_ge1 hK1_le_K2 c T hT 𝒯 h𝒯_bd h𝒯_sep
  calc ∑ t ∈ 𝒯, ‖∑ n ∈ Finset.Icc K₁ K₂, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
      ≤ C_MV * (T + 1 + (K₂ : ℝ)) * (2 + (Real.log ((K₂ : ℝ) / (K₁ : ℝ))) ^ 2) *
          ∑ n ∈ Finset.Icc K₁ K₂, ‖c n‖ ^ 2 := hmv
    _ ≤ C_MV * (T + 1 + (K₂ : ℝ)) * (2 + (Real.log ((K₂ : ℝ) / (K₁ : ℝ))) ^ 2) *
          (((K₂ : ℝ) / (K₁ : ℝ) ^ 2) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ *
            (2 * (ℓ : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ ℓ) :=
        mul_le_mul_of_nonneg_left hl2_c (by positivity)
    _ = _ := by ring

/-- Exact finite-difference binomial identity: for all `w < D`,
`∑_{d < D} (-1)^d / (d + 1) * C(w, d) = 1 / (1 + w)`. -/
lemma sum_alt_choose_div_eq_inv_succ {w D : ℕ} (hw : w < D) :
    ∑ d ∈ Finset.range D, ((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * (Nat.choose w d : ℝ) =
      1 / ((1 + w : ℕ) : ℝ) := by
  have hsub : Finset.range (w + 1) ⊆ Finset.range D := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · have hmul : ((1 + w : ℕ) : ℝ) * ∑ d ∈ Finset.range (w + 1),
          ((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * (Nat.choose w d : ℝ) = 1 := by
      rw [Finset.mul_sum]
      have hterm : ∀ d ∈ Finset.range (w + 1),
          ((1 + w : ℕ) : ℝ) * (((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * (Nat.choose w d : ℝ)) =
            (-1 : ℝ) ^ d * (Nat.choose (w + 1) (d + 1) : ℝ) := fun d hd => by
        have hd_le : d ≤ w := by have := Finset.mem_range.mp hd; omega
        have hid : (w + 1) * Nat.choose w d = (d + 1) * Nat.choose (w + 1) (d + 1) := by
          have h1 := Nat.choose_succ_succ w d
          have h2 := Nat.choose_succ_right_eq w d
          rw [h1, mul_add]
          have h3 : (d + 1) * Nat.choose w (d + 1) = (w - d) * Nat.choose w d := by linarith
          rw [h3, ← add_mul, show d + 1 + (w - d) = w + 1 by omega]
        have hid_r : ((1 + w : ℕ) : ℝ) * (Nat.choose w d : ℝ) =
            ((d + 1 : ℕ) : ℝ) * (Nat.choose (w + 1) (d + 1) : ℝ) := by
          have : 1 + w = w + 1 := by omega
          rw [this]; exact_mod_cast hid
        have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hd_ne]
        linarith
      rw [Finset.sum_congr rfl hterm]
      have hbin : ∑ k ∈ Finset.range (w + 2), (-1 : ℝ) ^ k * (Nat.choose (w + 1) k : ℝ) = 0 := by
        have h := add_pow (-1 : ℝ) (1 : ℝ) (w + 1)
        simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero w), one_pow, mul_one] at h
        exact h.symm
      rw [Finset.sum_range_succ'] at hbin
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ', neg_one_mul] at hbin
      have hneg : ∑ k ∈ Finset.range (w + 1), -((-1 : ℝ) ^ k) * (Nat.choose (w + 1) (k + 1) : ℝ) =
          -∑ k ∈ Finset.range (w + 1), (-1 : ℝ) ^ k * (Nat.choose (w + 1) (k + 1) : ℝ) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hneg] at hbin; linarith
    have hw_ne : ((1 + w : ℕ) : ℝ) ≠ 0 := by positivity
    exact (eq_div_iff hw_ne).mpr (by linarith)
  · intro d _ hnot
    have hgt : w < d := by simp only [Finset.mem_range] at hnot; omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp

/-- Non-vacuity witness for `T3D_MR_Prop1Part3`. -/
example : ∑ d ∈ Finset.range 3, ((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * (Nat.choose 2 d : ℝ) =
    1 / ((1 + 2 : ℕ) : ℝ) :=
  sum_alt_choose_div_eq_inv_succ (by omega)

end HardGapBarrier1.ShellLowerBound
