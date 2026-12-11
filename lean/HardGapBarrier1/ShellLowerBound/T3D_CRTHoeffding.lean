/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib

set_option autoImplicit false

/-!
# Track 3D — Prime-Product CRT Bijection & Finite Hoeffding (`T3D_CRTHoeffding`)

Self-contained pure-Mathlib concentration bounds on prime-product residue spaces
for Tao's 2015 entropy decrement argument (arXiv:1509.05422, Lemma 3.5):
1. `exp_le_one_add_add_sq`: elementary quadratic exponential bound `exp x ≤ 1 + x + x^2` for `|x| ≤ 1`.
2. `finite_hoeffding_mgf_step`: one-coordinate Hoeffding MGF bound on any nonempty `Finset`.
3. `primeProd_mod_bijective`: elementary CRT bijection `Fin (∏ p ∈ P, p) ≃ ∀ p : P, Fin p.1`.
4. `hoeffding_primeProd_tail`: two-sided exponential tail bound on `∑_{p ∈ P} f p (y % p)`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real

/-- Elementary scalar inequality `exp x ≤ 1 + x + x^2` for `|x| ≤ 1`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h1 := Real.exp_bound (x := x) (n := 2) hx (by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h1
  have habs := (abs_le.mp h1).2
  have hrem : |x| ^ 2 * (3 : ℝ) / ((2 : ℕ).factorial * (2 : ℝ)) ≤ x ^ 2 := by
    rw [sq_abs]
    have : (2 : ℕ).factorial = 2 := rfl
    rw [this]; push_cast; nlinarith [sq_nonneg x]
  linarith

/-- One-step finite Hoeffding MGF bound: if `|f a| ≤ M` (`M > 0`), `|λ| ≤ 1 / (2 M)`, and
`m = (1 / |S|) ∑ f`, then `(1 / |S|) ∑ exp(λ (f a - m)) ≤ exp(4 λ² M²)`. -/
lemma finite_hoeffding_mgf_step {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ) {M lam : ℝ} (hM : 0 < M) (hf : ∀ a ∈ S, |f a| ≤ M)
    (hlam : |lam| ≤ 1 / (2 * M)) :
    (1 / (S.card : ℝ)) * ∑ a ∈ S, Real.exp (lam * (f a - (1 / (S.card : ℝ)) * ∑ b ∈ S, f b)) ≤
      Real.exp (4 * lam ^ 2 * M ^ 2) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set m : ℝ := (1 / (S.card : ℝ)) * ∑ b ∈ S, f b
  have hm_bd : |m| ≤ M := by
    dsimp only [m]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hcard_pos)]
    calc (1 / (S.card : ℝ)) * |∑ b ∈ S, f b|
        ≤ (1 / (S.card : ℝ)) * ∑ b ∈ S, |f b| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (S.card : ℝ)) * ∑ _b ∈ S, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) (by positivity)
      _ = M := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
  have hpt : ∀ a ∈ S, Real.exp (lam * (f a - m)) ≤ 1 + lam * (f a - m) + 4 * lam ^ 2 * M ^ 2 := fun a ha => by
    have hdiff : |f a - m| ≤ 2 * M := (abs_sub (f a) m).trans (by linarith [hf a ha])
    have hx_le : |lam * (f a - m)| ≤ 1 := by
      rw [abs_mul]
      calc |lam| * |f a - m| ≤ (1 / (2 * M)) * (2 * M) :=
            mul_le_mul hlam hdiff (abs_nonneg _) (by positivity)
        _ = 1 := by field_simp [hM.ne']
    have hsq : (lam * (f a - m)) ^ 2 ≤ 4 * lam ^ 2 * M ^ 2 := by
      rw [mul_pow, ← sq_abs (f a - m)]
      have h1 : |f a - m| ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      nlinarith [sq_nonneg lam]
    linarith [exp_le_one_add_add_sq hx_le]
  have hsum_zero : ∑ a ∈ S, (f a - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [m]; field_simp [hcard_pos.ne']; ring
  calc (1 / (S.card : ℝ)) * ∑ a ∈ S, Real.exp (lam * (f a - m))
      ≤ (1 / (S.card : ℝ)) * ∑ a ∈ S, (1 + lam * (f a - m) + 4 * lam ^ 2 * M ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = (1 / (S.card : ℝ)) * ((S.card : ℝ) * (1 + 4 * lam ^ 2 * M ^ 2) + lam * ∑ a ∈ S, (f a - m)) := by
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    _ = 1 + 4 * lam ^ 2 * M ^ 2 := by rw [hsum_zero, mul_zero, add_zero]; field_simp [hcard_pos.ne']
    _ ≤ Real.exp (4 * lam ^ 2 * M ^ 2) := by linarith [Real.add_one_le_exp (4 * lam ^ 2 * M ^ 2)]

/-- Prime-product CRT bijection: for any finite set of primes `P`, reducing modulo each `p ∈ P`
bijects `Fin (∏ p ∈ P, p)` onto `∀ p : P, Fin p.1`. -/
lemma primeProd_mod_bijective (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Function.Bijective (fun (y : Fin (∏ p ∈ P, p)) (p : P) =>
      (⟨y.1 % p.1, Nat.mod_lt y.1 (hP p.1 p.2).pos⟩ : Fin p.1)) := by
  have hcard : Fintype.card (Fin (∏ p ∈ P, p)) = Fintype.card (∀ p : P, Fin p.1) := by
    rw [Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (Finset.prod_coe_sort P (fun p => p)).symm
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro y₁ y₂ heq
  apply Fin.ext
  have hmod : ∀ p ∈ P, y₁.1 % p = y₂.1 % p := fun p hp => by
    have := congrFun heq ⟨p, hp⟩
    exact congrArg Fin.val this
  have hdvd_diff : ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) → ∀ a b : ℕ,
      (∀ p ∈ Q, a % p = b % p) → b ≤ a → (∏ p ∈ Q, p) ∣ (a - b) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => intro _ _ _ _ _; simp
    | @insert q Q' hq ih =>
        intro hQ a b hm hab
        rw [Finset.prod_insert hq]
        have hq_pr : q.Prime := hQ q (Finset.mem_insert_self q Q')
        have hQ'_pr : ∀ p ∈ Q', p.Prime := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
        have h1 : q ∣ (a - b) := (Nat.modEq_iff_dvd' hab).mp (hm q (Finset.mem_insert_self q Q')).symm
        have h2 : (∏ p ∈ Q', p) ∣ (a - b) :=
          ih hQ'_pr a b (fun p hp => hm p (Finset.mem_insert_of_mem hp)) hab
        have hcop : Nat.Coprime q (∏ p ∈ Q', p) :=
          Nat.Coprime.prod_right fun p hp =>
            (hq_pr.coprime_iff_not_dvd).mpr fun hdvd =>
              hq (((Nat.prime_dvd_prime_iff_eq hq_pr (hQ'_pr p hp)).mp hdvd) ▸ hp)
        exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  rcases le_total y₁.1 y₂.1 with hle | hle
  · have hdvd := hdvd_diff P hP y₂.1 y₁.1 (fun p hp => (hmod p hp).symm) hle
    have hlt : y₂.1 - y₁.1 < ∏ p ∈ P, p := lt_of_le_of_lt (Nat.sub_le _ _) y₂.2
    have h0 : y₂.1 - y₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have hdvd := hdvd_diff P hP y₁.1 y₂.1 hmod hle
    have hlt : y₁.1 - y₂.1 < ∏ p ∈ P, p := lt_of_le_of_lt (Nat.sub_le _ _) y₁.2
    have h0 : y₁.1 - y₂.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega

/-- **Finite Prime-Product Hoeffding Concentration (`hoeffding_primeProd_tail`, Tao15 Lemma 3.5):**
For a finite set of primes `P` (`P.Nonempty`), `P_prod = ∏ p ∈ P, p`, bounded functions
`f p : ℕ → ℝ` (`|f p r| ≤ M`, `M > 0`), and `t > 0`, letting
`F y = ∑ p ∈ P, f p (y % p)` and `μ = (1 / P_prod) ∑_{y < P_prod} F y`:
`#{y ∈ range P_prod : |F y - μ| ≥ t} ≤ 2 * P_prod * exp(-min(t² / (16 M² |P|), t / (4 M)))`. -/
theorem hoeffding_primeProd_tail (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPne : P.Nonempty)
    (f : ℕ → ℕ → ℝ) {M t : ℝ} (hM : 0 < M) (ht : 0 < t)
    (hf : ∀ p ∈ P, ∀ r : ℕ, r < p → |f p r| ≤ M) :
    let N := ∏ p ∈ P, p
    let F : ℕ → ℝ := fun y => ∑ p ∈ P, f p (y % p)
    let μ : ℝ := (1 / (N : ℝ)) * ∑ y ∈ Finset.range N, F y
    (((Finset.range N).filter (fun y => t ≤ |F y - μ|)).card : ℝ) ≤
      2 * (N : ℝ) * Real.exp (-min (t ^ 2 / (16 * M ^ 2 * (P.card : ℝ))) (t / (4 * M))) := by
  intro N F μ
  have hN_pos : 0 < N := Finset.prod_pos fun p hp => (hP p hp).pos
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hPc_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPne.card_pos
  let φ : Fin N → (∀ p : P, Fin p.1) := fun y p => ⟨y.1 % p.1, Nat.mod_lt y.1 (hP p.1 p.2).pos⟩
  have hbij := primeProd_mod_bijective P hP
  let e := Equiv.ofBijective φ hbij
  let m : ℕ → ℝ := fun p => (1 / (p : ℝ)) * ∑ r : Fin p, f p r.1
  have hμ_eq : μ = ∑ p ∈ P, m p := by
    dsimp only [μ, F]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum_eq : ∑ y ∈ Finset.range N, f p (y % p) =
        ∑ v : (∀ q : P, Fin q.1), f p (v ⟨p, hp⟩).1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Fintype.sum_equiv e _ _ fun y => rfl
    rw [hsum_eq]
    have hfib : ∑ v : (∀ q : P, Fin q.1), f p (v ⟨p, hp⟩).1 =
        ((N / p : ℕ) : ℝ) * ∑ r : Fin p, f p r.1 := by
      have hcard_fib : ∀ r : Fin p,
          (Finset.univ.filter (fun v : (∀ q : P, Fin q.1) => v ⟨p, hp⟩ = r)).card = N / p := fun r => by
        have htot : ∑ r' : Fin p, (Finset.univ.filter (fun v : (∀ q : P, Fin q.1) => v ⟨p, hp⟩ = r')).card = N := by
          rw [← Finset.card_biUnion]
          · have huni : Finset.univ.biUnion (fun r' : Fin p =>
                Finset.univ.filter (fun v : (∀ q : P, Fin q.1) => v ⟨p, hp⟩ = r')) = Finset.univ := by
              ext v; simp
            rw [huni, Finset.card_univ, Fintype.card_pi]
            simp only [Fintype.card_fin]
            exact Finset.prod_coe_sort P (fun q => q)
          · intro r₁ _ r₂ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
        have hconst : ∀ r₁ r₂ : Fin p,
            (Finset.univ.filter (fun v : (∀ q : P, Fin q.1) => v ⟨p, hp⟩ = r₁)).card =
              (Finset.univ.filter (fun v : (∀ q : P, Fin q.1) => v ⟨p, hp⟩ = r₂)).card := fun r₁ r₂ => by
          refine Finset.card_bij (fun v _ => Function.update v ⟨p, hp⟩ r₂) ?_ ?_ ?_
          · intro v _; simp
          · intro v₁ hv₁ v₂ hv₂ hup
            funext q
            by_cases hq : q = ⟨p, hp⟩
            · subst hq; rw [(Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2]
            · have := congrFun hup q; simpa [Function.update, hq] using this
          · intro w hw
            refine ⟨Function.update w ⟨p, hp⟩ r₁, by simp, ?_⟩
            funext q
            by_cases hq : q = ⟨p, hp⟩
            · subst hq; simp [(Finset.mem_filter.mp hw).2]
            · simp [Function.update, hq]
        have hmul : p * (Finset.univ.filter (fun v : (∀ q : P, Fin q.1) => v ⟨p, hp⟩ = r)).card = N := by
          have : ∑ r' : Fin p, (Finset.univ.filter (fun v : (∀ q : P, Fin q.1) => v ⟨p, hp⟩ = r')).card =
              p * (Finset.univ.filter (fun v : (∀ q : P, Fin q.1) => v ⟨p, hp⟩ = r)).card := by
            rw [Finset.sum_congr rfl (fun r' _ => hconst r' r), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          omega
        exact Nat.eq_div_of_mul_eq_right (hP p hp).ne_zero hmul
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : (∀ q : P, Fin q.1) => v ⟨p, hp⟩)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hterm : ∀ r : Fin p,
          ∑ v ∈ Finset.univ.filter (fun v : (∀ q : P, Fin q.1) => v ⟨p, hp⟩ = r), f p (v ⟨p, hp⟩).1 =
            ((N / p : ℕ) : ℝ) * f p r.1 := fun r => by
        rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]),
          Finset.sum_const, hcard_fib r, nsmul_eq_mul]
      rw [Finset.sum_congr rfl (fun r _ => hterm r), ← Finset.mul_sum]
    rw [hfib]
    have hp_dvd : p ∣ N := Finset.dvd_prod_of_mem id hp
    have hdiv_r : ((N / p : ℕ) : ℝ) / (N : ℝ) = 1 / (p : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p hp).pos
      have hmul : ((N / p : ℕ) : ℝ) * (p : ℝ) = (N : ℝ) := by exact_mod_cast Nat.div_mul_cancel hp_dvd
      field_simp [hNr_pos.ne', hp_pos.ne']; linarith
    dsimp only [m]
    calc (1 / (N : ℝ)) * (((N / p : ℕ) : ℝ) * ∑ r : Fin p, f p r.1)
        = (((N / p : ℕ) : ℝ) / (N : ℝ)) * ∑ r : Fin p, f p r.1 := by ring
      _ = (1 / (p : ℝ)) * ∑ r : Fin p, f p r.1 := by rw [hdiv_r]
  -- One-sided Chernoff bound for `lam ∈ [-1/(2M), 1/(2M)]`
  have hmgf : ∀ lam : ℝ, |lam| ≤ 1 / (2 * M) →
      (1 / (N : ℝ)) * ∑ y ∈ Finset.range N, Real.exp (lam * (F y - μ)) ≤
        Real.exp (4 * lam ^ 2 * M ^ 2 * (P.card : ℝ)) := fun lam hlam => by
    have hprod_sum : (1 / (N : ℝ)) * ∑ y ∈ Finset.range N, Real.exp (lam * (F y - μ)) =
        ∏ p : P, ((1 / (p.1 : ℝ)) * ∑ r : Fin p.1, Real.exp (lam * (f p.1 r.1 - m p.1))) := by
      have h1 : ∑ y ∈ Finset.range N, Real.exp (lam * (F y - μ)) =
          ∑ v : (∀ q : P, Fin q.1), ∏ q : P, Real.exp (lam * (f q.1 (v q).1 - m q.1)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Fintype.sum_equiv e _ _ fun y => ?_
        dsimp only [F]; rw [hμ_eq, ← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum, ← Finset.prod_coe_sort]
        rfl
      have h2 : (∏ p : P, ∑ r : Fin p.1, Real.exp (lam * (f p.1 r.1 - m p.1))) =
          ∑ v : (∀ q : P, Fin q.1), ∏ q : P, Real.exp (lam * (f q.1 (v q).1 - m q.1)) :=
        Fintype.prod_sum (fun (p : P) (r : Fin p.1) => Real.exp (lam * (f p.1 r.1 - m p.1)))
      rw [h1, ← h2, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const_one]
      have hN_cast : (∏ p : P, (p.1 : ℝ)) = (N : ℝ) := by
        rw [Finset.prod_coe_sort, ← Nat.cast_prod]
      rw [hN_cast]
    rw [hprod_sum]
    have hstep : ∀ p : P,
        (1 / (p.1 : ℝ)) * ∑ r : Fin p.1, Real.exp (lam * (f p.1 r.1 - m p.1)) ≤
          Real.exp (4 * lam ^ 2 * M ^ 2) := fun p => by
      have hne : (Finset.univ : Finset (Fin p.1)).Nonempty :=
        ⟨⟨0, (hP p.1 p.2).pos⟩, Finset.mem_univ _⟩
      have hbd := finite_hoeffding_mgf_step (Finset.univ : Finset (Fin p.1)) hne
        (fun r => f p.1 r.1) hM (fun r _ => hf p.1 p.2 r.1 r.2) hlam
      simpa [m, Fintype.card_fin] using hbd
    calc ∏ p : P, ((1 / (p.1 : ℝ)) * ∑ r : Fin p.1, Real.exp (lam * (f p.1 r.1 - m p.1)))
        ≤ ∏ _p : P, Real.exp (4 * lam ^ 2 * M ^ 2) :=
          Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p _ => hstep p)
      _ = Real.exp (4 * lam ^ 2 * M ^ 2 * (P.card : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
          congr 1; ring
  -- Optimize `lam = min(t / (8 M² |P|), 1 / (2 M))` for upper and lower tails
  let lam : ℝ := min (t / (8 * M ^ 2 * (P.card : ℝ))) (1 / (2 * M))
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_le1 : lam ≤ 1 / (2 * M) := min_le_right _ _
  have hlam_le2 : lam ≤ t / (8 * M ^ 2 * (P.card : ℝ)) := min_le_left _ _
  have hexp_bd : 4 * lam ^ 2 * M ^ 2 * (P.card : ℝ) - lam * t ≤
      -min (t ^ 2 / (16 * M ^ 2 * (P.card : ℝ))) (t / (4 * M)) := by
    have h1 : 4 * lam ^ 2 * M ^ 2 * (P.card : ℝ) ≤ (1 / 2 : ℝ) * lam * t := by
      have hm := mul_le_mul_of_nonneg_left hlam_le2 (by positivity : 0 ≤ 4 * lam * M ^ 2 * (P.card : ℝ))
      have hrhs : 4 * lam * M ^ 2 * (P.card : ℝ) * (t / (8 * M ^ 2 * (P.card : ℝ))) = (1 / 2 : ℝ) * lam * t := by
        field_simp [hM.ne', hPc_pos.ne']; ring
      linarith
    have h2 : min (t ^ 2 / (16 * M ^ 2 * (P.card : ℝ))) (t / (4 * M)) ≤ (1 / 2 : ℝ) * lam * t := by
      dsimp only [lam]
      rcases le_total (t / (8 * M ^ 2 * (P.card : ℝ))) (1 / (2 * M)) with hle | hle
      · rw [min_eq_left hle]
        refine (min_le_left _ _).trans_eq ?_; field_simp [hM.ne', hPc_pos.ne']; ring
      · rw [min_eq_right hle]
        refine (min_le_right _ _).trans_eq ?_; field_simp [hM.ne']; ring
    linarith
  have hone_side : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      (((Finset.range N).filter (fun y => t ≤ sgn * (F y - μ))).card : ℝ) ≤
        (N : ℝ) * Real.exp (-min (t ^ 2 / (16 * M ^ 2 * (P.card : ℝ))) (t / (4 * M))) := fun sgn hsgn => by
    have habs_sl : |sgn * lam| ≤ 1 / (2 * M) := by
      rw [abs_mul, abs_of_pos hlam_pos]
      rcases hsgn with rfl | rfl
      · simpa only [abs_one, one_mul] using hlam_le1
      · simpa only [abs_neg, abs_one, one_mul] using hlam_le1
    have hmarkov : (((Finset.range N).filter (fun y => t ≤ sgn * (F y - μ))).card : ℝ) * Real.exp (lam * t) ≤
        ∑ y ∈ Finset.range N, Real.exp ((sgn * lam) * (F y - μ)) := by
      calc _ = ∑ _y ∈ (Finset.range N).filter (fun y => t ≤ sgn * (F y - μ)), Real.exp (lam * t) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ (Finset.range N).filter (fun y => t ≤ sgn * (F y - μ)),
              Real.exp ((sgn * lam) * (F y - μ)) := Finset.sum_le_sum fun y hy =>
            Real.exp_le_exp.mpr (by nlinarith [(Finset.mem_filter.mp hy).2, hlam_pos])
        _ ≤ ∑ y ∈ Finset.range N, Real.exp ((sgn * lam) * (F y - μ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
    have hmgf_s := hmgf (sgn * lam) habs_sl
    have hsq_s : (sgn * lam) ^ 2 = lam ^ 2 := by rcases hsgn with rfl | rfl <;> ring
    rw [hsq_s] at hmgf_s
    have hsum_le : ∑ y ∈ Finset.range N, Real.exp ((sgn * lam) * (F y - μ)) ≤
        (N : ℝ) * Real.exp (4 * lam ^ 2 * M ^ 2 * (P.card : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hmgf_s hNr_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hNr_pos.ne', one_mul] at this
    have hmul_le := hmarkov.trans hsum_le
    calc (((Finset.range N).filter (fun y => t ≤ sgn * (F y - μ))).card : ℝ)
        ≤ ((N : ℝ) * Real.exp (4 * lam ^ 2 * M ^ 2 * (P.card : ℝ))) / Real.exp (lam * t) :=
          (le_div_iff₀ (Real.exp_pos _)).mpr hmul_le
      _ = (N : ℝ) * Real.exp (4 * lam ^ 2 * M ^ 2 * (P.card : ℝ) - lam * t) := by
          rw [mul_div_assoc, Real.exp_sub]
      _ ≤ (N : ℝ) * Real.exp (-min (t ^ 2 / (16 * M ^ 2 * (P.card : ℝ))) (t / (4 * M))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bd) hNr_pos.le
  have hsub : (Finset.range N).filter (fun y => t ≤ |F y - μ|) ⊆
      (Finset.range N).filter (fun y => t ≤ 1 * (F y - μ)) ∪
        (Finset.range N).filter (fun y => t ≤ (-1) * (F y - μ)) := fun y hy => by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have ⟨hyN, habs⟩ := Finset.mem_filter.mp hy
    rcases le_abs.mp habs with h | h
    · exact Or.inl ⟨hyN, by linarith⟩
    · exact Or.inr ⟨hyN, by linarith⟩
  have hcard_le : (((Finset.range N).filter (fun y => t ≤ |F y - μ|)).card : ℝ) ≤
      (((Finset.range N).filter (fun y => t ≤ 1 * (F y - μ))).card : ℝ) +
        (((Finset.range N).filter (fun y => t ≤ (-1) * (F y - μ))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [hone_side 1 (Or.inl rfl), hone_side (-1) (Or.inr rfl)]

/-- Non-vacuity witness for `T3D_CRTHoeffding`. -/
example : Real.exp 0 ≤ 1 + 0 + (0 : ℝ) ^ 2 :=
  exp_le_one_add_add_sq (by norm_num)

end HardGapBarrier1.ShellLowerBound
