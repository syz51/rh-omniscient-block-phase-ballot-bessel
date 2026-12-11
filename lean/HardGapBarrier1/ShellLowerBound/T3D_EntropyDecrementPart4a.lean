/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_EntropyDecrementPart3b
import HardGapBarrier1.ShellLowerBound.T3D_CRTHoeffding

set_option autoImplicit false

/-!
# Track 3D — Entropy Decrement Part 4a: Prime-Block Functionals & Hoeffding Tail (`T3D_EntropyDecrementPart4a`)

Defines `primeBlockTerm`, `primeBlockSum`, `primeBlockMean`, `decoupledCorrSum`, and proves:
1. `primeBlockSum_muBlock_modProd` and `primeBlockMean_muBlock`
2. `primeBlockSum_uniform_avg` and `abs_primeBlockTerm_le`
3. `primeBlock_det_bound`, `logPMF_modProd_entropy_ge`, and `primeBlock_hoeffding_tail`
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real ArithmeticFunction

/-- Single-prime block correlation term `f_p(x, a)`. -/
noncomputable def primeBlockTerm (H r : ℕ) (x : Fin H → Fin 3) (p a : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (H - p * r),
    if p ∣ (a + j) then
      if hj1 : j - 1 < H then
        if hj2 : j + p * r - 1 < H then
          muDecode (x ⟨j - 1, hj1⟩) * muDecode (x ⟨j + p * r - 1, hj2⟩)
        else 0
      else 0
    else 0

/-- Full prime-divisibility functional `f_x(y) = ∑_{p ∈ P_H} f_p(x, y % p)`. -/
noncomputable def primeBlockSum (δ : ℝ) (H r : ℕ) (x : Fin H → Fin 3) (y : ℕ) : ℝ :=
  ∑ p ∈ primeDyadic δ H, primeBlockTerm H r x p (y % p)

/-- Decoupled expectation functional `μ_x = ∑_{p ∈ P_H} (1/p) ∑_{j=1}^{H - pr} x_j x_{j+pr}`. -/
noncomputable def primeBlockMean (δ : ℝ) (H r : ℕ) (x : Fin H → Fin 3) : ℝ :=
  ∑ p ∈ primeDyadic δ H,
    (1 / (p : ℝ)) * ∑ j ∈ Finset.Icc 1 (H - p * r),
      if hj1 : j - 1 < H then
        if hj2 : j + p * r - 1 < H then
          muDecode (x ⟨j - 1, hj1⟩) * muDecode (x ⟨j + p * r - 1, hj2⟩)
        else 0
      else 0

/-- Decoupled correlation sum evaluated at `n`: `∑_{p ∈ P_H} (1/p) ∑_{j=1}^{H - pr} μ(n+j) μ(n+j+pr)`. -/
noncomputable def decoupledCorrSum (δ : ℝ) (H r n : ℕ) : ℝ :=
  ∑ p ∈ primeDyadic δ H,
    (1 / (p : ℝ)) * ∑ j ∈ Finset.Icc 1 (H - p * r),
      ((moebius (n + j) * moebius (n + j + p * r) : ℤ) : ℝ)

lemma primeBlockSum_muBlock_modProd (δ : ℝ) (H r n : ℕ) :
    primeBlockSum δ H r (muBlock H n) (modProd δ H n) = primeDivCorrSum δ H r n := by
  unfold primeBlockSum primeBlockTerm primeDivCorrSum modProd
  refine Finset.sum_congr rfl fun p hp => ?_
  have hdvdP : p ∣ primeProd δ H := Finset.dvd_prod_of_mem _ hp
  have hmod_eq : (n % primeProd δ H) % p = n % p := Nat.mod_mod_of_dvd n hdvdP
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjI := Finset.mem_Icc.mp hj
  have hdiv_iff : p ∣ (n % primeProd δ H % p + j) ↔ p ∣ (n + j) := by
    rw [hmod_eq, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
  have hj1 : j - 1 < H := by omega
  have hj2 : j + p * r - 1 < H := by omega
  by_cases h : p ∣ (n + j)
  · have h' : p ∣ (n % primeProd δ H % p + j) := hdiv_iff.mpr h
    simp only [h, h', hj1, hj2, ↓reduceDIte, ↓reduceIte, muBlock]
    rw [muDecode_muCode, muDecode_muCode]
    have e1 : n + (j - 1) + 1 = n + j := by omega
    have e2 : n + (j + p * r - 1) + 1 = n + j + p * r := by omega
    rw [e1, e2]; push_cast; rfl
  · have h' : ¬ p ∣ (n % primeProd δ H % p + j) := fun hc => h (hdiv_iff.mp hc)
    simp [h, h']

lemma primeBlockMean_muBlock (δ : ℝ) (H r n : ℕ) :
    primeBlockMean δ H r (muBlock H n) = decoupledCorrSum δ H r n := by
  unfold primeBlockMean decoupledCorrSum
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjI := Finset.mem_Icc.mp hj
  have hj1 : j - 1 < H := by omega
  have hj2 : j + p * r - 1 < H := by omega
  simp only [hj1, hj2, ↓reduceDIte, muBlock]
  rw [muDecode_muCode, muDecode_muCode]
  have e1 : n + (j - 1) + 1 = n + j := by omega
  have e2 : n + (j + p * r - 1) + 1 = n + j + p * r := by omega
  rw [e1, e2]; push_cast; rfl

/-- Uniform average of `primeBlockSum δ H r x y` over `y ∈ range (primeProd δ H)` equals `primeBlockMean δ H r x`. -/
lemma primeBlockSum_uniform_avg (δ : ℝ) (H r : ℕ) (x : Fin H → Fin 3) :
    (1 / (primeProd δ H : ℝ)) * ∑ y ∈ Finset.range (primeProd δ H), primeBlockSum δ H r x y =
      primeBlockMean δ H r x := by
  set N : ℕ := primeProd δ H
  have hN_pos : 0 < N := primeProd_pos δ H
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  unfold primeBlockSum primeBlockMean
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  have hp_pos : 0 < p := hp_prime.pos
  have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hdvd : p ∣ N := Finset.dvd_prod_of_mem _ hp
  set Q : ℕ := N / p
  have hQp : Q * p = N := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hdvd
  have hsum_mod : ∑ y ∈ Finset.range N, primeBlockTerm H r x p (y % p) =
      (Q : ℝ) * ∑ a ∈ Finset.range p, primeBlockTerm H r x p a := by
    have hbij : ∑ y ∈ Finset.range N, primeBlockTerm H r x p (y % p) =
        ∑ qa ∈ Finset.range Q ×ˢ Finset.range p, primeBlockTerm H r x p qa.2 := by
      refine Finset.sum_bij (fun y _ => (y / p, y % p)) ?_ ?_ ?_ ?_
      · intro y hy
        have hlt : y < N := Finset.mem_range.mp hy
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr (Nat.mod_lt y hp_pos)⟩
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, hQp])
      · intro y₁ _ y₂ _ heq
        have h1 : y₁ / p = y₂ / p := congrArg Prod.fst heq
        have h2 : y₁ % p = y₂ % p := congrArg Prod.snd heq
        have hd1 := Nat.div_add_mod y₁ p; have hd2 := Nat.div_add_mod y₂ p
        rw [h1, h2] at hd1; omega
      · intro qa hqa
        have h1 := Finset.mem_range.mp (Finset.mem_product.mp hqa).1
        have h2 := Finset.mem_range.mp (Finset.mem_product.mp hqa).2
        refine ⟨qa.1 * p + qa.2, Finset.mem_range.mpr ?_, ?_⟩
        · have hle : (qa.1 + 1) * p ≤ Q * p := Nat.mul_le_mul_right p (by omega); nlinarith
        · ext <;> dsimp only
          · rw [Nat.mul_comm qa.1 p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt h2, Nat.add_zero]
          · rw [Nat.mul_comm qa.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]; dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_a : ∑ a ∈ Finset.range p, primeBlockTerm H r x p a =
      ∑ j ∈ Finset.Icc 1 (H - p * r),
        if hj1 : j - 1 < H then if hj2 : j + p * r - 1 < H then
          muDecode (x ⟨j - 1, hj1⟩) * muDecode (x ⟨j + p * r - 1, hj2⟩) else 0 else 0 := by
    unfold primeBlockTerm; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    set a₀ : ℕ := (p - j % p) % p
    have ha₀_mem : a₀ ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
    rw [Finset.sum_eq_single a₀]
    · have hdvd0 : p ∣ (a₀ + j) := by
        rw [Nat.dvd_iff_mod_eq_zero]; dsimp only [a₀]
        rw [Nat.mod_add_mod, show p - j % p + j = p * (j / p + 1) by
          have := Nat.div_add_mod j p; have := Nat.mod_lt j hp_pos; rw [Nat.mul_add, mul_one]; omega, Nat.mul_mod_right]
      simp [hdvd0]
    · intro a ha hne
      have hndvd : ¬ p ∣ (a + j) := by
        intro hd; apply hne
        have ha_lt : a < p := Finset.mem_range.mp ha
        have hlt : j % p < p := Nat.mod_lt j hp_pos
        have hmod : (a + j % p) % p = 0 := by rw [Nat.add_mod_mod]; exact Nat.mod_eq_zero_of_dvd hd
        dsimp only [a₀]
        by_cases hj0 : j % p = 0
        · rw [hj0, Nat.add_zero, Nat.mod_eq_of_lt ha_lt] at hmod
          rw [hj0, Nat.sub_zero, Nat.mod_self, hmod]
        · have hsum_eq : a + j % p = p := by
            have h1 : 0 < a + j % p := by omega
            have h2 : a + j % p < 2 * p := by omega
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
            have hk1 : k = 1 := by nlinarith
            subst hk1; omega
          rw [show p - j % p = a by omega, Nat.mod_eq_of_lt ha_lt]
      simp [hndvd]
    · intro hnot; exact absurd ha₀_mem hnot
  rw [hsum_mod, hsum_a, ← mul_assoc]; congr 1
  have hQcast : (Q : ℝ) * (p : ℝ) = (N : ℝ) := by exact_mod_cast hQp
  field_simp [hNr_pos.ne', hp_posR.ne']; linarith

/-- Deterministic bound `|primeBlockTerm H r x p a| ≤ 2 * H / p` whenever `1 ≤ p ≤ H`. -/
lemma abs_primeBlockTerm_le {H r p a : ℕ} (hp : 1 ≤ p) (hpH : p ≤ H) (x : Fin H → Fin 3) :
    |primeBlockTerm H r x p a| ≤ 2 * (H : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  unfold primeBlockTerm
  set S_hit : Finset ℕ := (Finset.Icc 1 (H - p * r)).filter (fun j => p ∣ (a + j))
  have hbd_sum : |∑ j ∈ Finset.Icc 1 (H - p * r),
      if p ∣ (a + j) then if hj1 : j - 1 < H then if hj2 : j + p * r - 1 < H then
        muDecode (x ⟨j - 1, hj1⟩) * muDecode (x ⟨j + p * r - 1, hj2⟩) else 0 else 0 else 0| ≤ (S_hit.card : ℝ) := by
    calc _ ≤ ∑ j ∈ Finset.Icc 1 (H - p * r),
            |if p ∣ (a + j) then if hj1 : j - 1 < H then if hj2 : j + p * r - 1 < H then
              muDecode (x ⟨j - 1, hj1⟩) * muDecode (x ⟨j + p * r - 1, hj2⟩) else 0 else 0 else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 (H - p * r), (if p ∣ (a + j) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun j _ => by
            by_cases hd : p ∣ (a + j)
            · simp only [hd, ↓reduceIte]; split_ifs
              · rw [abs_mul]; nlinarith [abs_muDecode_le_one (x ⟨j - 1, ‹_›⟩), abs_muDecode_le_one (x ⟨j + p * r - 1, ‹_›⟩),
                  abs_nonneg (muDecode (x ⟨j - 1, ‹_›⟩)), abs_nonneg (muDecode (x ⟨j + p * r - 1, ‹_›⟩))]
              · norm_num
              · norm_num
            · simp [hd]
      _ = (S_hit.card : ℝ) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_le : S_hit.card ≤ H / p + 1 := by
    have hinj : Set.InjOn (fun j => (j - 1) / p) (S_hit : Set ℕ) := fun j₁ h1 j₂ h2 heq => by
      have hf1 := Finset.mem_filter.mp h1; have hf2 := Finset.mem_filter.mp h2
      have hI1 := Finset.mem_Icc.mp hf1.1; have hI2 := Finset.mem_Icc.mp hf2.1
      have hm1 := Nat.div_add_mod (j₁ - 1) p; have hm2 := Nat.div_add_mod (j₂ - 1) p
      have hr1 := Nat.mod_lt (j₁ - 1) hp; have hr2 := Nat.mod_lt (j₂ - 1) hp
      dsimp only at heq; rw [heq] at hm1
      rcases le_total j₁ j₂ with hle | hle
      · have hd : p ∣ (j₂ - j₁) := by
          have := Nat.dvd_sub hf2.2 hf1.2
          rwa [show a + j₂ - (a + j₁) = j₂ - j₁ by omega] at this
        have h0 := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
      · have hd : p ∣ (j₁ - j₂) := by
          have := Nat.dvd_sub hf1.2 hf2.2
          rwa [show a + j₁ - (a + j₂) = j₁ - j₂ by omega] at this
        have h0 := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
    have hmaps : ∀ j ∈ S_hit, (j - 1) / p ∈ Finset.range (H / p + 1) := fun j hj => by
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn (fun j => (j - 1) / p) hmaps hinj
  have hdiv_le : ((H / p + 1 : ℕ) : ℝ) ≤ 2 * (H : ℝ) / (p : ℝ) := by
    have h1 : ((H / p : ℕ) : ℝ) ≤ (H : ℝ) / (p : ℝ) := Nat.cast_div_le
    have h2 : (1 : ℝ) ≤ (H : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr (by exact_mod_cast hpH)
    have h2eq : 2 * (H : ℝ) / (p : ℝ) = (H : ℝ) / (p : ℝ) + (H : ℝ) / (p : ℝ) := by ring
    rw [Nat.cast_add, Nat.cast_one]; linarith only [h1, h2, h2eq]
  exact hbd_sum.trans ((by exact_mod_cast hcard_le : (S_hit.card : ℝ) ≤ ((H / p + 1 : ℕ) : ℝ)).trans hdiv_le)

/-- Step 1 of decoupling: deterministic bound `|primeBlockSum - primeBlockMean| ≤ 84 * H / log H`. -/
lemma primeBlock_det_bound {δ : ℝ} {H r : ℕ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    (hδH : 64 ≤ δ * (H : ℝ)) (hH_sq : 1 ≤ δ ^ 2 * (H : ℝ)) (x : Fin H → Fin 3) (y : ℕ) :
    |primeBlockSum δ H r x y - primeBlockMean δ H r x| ≤ 84 * (H : ℝ) / Real.log (H : ℝ) := by
  have hH_ge64 : (64 : ℝ) ≤ (H : ℝ) := by nlinarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hsum_inv := primeDyadic_sum_inv_le hδ_pos hδ_le hδH hH_sq
  have h1 : |primeBlockSum δ H r x y| ≤ 56 * (H : ℝ) / Real.log (H : ℝ) := by
    unfold primeBlockSum
    calc _ ≤ ∑ p ∈ primeDyadic δ H, |primeBlockTerm H r x p (y % p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ primeDyadic δ H, 2 * (H : ℝ) / (p : ℝ) := Finset.sum_le_sum fun p hp => by
          have hf := Finset.mem_filter.mp hp
          have hp_le : (p : ℝ) ≤ 2 * δ * (H : ℝ) := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hf.1).2
          have hpH : p ≤ H := by exact_mod_cast (show (p : ℝ) ≤ (H : ℝ) by nlinarith)
          exact abs_primeBlockTerm_le hf.2.pos hpH x
      _ = 2 * (H : ℝ) * ∑ p ∈ primeDyadic δ H, (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (H : ℝ) * (28 / Real.log (H : ℝ)) := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = 56 * (H : ℝ) / Real.log (H : ℝ) := by ring
  have h2 : |primeBlockMean δ H r x| ≤ 28 * (H : ℝ) / Real.log (H : ℝ) := by
    unfold primeBlockMean
    calc _ ≤ ∑ p ∈ primeDyadic δ H, |(1 / (p : ℝ)) * ∑ j ∈ Finset.Icc 1 (H - p * r),
            if hj1 : j - 1 < H then if hj2 : j + p * r - 1 < H then
              muDecode (x ⟨j - 1, hj1⟩) * muDecode (x ⟨j + p * r - 1, hj2⟩) else 0 else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ primeDyadic δ H, (1 / (p : ℝ)) * (H : ℝ) := Finset.sum_le_sum fun p _ => by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ ≤ ∑ _j ∈ Finset.Icc 1 (H - p * r), (1 : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ => by
                  split_ifs
                  · rw [abs_mul]; nlinarith [abs_muDecode_le_one (x ⟨j - 1, ‹_›⟩), abs_muDecode_le_one (x ⟨j + p * r - 1, ‹_›⟩),
                      abs_nonneg (muDecode (x ⟨j - 1, ‹_›⟩)), abs_nonneg (muDecode (x ⟨j + p * r - 1, ‹_›⟩))]
                  · norm_num
                  · norm_num)
            _ ≤ (H : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; exact_mod_cast (by omega : H - p * r + 1 - 1 ≤ H)
      _ = (H : ℝ) * ∑ p ∈ primeDyadic δ H, (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (H : ℝ) * (28 / Real.log (H : ℝ)) := mul_le_mul_of_nonneg_left hsum_inv hH_pos.le
      _ = 28 * (H : ℝ) / Real.log (H : ℝ) := by ring
  have h84 : 56 * (H : ℝ) / Real.log (H : ℝ) + 28 * (H : ℝ) / Real.log (H : ℝ) = 84 * (H : ℝ) / Real.log (H : ℝ) := by ring
  exact (abs_sub _ _).trans (by linarith only [h1, h2, h84])

/-- Step 2 of decoupling: near-uniformity `Real.log P - 1 ≤ H(Y_H)`. -/
lemma logPMF_modProd_entropy_ge {X ω δ : ℝ} {H : ℕ} (hω : 4 ≤ ω) (hX : 16 * ω ≤ X)
    (hX_unif : 64 * ((primeProd δ H : ℝ) ^ 3) ≤ X / ω) :
    Real.log (primeProd δ H : ℝ) - 1 ≤
      finEntropy (Finset.range (primeProd δ H)) (pushPMF (logRange X ω) (logPMF X ω) (modProd δ H)) := by
  set S := logRange X ω; set w := logPMF X ω; set P := primeProd δ H
  have hpmf := logPMF_isFinPMF hω hX
  have hP_pos : 0 < P := primeProd_pos δ H
  have hPr_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hmod_mem : ∀ n : ℕ, modProd δ H n ∈ Finset.range P := fun n => Finset.mem_range.mpr (Nat.mod_lt n hP_pos)
  have hpushY := hpmf.push (f := modProd δ H) (fun n _ => hmod_mem n)
  have hunif_ent : finEntropy (Finset.range P) (fun _ => (1 : ℝ) / (P : ℝ)) = Real.log (P : ℝ) := by
    unfold finEntropy
    have hne : (1 : ℝ) / (P : ℝ) ≠ 0 := by positivity
    have hpt : ∀ y ∈ Finset.range P,
        (if (1 : ℝ) / (P : ℝ) = 0 then (0 : ℝ) else -(1 / (P : ℝ)) * Real.log (1 / (P : ℝ))) =
        Real.log (P : ℝ) / (P : ℝ) := fun _ _ => by
      simp only [hne, ↓reduceIte]; rw [one_div, Real.log_inv]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hPr_pos.ne']
  have hdiff : |finEntropy (Finset.range P) (pushPMF S w (modProd δ H)) - Real.log (P : ℝ)| ≤ 1 := by
    rw [← hunif_ent]; unfold finEntropy; rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ y ∈ Finset.range P, |hEnt (pushPMF S w (modProd δ H) y) - hEnt (1 / (P : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ Finset.range P, (1 / (P : ℝ)) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have h1 := abs_hEnt_sub_le (hpushY.1 y hy) (hpushY.le_one hy) (by positivity)
            (div_le_one_of_le₀ (show (1 : ℝ) ≤ (P : ℝ) by exact_mod_cast hP_pos) hPr_pos.le)
          have hmod := logExpect_mod_eq hω hX hP_pos (Finset.mem_range.mp hy)
          have hpush_eq : pushPMF S w (modProd δ H) y = ∑ n ∈ S.filter (fun n => n % P = y), w n := by
            unfold pushPMF; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext n
            simp only [Finset.mem_filter]; dsimp only [modProd, P]; rfl
          rw [hpush_eq] at h1 ⊢
          have hsq : Real.sqrt |(∑ n ∈ S.filter (fun n => n % P = y), w n) - 1 / (P : ℝ)| ≤ 1 / (2 * (P : ℝ)) := by
            have hle : 16 * (P : ℝ) / (X / ω) ≤ (1 / (2 * (P : ℝ))) ^ 2 := by
              have hXω_pos : 0 < X / ω := div_pos (by linarith) (by linarith)
              rw [div_pow, one_pow, div_le_div_iff₀ hXω_pos (by positivity)]
              nlinarith [hX_unif, show (0 : ℝ) ≤ (P : ℝ) ^ 3 by positivity]
            calc _ ≤ Real.sqrt ((1 / (2 * (P : ℝ))) ^ 2) := Real.sqrt_le_sqrt (hmod.trans hle)
              _ = 1 / (2 * (P : ℝ)) := Real.sqrt_sq (by positivity)
          have : 2 * (1 / (2 * (P : ℝ))) = 1 / (P : ℝ) := by field_simp [hPr_pos.ne']
          linarith only [h1, hsq, this]
      _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hPr_pos.ne']
  linarith [(abs_le.mp hdiff).1]

/-- Step 3 of decoupling: CRT-Hoeffding tail count for `|primeBlockSum - primeBlockMean| ≥ τ H / log H`. -/
lemma primeBlock_hoeffding_tail {δ τ : ℝ} {H r : ℕ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (hδH : 64 ≤ δ * (H : ℝ)) (hH_sq : 1 ≤ δ ^ 2 * (H : ℝ))
    (hPne : (primeDyadic δ H).Nonempty) (hΔ_ge : 15000 / (τ ^ 2 * δ) ≤ (H : ℝ) / Real.log (H : ℝ))
    (x : Fin H → Fin 3) :
    let P := primeProd δ H
    let Δ := (τ ^ 2 * δ / 7168) * ((H : ℝ) / Real.log (H : ℝ))
    (((Finset.range P).filter (fun y => τ * (H : ℝ) / Real.log (H : ℝ) ≤
      |primeBlockSum δ H r x y - primeBlockMean δ H r x|)).card : ℝ) ≤ Real.exp (-Δ) * (P : ℝ) := by
  intro P Δ
  set P_H := primeDyadic δ H
  have hP_pos : 0 < P := primeProd_pos δ H
  have hPr_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hH_ge64 : (64 : ℝ) ≤ (H : ℝ) := by nlinarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hHlog_pos : 0 < (H : ℝ) / Real.log (H : ℝ) := div_pos hH_pos hlogH_pos
  have hsum_inv := primeDyadic_sum_inv_le hδ_pos hδ_le hδH hH_sq
  have hΔ_ge2 : 2 ≤ Δ := by
    dsimp only [Δ]
    have hmul := mul_le_mul_of_nonneg_left hΔ_ge (show 0 ≤ τ ^ 2 * δ / 7168 by positivity)
    have h1 : (τ ^ 2 * δ / 7168) * (15000 / (τ ^ 2 * δ)) = 15000 / 7168 := by
      field_simp [(by positivity : τ ^ 2 * δ ≠ 0)]
    linarith
  have hPc_le : (P_H.card : ℝ) ≤ 56 * δ * (H : ℝ) / Real.log (H : ℝ) := by
    have h1 : (P_H.card : ℝ) / (2 * δ * (H : ℝ)) ≤ ∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) := by
      calc _ = ∑ _p ∈ P_H, (1 : ℝ) / (2 * δ * (H : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum fun p hp =>
            one_div_le_one_div_of_le (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos)
              ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
    have h2 := h1.trans hsum_inv
    rw [div_le_iff₀ (by positivity)] at h2
    linarith [show (28 / Real.log (H : ℝ)) * (2 * δ * (H : ℝ)) = 56 * δ * (H : ℝ) / Real.log (H : ℝ) by ring]
  have hhoef := hoeffding_primeProd_tail P_H (fun p hp => (Finset.mem_filter.mp hp).2) hPne
    (primeBlockTerm H r x) (M := 2 / δ) (t := τ * (H : ℝ) / Real.log (H : ℝ)) (by positivity) (by positivity)
    (fun p hp a _ => by
      have hf := Finset.mem_filter.mp hp
      have hp_lo : δ * (H : ℝ) ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hf.1).1)
      have hp_hi : (p : ℝ) ≤ 2 * δ * (H : ℝ) := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hf.1).2
      have hpH : p ≤ H := by exact_mod_cast (show (p : ℝ) ≤ (H : ℝ) by nlinarith)
      calc |primeBlockTerm H r x p a| ≤ 2 * (H : ℝ) / (p : ℝ) := abs_primeBlockTerm_le hf.2.pos hpH x
        _ ≤ 2 * (H : ℝ) / (δ * (H : ℝ)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hp_lo
        _ = 2 / δ := by field_simp [hδ_pos.ne', hH_pos.ne'])
  dsimp only at hhoef
  change (((Finset.range P).filter (fun y => τ * (H : ℝ) / Real.log (H : ℝ) ≤
      |primeBlockSum δ H r x y - (1 / (P : ℝ)) * ∑ y' ∈ Finset.range P, primeBlockSum δ H r x y'|)).card : ℝ) ≤ _ at hhoef
  rw [primeBlockSum_uniform_avg] at hhoef
  refine hhoef.trans ?_
  have h2Δ_le1 : 2 * Δ ≤ (τ * (H : ℝ) / Real.log (H : ℝ)) ^ 2 / (16 * (2 / δ) ^ 2 * (P_H.card : ℝ)) := by
    have hPc_pos : (0 : ℝ) < (P_H.card : ℝ) := Nat.cast_pos.mpr hPne.card_pos
    have h1 : (τ * (H : ℝ) / Real.log (H : ℝ)) ^ 2 / (16 * (2 / δ) ^ 2 * (56 * δ * (H : ℝ) / Real.log (H : ℝ))) ≤
        (τ * (H : ℝ) / Real.log (H : ℝ)) ^ 2 / (16 * (2 / δ) ^ 2 * (P_H.card : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hPc_le (by positivity))
    have h2 : (τ * (H : ℝ) / Real.log (H : ℝ)) ^ 2 / (16 * (2 / δ) ^ 2 * (56 * δ * (H : ℝ) / Real.log (H : ℝ))) = 2 * Δ := by
      dsimp only [Δ]; field_simp [hδ_pos.ne', hH_pos.ne', hlogH_pos.ne']; ring
    linarith
  have h2Δ_le2 : 2 * Δ ≤ (τ * (H : ℝ) / Real.log (H : ℝ)) / (4 * (2 / δ)) := by
    have h1 : (τ * (H : ℝ) / Real.log (H : ℝ)) / (4 * (2 / δ)) = (τ * δ / 8) * ((H : ℝ) / Real.log (H : ℝ)) := by
      field_simp [hδ_pos.ne', hlogH_pos.ne']; ring
    rw [h1]; dsimp only [Δ]
    have hτ2 : τ ^ 2 ≤ τ := by nlinarith
    have hcoef : 2 * (τ ^ 2 * δ / 7168) ≤ τ * δ / 8 := by nlinarith only [hτ2, hδ_pos]
    have hmul := mul_le_mul_of_nonneg_right hcoef hHlog_pos.le
    linarith only [hmul, show 2 * (τ ^ 2 * δ / 7168 * ((H : ℝ) / Real.log (H : ℝ))) =
      2 * (τ ^ 2 * δ / 7168) * ((H : ℝ) / Real.log (H : ℝ)) by ring]
  have hmin : 2 * Δ ≤ min ((τ * (H : ℝ) / Real.log (H : ℝ)) ^ 2 / (16 * (2 / δ) ^ 2 * (P_H.card : ℝ)))
      ((τ * (H : ℝ) / Real.log (H : ℝ)) / (4 * (2 / δ))) := le_min h2Δ_le1 h2Δ_le2
  have hexp_half : 2 * Real.exp (-(2 * Δ)) ≤ Real.exp (-Δ) := by
    have h2e : (2 : ℝ) ≤ Real.exp Δ := by linarith [Real.add_one_le_exp Δ]
    have hmul : 2 * Real.exp (-(2 * Δ)) ≤ Real.exp Δ * Real.exp (-(2 * Δ)) :=
      mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
    rw [← Real.exp_add, show Δ + -(2 * Δ) = -Δ by ring] at hmul; exact hmul
  have hexp_le : Real.exp (-min ((τ * (H : ℝ) / Real.log (H : ℝ)) ^ 2 / (16 * (2 / δ) ^ 2 * (P_H.card : ℝ)))
      ((τ * (H : ℝ) / Real.log (H : ℝ)) / (4 * (2 / δ)))) ≤ Real.exp (-(2 * Δ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hPeq : ((∏ p ∈ P_H, p : ℕ) : ℝ) = (P : ℝ) := rfl
  rw [hPeq]
  calc 2 * (P : ℝ) * Real.exp (-min ((τ * (H : ℝ) / Real.log (H : ℝ)) ^ 2 / (16 * (2 / δ) ^ 2 * (P_H.card : ℝ)))
          ((τ * (H : ℝ) / Real.log (H : ℝ)) / (4 * (2 / δ))))
      = (P : ℝ) * (2 * Real.exp (-min ((τ * (H : ℝ) / Real.log (H : ℝ)) ^ 2 / (16 * (2 / δ) ^ 2 * (P_H.card : ℝ)))
          ((τ * (H : ℝ) / Real.log (H : ℝ)) / (4 * (2 / δ))))) := by ring
    _ ≤ (P : ℝ) * (2 * Real.exp (-(2 * Δ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hPr_pos.le
    _ ≤ (P : ℝ) * Real.exp (-Δ) := mul_le_mul_of_nonneg_left hexp_half hPr_pos.le
    _ = Real.exp (-Δ) * (P : ℝ) := mul_comm _ _

/-- Non-vacuity witness for `T3D_EntropyDecrementPart4a`. -/
example : primeBlockSum (1 / 8) 64 1 (muBlock 64 10) (modProd (1 / 8) 64 10) =
    primeDivCorrSum (1 / 8) 64 1 10 :=
  primeBlockSum_muBlock_modProd (1 / 8) 64 1 10

end HardGapBarrier1.ShellLowerBound
