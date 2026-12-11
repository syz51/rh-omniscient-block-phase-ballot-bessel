/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_EntropyDecrementPart2b

set_option autoImplicit false

/-!
# Track 3D — Entropy Decrement Part 3a: Shift Stability & Block Step (`T3D_EntropyDecrementPart3a`)

Provides:
1. `muCode`, `muDecode`, `muBlock H : ℕ → (Fin H → Fin 3)`, `modProd δ H : ℕ → ℕ`.
2. Pure-algebraic continuity `|hEnt a - hEnt b| ≤ 2 * √|a - b|` for `a, b ∈ [0, 1]` and
   shift stability `finEntropy_logPMF_shift_diff`.
3. `finCondEntropy_comp_inj` and `finCondEntropy_muBlock_add_le`.
4. `entropy_block_mul_step`: one step of Tao15 Lemma 3.2 bounding `H(X_{k H}) / (k H)`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real ArithmeticFunction

/-- Encode `μ(n) ∈ {-1, 0, 1}` into `Fin 3` (`0 ↦ 0`, `1 ↦ 1`, `-1 ↦ 2`). -/
def muCode (n : ℕ) : Fin 3 :=
  if moebius n = 1 then 1 else if moebius n = -1 then 2 else 0

/-- Decode `Fin 3` back to `{-1, 0, 1} ⊆ ℝ`. -/
def muDecode (c : Fin 3) : ℝ :=
  if c = 1 then 1 else if c = 2 then -1 else 0

lemma muDecode_muCode (n : ℕ) : muDecode (muCode n) = (moebius n : ℝ) := by
  unfold muCode muDecode
  by_cases hs : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
    rcases Nat.even_or_odd (cardFactors n) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, show k + k = 2 * k by omega, pow_mul]; norm_num
    · rw [hk, pow_succ, pow_mul]; norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; norm_num

lemma abs_muDecode_le_one (c : Fin 3) : |muDecode c| ≤ 1 := by
  unfold muDecode; split_ifs <;> norm_num

/-- Length-`H` Möbius sign block `X_H(n) = (μ(n+1), ..., μ(n+H)) ∈ (Fin H → Fin 3)`. -/
def muBlock (H : ℕ) (n : ℕ) : Fin H → Fin 3 :=
  fun j => muCode (n + j.1 + 1)

/-- Residue modulo `primeProd δ H`: `Y_H(n) = n % primeProd δ H`. -/
noncomputable def modProd (δ : ℝ) (H : ℕ) (n : ℕ) : ℕ :=
  n % primeProd δ H

/-- Scalar entropy summand `hEnt(t) = -t log t` (with `hEnt(0) = 0`). -/
noncomputable def hEnt (t : ℝ) : ℝ :=
  if t = 0 then 0 else -t * Real.log t

/-- Pure-algebraic modulus of continuity: `|hEnt a - hEnt b| ≤ 2 * √|a - b|` for `a, b ∈ [0, 1]`. -/
lemma abs_hEnt_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |hEnt a - hEnt b| ≤ 2 * Real.sqrt |a - b| := by
  have hord : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → |hEnt t - hEnt s| ≤ 2 * Real.sqrt (t - s) := fun s t hs0 hst ht1 => by
    by_cases hts : t = s
    · subst hts; simp
    have hdiff_pos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hst (Ne.symm hts))
    have hdiff_le1 : t - s ≤ 1 := by linarith
    have ht_pos : 0 < t := by linarith
    have hup : hEnt t - hEnt s ≤ hEnt (t - s) := by
      unfold hEnt
      simp only [ht_pos.ne', hdiff_pos.ne', ↓reduceIte]
      by_cases hs : s = 0
      · subst hs; simp
      · simp only [hs, ↓reduceIte]
        have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
        have hlog1 : Real.log s ≤ Real.log t := Real.log_le_log hs_pos hst
        have hlog2 : Real.log (t - s) ≤ Real.log t := Real.log_le_log hdiff_pos (by linarith)
        nlinarith
    have hEnt_sqrt : hEnt (t - s) ≤ 2 * Real.sqrt (t - s) := by
      unfold hEnt; simp only [hdiff_pos.ne', ↓reduceIte]
      set r := Real.sqrt (t - s)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hdiff_pos
      have hr_sq : r ^ 2 = t - s := Real.sq_sqrt hdiff_pos.le
      have hlog_inv : -Real.log r ≤ 1 / r := by
        have h1 : 1 / r ≤ Real.exp (1 / r) := by linarith [Real.add_one_le_exp (1 / r)]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_exp, one_div, Real.log_inv] at h2; rwa [one_div]
      have hlog_ts : Real.log (t - s) = 2 * Real.log r := by
        rw [← hr_sq, Real.log_pow]; push_cast; ring
      rw [hlog_ts]
      have hmul : 2 * (t - s) * (-Real.log r) ≤ 2 * (t - s) * (1 / r) :=
        mul_le_mul_of_nonneg_left hlog_inv (by positivity)
      have hr_eq : 2 * (t - s) * (1 / r) = 2 * r := by
        rw [← hr_sq]; field_simp [hr_pos.ne']
      linarith
    have hlo : hEnt s - hEnt t ≤ t - s := by
      unfold hEnt; simp only [ht_pos.ne', ↓reduceIte]
      have hlogt_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht_pos.le ht1
      by_cases hs : s = 0
      · subst hs; simp only [↓reduceIte, zero_sub]
        nlinarith [hlogt_nonpos, ht_pos]
      · simp only [hs, ↓reduceIte]
        have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
        have hlog_ratio : Real.log t - Real.log s ≤ (t - s) / s := by
          rw [← Real.log_div ht_pos.ne' hs_pos.ne']
          have h1 : t / s = (t - s) / s + 1 := by field_simp [hs_pos.ne']; ring
          rw [h1]
          have h2 := Real.log_le_log (by positivity) (Real.add_one_le_exp ((t - s) / s))
          rwa [Real.log_exp] at h2
        have hmul : s * (Real.log t - Real.log s) ≤ t - s := by
          calc s * (Real.log t - Real.log s) ≤ s * ((t - s) / s) := mul_le_mul_of_nonneg_left hlog_ratio hs_pos.le
            _ = t - s := mul_div_cancel₀ _ hs_pos.ne'
        nlinarith [hlogt_nonpos, hdiff_pos]
    have hdiff_le_sqrt : t - s ≤ 2 * Real.sqrt (t - s) := by
      have hsq : Real.sqrt (t - s) ^ 2 = t - s := Real.sq_sqrt hdiff_pos.le
      have hle1 : Real.sqrt (t - s) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdiff_le1
      nlinarith [Real.sqrt_nonneg (t - s)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (hEnt a) (hEnt b), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hord a b ha0 hab hb1
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hord b a hb0 hba ha1

/-- Entropy shift stability: shifting an observable `f : ℕ → β` by `h` changes `H(f)` by at most
`8 * |U| * √(h / (X / ω))`. -/
lemma finEntropy_logPMF_shift_diff {β : Type*} {U : Finset β} {X ω : ℝ} {h : ℕ}
    (hω : 4 ≤ ω) (hX : 16 * ω ≤ X) (f : ℕ → β) (hf : ∀ n, f n ∈ U) :
    |finEntropy U (pushPMF (logRange X ω) (logPMF X ω) (fun n => f (n + h))) -
      finEntropy U (pushPMF (logRange X ω) (logPMF X ω) f)| ≤
      8 * (U.card : ℝ) * Real.sqrt ((h : ℝ) / (X / ω)) := by
  have hpmf := logPMF_isFinPMF hω hX
  have hp1 := hpmf.push (f := fun n => f (n + h)) (fun n _ => hf (n + h))
  have hp0 := hpmf.push (f := f) (fun n _ => hf n)
  unfold finEntropy
  rw [← Finset.sum_sub_distrib]
  calc |∑ b ∈ U, ((if pushPMF (logRange X ω) (logPMF X ω) (fun n => f (n + h)) b = 0 then 0
          else -(pushPMF (logRange X ω) (logPMF X ω) (fun n => f (n + h)) b) *
            Real.log (pushPMF (logRange X ω) (logPMF X ω) (fun n => f (n + h)) b)) -
        (if pushPMF (logRange X ω) (logPMF X ω) f b = 0 then 0
          else -(pushPMF (logRange X ω) (logPMF X ω) f b) *
            Real.log (pushPMF (logRange X ω) (logPMF X ω) f b)))|
      ≤ ∑ b ∈ U, |hEnt (pushPMF (logRange X ω) (logPMF X ω) (fun n => f (n + h)) b) -
          hEnt (pushPMF (logRange X ω) (logPMF X ω) f b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ U, 8 * Real.sqrt ((h : ℝ) / (X / ω)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hstep := abs_hEnt_sub_le (hp1.1 b hb) (hp1.le_one hb) (hp0.1 b hb) (hp0.le_one hb)
        have hsh := logExpect_shift_diff hω hX (h := h) zero_le_one
          (f := fun n => if f n = b then (1 : ℝ) else 0) (fun n => by split_ifs <;> norm_num)
        have heq1 : pushPMF (logRange X ω) (logPMF X ω) (fun n => f (n + h)) b =
            ∑ n ∈ logRange X ω, logPMF X ω n * (if f (n + h) = b then (1 : ℝ) else 0) := by
          unfold pushPMF; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
        have heq0 : pushPMF (logRange X ω) (logPMF X ω) f b =
            ∑ n ∈ logRange X ω, logPMF X ω n * (if f n = b then (1 : ℝ) else 0) := by
          unfold pushPMF; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
        rw [heq1, heq0] at hstep ⊢
        have hsq : Real.sqrt |∑ n ∈ logRange X ω, logPMF X ω n * (if f (n + h) = b then (1 : ℝ) else 0) -
            ∑ n ∈ logRange X ω, logPMF X ω n * (if f n = b then (1 : ℝ) else 0)| ≤
            4 * Real.sqrt ((h : ℝ) / (X / ω)) := by
          calc _ ≤ Real.sqrt (16 * 1 * (h : ℝ) / (X / ω)) := Real.sqrt_le_sqrt hsh
            _ = Real.sqrt (16 * ((h : ℝ) / (X / ω))) := by congr 1; ring
            _ = Real.sqrt 16 * Real.sqrt ((h : ℝ) / (X / ω)) := Real.sqrt_mul (by norm_num) _
            _ = 4 * Real.sqrt ((h : ℝ) / (X / ω)) := by
                rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith only [hstep, hsq]
    _ = 8 * (U.card : ℝ) * Real.sqrt ((h : ℝ) / (X / ω)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Conditional entropy invariance under injective relabelings of either argument. -/
lemma finCondEntropy_comp_inj {α β β' γ γ' : Type*} {S : Finset α} {w : α → ℝ} (hw : IsFinPMF S w)
    {T : Finset β} {T' : Finset β'} {U : Finset γ} {U' : Finset γ'}
    {f : α → β} {g : α → γ} {φ : β → β'} {ψ : γ → γ'}
    (hf : ∀ a ∈ S, f a ∈ T) (hg : ∀ a ∈ S, g a ∈ U)
    (hφ_maps : ∀ b ∈ T, φ b ∈ T') (hφ_inj : Set.InjOn φ T)
    (hψ_maps : ∀ c ∈ U, ψ c ∈ U') (hψ_inj : Set.InjOn ψ U) :
    finCondEntropy S w T' U' (fun a => φ (f a)) (fun a => ψ (g a)) =
      finCondEntropy S w T U f g := by
  have h1 := finEntropy_pair_eq hw (fun a ha => hφ_maps _ (hf a ha)) (fun a ha => hψ_maps _ (hg a ha))
  have h2 := finEntropy_pair_eq hw hf hg
  have h3 := finEntropy_push_comp_inj (S := S) (w := w) hg hψ_maps hψ_inj
  have h4 := finEntropy_push_comp_inj (S := S) (w := w) (T := T ×ˢ U) (U := T' ×ˢ U')
    (f := fun a => (f a, g a)) (φ := fun bc => (φ bc.1, ψ bc.2))
    (fun a ha => Finset.mem_product.mpr ⟨hf a ha, hg a ha⟩)
    (fun bc hbc => Finset.mem_product.mpr ⟨hφ_maps _ (Finset.mem_product.mp hbc).1,
      hψ_maps _ (Finset.mem_product.mp hbc).2⟩)
    (fun bc₁ h1 bc₂ h2 heq => by
      have he1 := congrArg Prod.fst heq; have he2 := congrArg Prod.snd heq
      exact Prod.ext (hφ_inj (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1 he1)
        (hψ_inj (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2 he2))
  linarith

/-- Splitting `muBlock (a + b)` into `(muBlock a, muBlock b (· + a))` gives conditional subadditivity. -/
lemma finCondEntropy_muBlock_add_le {γ : Type*} {S : Finset ℕ} {w : ℕ → ℝ} (hw : IsFinPMF S w)
    {U : Finset γ} {g : ℕ → γ} (hg : ∀ n ∈ S, g n ∈ U) (a b : ℕ) :
    finCondEntropy S w Finset.univ U (muBlock (a + b)) g ≤
      finCondEntropy S w Finset.univ U (muBlock a) g +
      finCondEntropy S w Finset.univ U (fun n => muBlock b (n + a)) g := by
  let φ : (Fin (a + b) → Fin 3) → (Fin a → Fin 3) × (Fin b → Fin 3) :=
    fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨a + j.1, by omega⟩)
  have hφ_inj : Set.InjOn φ (↑(Finset.univ : Finset (Fin (a + b) → Fin 3)) : Set _) := fun x₁ _ x₂ _ heq => by
    funext ⟨k, hk⟩
    by_cases hka : k < a
    · exact congrFun (congrArg Prod.fst heq) ⟨k, hka⟩
    · have hkb : k - a < b := by omega
      have h := congrFun (congrArg Prod.snd heq) ⟨k - a, hkb⟩
      dsimp only [φ] at h
      have he : a + (k - a) = k := by omega
      simpa [he] using h
  have hcomp : (fun n => φ (muBlock (a + b) n)) = (fun n => (muBlock a n, muBlock b (n + a))) := by
    funext n; refine Prod.ext rfl ?_
    funext i; dsimp only [φ, muBlock]; congr 1; omega
  have heq := finCondEntropy_comp_inj hw (T := Finset.univ) (T' := Finset.univ ×ˢ Finset.univ)
    (U := U) (U' := U) (f := muBlock (a + b)) (g := g) (φ := φ) (ψ := id)
    (fun _ _ => Finset.mem_univ _) hg (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    hφ_inj (fun c hc => hc) (fun _ _ _ _ h => h)
  rw [← heq, hcomp]
  exact finCondEntropy_subadd hw (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) hg

/-- **Block-Multiplication Entropy Decrement Step (Tao15 Lemma 3.2 one step):**
For `H ≥ 1`, `k ≥ 1`, `0 < δ ≤ 1/2`, `4 ≤ ω`, `16 * ω ≤ X`:
`H(X_{k H}) / (k H) ≤ H(X_H) / H - I(X_H; Y_H) / H + 4 / k + 16 * (3^H + 1) * (P_H + 1) * √(k H / (X / ω)) / H`. -/
lemma entropy_block_mul_step {X ω δ : ℝ} {H k : ℕ}
    (hω : 4 ≤ ω) (hX : 16 * ω ≤ X) (hH : 1 ≤ H) (hk : 1 ≤ k) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2) :
    let S := logRange X ω
    let w := logPMF X ω
    let P := primeProd δ H
    finEntropy Finset.univ (pushPMF S w (muBlock (k * H))) / ((k * H : ℕ) : ℝ) ≤
      finEntropy Finset.univ (pushPMF S w (muBlock H)) / (H : ℝ) -
      finMutualInfo S w Finset.univ (Finset.range P) (muBlock H) (modProd δ H) / (H : ℝ) +
      4 / (k : ℝ) +
      16 * ((3 : ℝ) ^ H + 1) * ((P : ℝ) + 1) * Real.sqrt (((k * H : ℕ) : ℝ) / (X / ω)) / (H : ℝ) := by
  intro S w P
  have hpmf := logPMF_isFinPMF hω hX
  have hP_pos : 0 < P := primeProd_pos δ H
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkH_pos : (0 : ℝ) < ((k * H : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hH
  have hmod_mem : ∀ n : ℕ, modProd δ H n ∈ Finset.range P := fun n =>
    Finset.mem_range.mpr (Nat.mod_lt n hP_pos)
  have htop_pair : finEntropy Finset.univ (pushPMF S w (muBlock (k * H))) ≤
      finEntropy (Finset.range P) (pushPMF S w (modProd δ H)) +
      finCondEntropy S w Finset.univ (Finset.range P) (muBlock (k * H)) (modProd δ H) := by
    have h1 := finEntropy_pair_eq hpmf (T := Finset.univ) (U := Finset.range P)
      (f := muBlock (k * H)) (g := modProd δ H) (fun _ _ => Finset.mem_univ _) (fun n _ => hmod_mem n)
    have h2 : finEntropy Finset.univ (pushPMF S w (muBlock (k * H))) ≤
        finEntropy (Finset.univ ×ˢ Finset.range P) (pushPMF S w (fun n => (muBlock (k * H) n, modProd δ H n))) := by
      have hpair' := finEntropy_pair_eq hpmf (T := Finset.range P) (U := Finset.univ)
        (f := modProd δ H) (g := muBlock (k * H)) (fun n _ => hmod_mem n) (fun _ _ => Finset.mem_univ _)
      have hswap := finEntropy_push_comp_inj (S := S) (w := w)
        (T := Finset.univ ×ˢ Finset.range P) (U := Finset.range P ×ˢ Finset.univ)
        (f := fun n => (muBlock (k * H) n, modProd δ H n)) (φ := Prod.swap)
        (fun n _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, hmod_mem n⟩)
        (fun p hp => Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).2, (Finset.mem_product.mp hp).1⟩)
        (fun _ _ _ _ h => Prod.swap_injective h)
      have hcond_nn : 0 ≤ finCondEntropy S w (Finset.range P) Finset.univ (modProd δ H) (muBlock (k * H)) := by
        unfold finCondEntropy
        refine Finset.sum_nonneg fun x _ => ?_
        by_cases h0 : pushPMF S w (muBlock (k * H)) x = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          have hpx : 0 < pushPMF S w (muBlock (k * H)) x :=
            lt_of_le_of_ne ((hpmf.push (fun _ _ => Finset.mem_univ _)).1 x (Finset.mem_univ _)) (Ne.symm h0)
          refine mul_nonneg hpx.le ?_
          have hpair_pmf := hpmf.push (f := fun n => (modProd δ H n, muBlock (k * H) n))
            (fun n _ => Finset.mem_product.mpr ⟨hmod_mem n, Finset.mem_univ _⟩)
          have hq_pmf : IsFinPMF (Finset.range P) (fun y => pushPMF S w (fun n => (modProd δ H n, muBlock (k * H) n)) (y, x) /
              pushPMF S w (muBlock (k * H)) x) := by
            refine ⟨fun y hy => div_nonneg (hpair_pmf.1 (y, x) (Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩)) hpx.le, ?_⟩
            rw [← Finset.sum_div, pushPMF_pair_sum_fst (fun n _ => hmod_mem n) x]
            exact div_self h0
          exact finEntropy_nonneg hq_pmf
      dsimp only [Prod.swap] at hswap
      dsimp only [S, w] at *
      linarith
    dsimp only [S, w] at *; linarith
  have hHY_le : finEntropy (Finset.range P) (pushPMF S w (modProd δ H)) ≤ 4 * (H : ℝ) := by
    have h1 := finEntropy_le_log_card (hpmf.push (fun n _ => hmod_mem n)) ⟨0, Finset.mem_range.mpr hP_pos⟩
    rw [Finset.card_range] at h1
    have h2 := log_primeProd_le (δ := δ) (H := H) hδ
    have h3 : 4 * δ * (H : ℝ) ≤ 4 * (H : ℝ) := by nlinarith
    linarith
  have hcond_mul : ∀ m : ℕ,
      finCondEntropy S w Finset.univ (Finset.range P) (muBlock (m * H)) (modProd δ H) ≤
      ∑ j ∈ Finset.range m,
        finCondEntropy S w Finset.univ (Finset.range P) (fun n => muBlock H (n + j * H)) (modProd δ H) := fun m => by
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hle := finCondEntropy_le hpmf (T := Finset.univ) (U := Finset.range P)
        (f := muBlock (0 * H)) (g := modProd δ H) (fun _ _ => Finset.mem_univ _) (fun n _ => hmod_mem n)
      have hcard : (Finset.univ : Finset (Fin (0 * H) → Fin 3)).card = 1 := by simp
      have h0 := finEntropy_le_log_card (hpmf.push (f := muBlock (0 * H)) (fun _ _ => Finset.mem_univ _))
        ⟨muBlock (0 * H) 0, Finset.mem_univ _⟩
      rw [hcard, Nat.cast_one, Real.log_one] at h0
      dsimp only [S, w] at *; linarith
    | succ m' ih =>
      rw [Finset.sum_range_succ, Nat.succ_mul]
      have hadd := finCondEntropy_muBlock_add_le hpmf (fun n _ => hmod_mem n) (m' * H) H
      linarith
  have hblock_j : ∀ j ∈ Finset.range k,
      finCondEntropy S w Finset.univ (Finset.range P) (fun n => muBlock H (n + j * H)) (modProd δ H) ≤
        finCondEntropy S w Finset.univ (Finset.range P) (muBlock H) (modProd δ H) +
        16 * ((3 : ℝ) ^ H + 1) * ((P : ℝ) + 1) * Real.sqrt (((k * H : ℕ) : ℝ) / (X / ω)) := fun j hj => by
    have hj_lt : j < k := Finset.mem_range.mp hj
    let ψ : ℕ → ℕ := fun r => (r + j * H) % P
    have hψ_maps : ∀ r ∈ Finset.range P, ψ r ∈ Finset.range P := fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hP_pos)
    have hψ_inj : Set.InjOn ψ (Finset.range P) := fun r₁ h1 r₂ h2 heq => by
      have hr1 : r₁ < P := Finset.mem_range.mp h1
      have hr2 : r₂ < P := Finset.mem_range.mp h2
      dsimp only [ψ] at heq
      set c : ℕ := P - (j * H) % P
      have hc_add : ∀ r < P, ((r + j * H) % P + c) % P = r := fun r hr => by
        rw [Nat.mod_add_mod, add_assoc]
        have hdiv : j * H + c = P * (j * H / P + 1) := by
          have := Nat.div_add_mod (j * H) P
          have hlt := Nat.mod_lt (j * H) hP_pos
          dsimp only [c]; rw [Nat.mul_add, mul_one]; omega
        rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have h1' := hc_add r₁ hr1
      have h2' := hc_add r₂ hr2
      rw [heq] at h1'; omega
    have hψ_eq : (fun n => ψ (modProd δ H n)) = (fun n => modProd δ H (n + j * H)) := by
      funext n; dsimp only [ψ, modProd]; rw [Nat.mod_add_mod]
    have hrelabel := finCondEntropy_comp_inj hpmf (T := Finset.univ) (T' := Finset.univ)
      (U := Finset.range P) (U' := Finset.range P)
      (f := fun n => muBlock H (n + j * H)) (g := modProd δ H) (φ := id) (ψ := ψ)
      (fun _ _ => Finset.mem_univ _) (fun n _ => hmod_mem n)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => h) hψ_maps hψ_inj
    rw [hψ_eq] at hrelabel; dsimp only [id] at hrelabel; rw [← hrelabel]
    have hp1 := finEntropy_pair_eq hpmf (T := Finset.univ) (U := Finset.range P)
      (f := fun n => muBlock H (n + j * H)) (g := fun n => modProd δ H (n + j * H))
      (fun _ _ => Finset.mem_univ _) (fun n _ => hmod_mem (n + j * H))
    have hp0 := finEntropy_pair_eq hpmf (T := Finset.univ) (U := Finset.range P)
      (f := muBlock H) (g := modProd δ H) (fun _ _ => Finset.mem_univ _) (fun n _ => hmod_mem n)
    have hsh_pair := finEntropy_logPMF_shift_diff hω hX (h := j * H)
      (U := (Finset.univ : Finset (Fin H → Fin 3)) ×ˢ Finset.range P)
      (f := fun n => (muBlock H n, modProd δ H n))
      (fun n => Finset.mem_product.mpr ⟨Finset.mem_univ _, hmod_mem n⟩)
    have hsh_Y := finEntropy_logPMF_shift_diff hω hX (h := j * H)
      (U := Finset.range P) (f := modProd δ H) hmod_mem
    have hcard_prod : (((Finset.univ : Finset (Fin H → Fin 3)) ×ˢ Finset.range P).card : ℝ) = (3 : ℝ) ^ H * (P : ℝ) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Finset.card_range]
      push_cast; rfl
    have hXω_pos : 0 < X / ω := div_pos (by linarith) (by linarith)
    have hsqrt_le : Real.sqrt (((j * H : ℕ) : ℝ) / (X / ω)) ≤ Real.sqrt (((k * H : ℕ) : ℝ) / (X / ω)) := by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hXω_pos.le)
      exact_mod_cast Nat.mul_le_mul_right H hj_lt.le
    have h1 := (abs_le.mp hsh_pair).2
    have h2 := (abs_le.mp hsh_Y).1
    rw [hcard_prod] at h1; rw [Finset.card_range] at h2
    have hsum_card : 8 * ((3 : ℝ) ^ H * (P : ℝ)) + 8 * (P : ℝ) ≤ 16 * ((3 : ℝ) ^ H + 1) * ((P : ℝ) + 1) := by
      have h3p : (0 : ℝ) ≤ (3 : ℝ) ^ H := by positivity
      have hPn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
      nlinarith
    have hsq_nn : 0 ≤ Real.sqrt (((k * H : ℕ) : ℝ) / (X / ω)) := Real.sqrt_nonneg _
    dsimp only [S, w] at *; nlinarith
  have hcond_tot : finCondEntropy S w Finset.univ (Finset.range P) (muBlock (k * H)) (modProd δ H) ≤
      (k : ℝ) * (finCondEntropy S w Finset.univ (Finset.range P) (muBlock H) (modProd δ H) +
        16 * ((3 : ℝ) ^ H + 1) * ((P : ℝ) + 1) * Real.sqrt (((k * H : ℕ) : ℝ) / (X / ω))) := by
    calc _ ≤ ∑ j ∈ Finset.range k,
            finCondEntropy S w Finset.univ (Finset.range P) (fun n => muBlock H (n + j * H)) (modProd δ H) := hcond_mul k
      _ ≤ ∑ _j ∈ Finset.range k,
            (finCondEntropy S w Finset.univ (Finset.range P) (muBlock H) (modProd δ H) +
              16 * ((3 : ℝ) ^ H + 1) * ((P : ℝ) + 1) * Real.sqrt (((k * H : ℕ) : ℝ) / (X / ω))) := Finset.sum_le_sum hblock_j
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hMI_def : finCondEntropy S w Finset.univ (Finset.range P) (muBlock H) (modProd δ H) =
      finEntropy Finset.univ (pushPMF S w (muBlock H)) -
        finMutualInfo S w Finset.univ (Finset.range P) (muBlock H) (modProd δ H) := by
    unfold finMutualInfo
    have h1 := finEntropy_pair_eq hpmf (T := Finset.univ) (U := Finset.range P)
      (f := muBlock H) (g := modProd δ H) (fun _ _ => Finset.mem_univ _) (fun n _ => hmod_mem n)
    linarith
  have hnum : finEntropy Finset.univ (pushPMF S w (muBlock (k * H))) ≤
      4 * (H : ℝ) + (k : ℝ) * (finEntropy Finset.univ (pushPMF S w (muBlock H)) -
        finMutualInfo S w Finset.univ (Finset.range P) (muBlock H) (modProd δ H) +
        16 * ((3 : ℝ) ^ H + 1) * ((P : ℝ) + 1) * Real.sqrt (((k * H : ℕ) : ℝ) / (X / ω))) := by
    rw [hMI_def] at hcond_tot; linarith
  rw [div_le_iff₀ hkH_pos]
  have hcast : ((k * H : ℕ) : ℝ) = (k : ℝ) * (H : ℝ) := by push_cast; rfl
  have hrew : (finEntropy Finset.univ (pushPMF S w (muBlock H)) / (H : ℝ) -
      finMutualInfo S w Finset.univ (Finset.range P) (muBlock H) (modProd δ H) / (H : ℝ) +
      4 / (k : ℝ) +
      16 * ((3 : ℝ) ^ H + 1) * ((P : ℝ) + 1) * Real.sqrt (((k * H : ℕ) : ℝ) / (X / ω)) / (H : ℝ)) *
      ((k * H : ℕ) : ℝ) =
      4 * (H : ℝ) + (k : ℝ) * (finEntropy Finset.univ (pushPMF S w (muBlock H)) -
        finMutualInfo S w Finset.univ (Finset.range P) (muBlock H) (modProd δ H) +
        16 * ((3 : ℝ) ^ H + 1) * ((P : ℝ) + 1) * Real.sqrt (((k * H : ℕ) : ℝ) / (X / ω))) := by
    rw [hcast]; field_simp [hH_pos.ne', hk_pos.ne']; ring
  linarith only [hnum, hrew]

/-- Non-vacuity witness for `T3D_EntropyDecrementPart3a`. -/
example : muDecode (muCode 6) = (moebius 6 : ℝ) :=
  muDecode_muCode 6

end HardGapBarrier1.ShellLowerBound
