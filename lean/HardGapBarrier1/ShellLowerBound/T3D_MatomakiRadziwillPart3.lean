/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MatomakiRadziwillPart2
import HardGapBarrier1.ShellLowerBound.T3D_LargeSieve2Class

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł–Tao Major-Arc Block Split (`T3D_MatomakiRadziwillPart3`)

Contains `norm_bvExp_sub_le` and `major_arc_pointwise_split` (phase freezing on `K` sub-blocks
and residue-class Dirichlet character expansion).
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory
open OpenAI.PrimeGaps

/-- Lipschitz bound `‖bvExp x - bvExp y‖ ≤ 2 * π * |x - y|`. -/
lemma norm_bvExp_sub_le (x y : ℝ) : ‖bvExp x - bvExp y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : bvExp x - bvExp y = bvExp y * (bvExp (x - y) - 1) := by
    rw [mul_sub, mul_one, ← bvExp_add]; congr 1; ring
  rw [hfac, norm_mul, norm_bvExp, one_mul]
  set θ : ℝ := 2 * Real.pi * (x - y)
  have hθ_eq : bvExp (x - y) = Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold bvExp; congr 1; dsimp only [θ]; push_cast; ring
  rw [hθ_eq]
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.sq_norm, Complex.exp_mul_I]
    have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.normSq_apply, hre, him]
    have hid : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ = 2 - 2 * Real.cos θ := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h1 : θ = 2 * (θ / 2) := by ring
      conv_lhs => rw [h1, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
      have habs := Real.abs_sin_le_abs (x := θ / 2)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using h2
    rw [hid, hcos, sq_abs]; nlinarith
  have habs_θ : |θ| = 2 * Real.pi * |x - y| := by
    dsimp only [θ]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [← habs_θ]
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]


/-- Pointwise major-arc block splitting bound: splits `h ∈ Icc 1 H` into `K` sub-blocks of length
`L = H / K` plus remainder `H - K * L`, freezes `bvExp (h * β)` on each sub-block, splits mod `q`,
and bounds each residue class by Dirichlet character sums via `norm_moebius_residue_sum_le_chars`. -/
lemma major_arc_pointwise_split {H K q n : ℕ} [NeZero q] {α : ℝ} {a : ℤ} {Q₀ : ℕ}
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hKL : 1 ≤ H / K)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * (H : ℝ))) :
    let L : ℕ := H / K
    ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
        (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
      (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) + ((K : ℝ) / (H : ℝ)) +
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∑ r ∈ Finset.range q,
          ∑ χ : DirichletCharacter ℂ q,
            ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
              ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                  ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := by
  intro L
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hKL
  have hq_pos : 0 < q := NeZero.pos q
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  have hβ_le : |β| ≤ (Q₀ : ℝ) / (H : ℝ) := by
    calc |β| ≤ (Q₀ : ℝ) / ((q : ℝ) * (H : ℝ)) := happrox
      _ ≤ (Q₀ : ℝ) / (1 * (H : ℝ)) := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq_pos) hH_pos.le
      _ = (Q₀ : ℝ) / (H : ℝ) := by ring
  have hKL_le : K * L ≤ H := Nat.mul_div_le H K
  have hrem_lt : H - K * L < K := by
    have hmod := Nat.div_add_mod H K
    have hlt := Nat.mod_lt H hK
    dsimp only [L]; omega
  -- Split `Icc 1 H` into `Icc 1 (K * L)` and `Ioc (K * L) H`
  have hsplit_top : ∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α) =
      (∑ h ∈ Finset.Icc 1 (K * L), (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)) +
      (∑ h ∈ Finset.Ioc (K * L) H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)) := by
    have hun : Finset.Icc 1 (K * L) ∪ Finset.Ioc (K * L) H = Finset.Icc 1 H := by
      ext h; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (K * L)) (Finset.Ioc (K * L) H) :=
      Finset.disjoint_left.mpr fun h h1 h2 => by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [← hun, Finset.sum_union hdisj]
  have hμ_le1 : ∀ m : ℕ, ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := fun m => by
    by_cases hsq : Squarefree m
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  have hrem_bd : ‖((1 / (H : ℝ) : ℝ) : ℂ) *
      ∑ h ∈ Finset.Ioc (K * L) H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
      (K : ℝ) / (H : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∑ h ∈ Finset.Ioc (K * L) H, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
        ((Finset.Ioc (K * L) H).card : ℝ) := by
      calc _ ≤ ∑ h ∈ Finset.Ioc (K * L) H, ‖(ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _h ∈ Finset.Ioc (K * L) H, (1 : ℝ) := Finset.sum_le_sum fun h _ => by
            rw [norm_mul, norm_bvExp, mul_one]; exact hμ_le1 _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.Ioc (K * L) H).card : ℝ) ≤ (K : ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast hrem_lt.le
    calc (1 / (H : ℝ)) * _ ≤ (1 / (H : ℝ)) * (K : ℝ) := mul_le_mul_of_nonneg_left (h1.trans hcard) (by positivity)
      _ = (K : ℝ) / (H : ℝ) := by ring
  -- Partition `Icc 1 (K * L)` into `K` blocks `k ∈ range K`, `j ∈ Icc 1 L`, `h = k * L + j`
  have hblk_part : ∑ h ∈ Finset.Icc 1 (K * L), (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α) =
      ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Icc 1 L,
        (ArithmeticFunction.moebius (n + (k * L + j)) : ℂ) * bvExp (((k * L + j : ℕ) : ℝ) * α) := by
    rw [Finset.sum_sigma']
    have hL_posN : 0 < L := hKL
    refine Finset.sum_bij (fun h _ => ⟨(h - 1) / L, (h - 1) % L + 1⟩) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_Icc] at hh
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      refine ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega), ⟨by omega, ?_⟩⟩
      have := Nat.mod_lt (h - 1) hL_posN; omega
    · intro h₁ hh₁ h₂ hh₂ heq
      simp only [Finset.mem_Icc] at hh₁ hh₂
      have hqeq : (h₁ - 1) / L = (h₂ - 1) / L := congrArg Sigma.fst heq
      have hreq : (h₁ - 1) % L + 1 = (h₂ - 1) % L + 1 := by
        have := congrArg Sigma.snd heq; simpa using this
      have hmul : L * ((h₁ - 1) / L) = L * ((h₂ - 1) / L) := by rw [hqeq]
      have hd1 := Nat.div_add_mod (h₁ - 1) L
      have hd2 := Nat.div_add_mod (h₂ - 1) L
      omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
      refine ⟨p.1 * L + p.2, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
      · have h1 : p.1 + 1 ≤ K := hp.1
        have h2 : (p.1 + 1) * L ≤ K * L := Nat.mul_le_mul_right L h1
        nlinarith [hp.2.2]
      · ext
        · dsimp only
          have hp2 : 1 ≤ p.2 := hp.2.1
          have hsub : p.1 * L + p.2 - 1 = (p.2 - 1) + L * p.1 := by
            have hc : p.1 * L = L * p.1 := Nat.mul_comm p.1 L
            omega
          rw [hsub, Nat.add_mul_div_left _ _ hL_posN, Nat.div_eq_of_lt (by omega)]; omega
        · dsimp only; refine heq_of_eq ?_
          have hp2 : 1 ≤ p.2 := hp.2.1
          have hp2_le : p.2 ≤ L := hp.2.2
          have hsub : p.1 * L + p.2 - 1 = (p.2 - 1) + L * p.1 := by
            have hc : p.1 * L = L * p.1 := Nat.mul_comm p.1 L
            omega
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
    · intro h hh
      simp only [Finset.mem_Icc] at hh
      have heq : (h - 1) / L * L + ((h - 1) % L + 1) = h := by
        have hd := Nat.div_add_mod (h - 1) L
        have hmul : (h - 1) / L * L = L * ((h - 1) / L) := Nat.mul_comm _ _
        omega
      rw [heq]
  -- Bound each block `k ∈ range K`
  have hblk_bd : ∀ k ∈ Finset.range K,
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 L,
          (ArithmeticFunction.moebius (n + (k * L + j)) : ℂ) * bvExp (((k * L + j : ℕ) : ℝ) * α)‖ ≤
        (1 / (K : ℝ)) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) +
        (1 / (K : ℝ)) * ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
          ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
            ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
              (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := fun k _ => by
    -- Step A: Freeze `bvExp ((k*L + j) * β)` to `bvExp ((k*L) * β)`
    let S_full : ℂ := ∑ j ∈ Finset.Icc 1 L,
      (ArithmeticFunction.moebius (n + (k * L + j)) : ℂ) * bvExp (((k * L + j : ℕ) : ℝ) * α)
    let S_frz : ℂ := bvExp (((k * L : ℕ) : ℝ) * β) *
      ∑ j ∈ Finset.Icc 1 L,
        (ArithmeticFunction.moebius (n + (k * L + j)) : ℂ) * bvExp (((k * L + j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))
    have hdiff_frz : ‖S_full - S_frz‖ ≤ (L : ℝ) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) := by
      have heq : S_full - S_frz = ∑ j ∈ Finset.Icc 1 L,
          (ArithmeticFunction.moebius (n + (k * L + j)) : ℂ) *
          bvExp (((k * L + j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) *
          (bvExp (((k * L + j : ℕ) : ℝ) * β) - bvExp (((k * L : ℕ) : ℝ) * β)) := by
        dsimp only [S_full, S_frz]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hαeq : ((k * L + j : ℕ) : ℝ) * α =
            ((k * L + j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) + ((k * L + j : ℕ) : ℝ) * β := by
          dsimp only [β]; ring
        rw [hαeq, bvExp_add]; ring
      rw [heq]
      calc ‖∑ j ∈ Finset.Icc 1 L, _‖
          ≤ ∑ j ∈ Finset.Icc 1 L, ‖(ArithmeticFunction.moebius (n + (k * L + j)) : ℂ) *
              bvExp (((k * L + j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) *
              (bvExp (((k * L + j : ℕ) : ℝ) * β) - bvExp (((k * L : ℕ) : ℝ) * β))‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Icc 1 L, (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_mul, norm_mul, norm_bvExp, mul_one]
            have hlip := norm_bvExp_sub_le (((k * L + j : ℕ) : ℝ) * β) (((k * L : ℕ) : ℝ) * β)
            have hsub : |((k * L + j : ℕ) : ℝ) * β - ((k * L : ℕ) : ℝ) * β| ≤ (Q₀ : ℝ) / (K : ℝ) := by
              have h1 : ((k * L + j : ℕ) : ℝ) * β - ((k * L : ℕ) : ℝ) * β = (j : ℝ) * β := by push_cast; ring
              rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
              have hjL : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
              have hKL_real : (K : ℝ) * (L : ℝ) ≤ (H : ℝ) := by exact_mod_cast hKL_le
              calc (j : ℝ) * |β| ≤ (L : ℝ) * ((Q₀ : ℝ) / (H : ℝ)) :=
                    mul_le_mul hjL hβ_le (abs_nonneg _) hL_pos.le
                _ = ((L : ℝ) / (H : ℝ)) * (Q₀ : ℝ) := by ring
                _ ≤ (1 / (K : ℝ)) * (Q₀ : ℝ) := by
                    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                    rw [div_le_div_iff₀ hH_pos hK_pos]; linarith
                _ = (Q₀ : ℝ) / (K : ℝ) := by ring
            have hlip2 : ‖bvExp (((k * L + j : ℕ) : ℝ) * β) - bvExp (((k * L : ℕ) : ℝ) * β)‖ ≤
                2 * Real.pi * (Q₀ : ℝ) / (K : ℝ) := by
              calc _ ≤ 2 * Real.pi * |((k * L + j : ℕ) : ℝ) * β - ((k * L : ℕ) : ℝ) * β| := hlip
                _ ≤ 2 * Real.pi * ((Q₀ : ℝ) / (K : ℝ)) :=
                    mul_le_mul_of_nonneg_left hsub (by positivity)
                _ = _ := by ring
            calc ‖(ArithmeticFunction.moebius (n + (k * L + j)) : ℂ)‖ *
                  ‖bvExp (((k * L + j : ℕ) : ℝ) * β) - bvExp (((k * L : ℕ) : ℝ) * β)‖
                ≤ 1 * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) :=
                  mul_le_mul (hμ_le1 _) hlip2 (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
        _ = (L : ℝ) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
    -- Step B: Split `S_frz` into residue classes mod `q` and apply `norm_moebius_residue_sum_le_chars`
    have hfrz_bd : ‖S_frz‖ ≤ ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
        ‖∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
            ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
          (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := by
      dsimp only [S_frz]
      rw [norm_mul, norm_bvExp, one_mul]
      -- Reindex `m = n + k * L + j ∈ Ioc (n + k * L) (n + k * L + L)`
      have hreidx : ∑ j ∈ Finset.Icc 1 L,
            (ArithmeticFunction.moebius (n + (k * L + j)) : ℂ) *
              bvExp (((k * L + j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) =
          bvExp (-((n : ℝ) * ((a : ℝ) / (q : ℝ)))) *
            ∑ m ∈ Finset.Ioc (n + k * L) (n + k * L + L),
              (ArithmeticFunction.moebius m : ℂ) * bvExp ((m : ℝ) * ((a : ℝ) / (q : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => n + (k * L + j)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_Ioc]; omega
        · intro j₁ _ j₂ _ heq; omega
        · intro m hm; simp only [Finset.mem_Ioc] at hm
          exact ⟨m - (n + k * L), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _
          rw [mul_left_comm, ← bvExp_add]
          congr 2; push_cast; ring
      rw [hreidx, norm_mul, norm_bvExp, one_mul]
      -- Partition `Ioc (n + k * L) (n + k * L + L)` by `m % q ∈ range q`
      have hmod_part : ∑ m ∈ Finset.Ioc (n + k * L) (n + k * L + L),
            (ArithmeticFunction.moebius m : ℂ) * bvExp ((m : ℝ) * ((a : ℝ) / (q : ℝ))) =
          ∑ r ∈ Finset.range q, bvExp ((r : ℝ) * ((a : ℝ) / (q : ℝ))) *
            ∑ m ∈ (Finset.Ioc (n + k * L) (n + k * L + L)).filter (fun m => m % q = r),
              (ArithmeticFunction.moebius m : ℂ) := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Ioc (n + k * L) (n + k * L + L))
          (t := Finset.range q) (g := fun m => m % q)
          (fun m _ => Finset.mem_range.mpr (Nat.mod_lt m hq_pos))
          (f := fun m => (ArithmeticFunction.moebius m : ℂ) * bvExp ((m : ℝ) * ((a : ℝ) / (q : ℝ))))
        rw [← hfib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmr : m % q = r := (Finset.mem_filter.mp hm).2
        have hphase : bvExp ((m : ℝ) * ((a : ℝ) / (q : ℝ))) = bvExp ((r : ℝ) * ((a : ℝ) / (q : ℝ))) := by
          have hmdiv : (m : ℝ) = (q : ℝ) * ((m / q : ℕ) : ℝ) + (r : ℝ) := by
            have : m = q * (m / q) + r := by rw [← hmr]; exact (Nat.div_add_mod m q).symm
            exact_mod_cast this
          set kq : ℤ := ((m / q : ℕ) : ℤ)
          have harg : (m : ℝ) * ((a : ℝ) / (q : ℝ)) =
              (r : ℝ) * ((a : ℝ) / (q : ℝ)) + ((kq * a : ℤ) : ℝ) := by
            have hkq : (kq : ℝ) = ((m / q : ℕ) : ℝ) := Int.cast_natCast (m / q)
            rw [hmdiv, Int.cast_mul, hkq]; field_simp [hq_posR.ne']; ring
          rw [harg, bvExp_add_int]
        rw [hphase, mul_comm]
      rw [hmod_part]
      calc ‖∑ r ∈ Finset.range q, _‖
          ≤ ∑ r ∈ Finset.range q, ‖bvExp ((r : ℝ) * ((a : ℝ) / (q : ℝ))) *
              ∑ m ∈ (Finset.Ioc (n + k * L) (n + k * L + L)).filter (fun m => m % q = r),
                (ArithmeticFunction.moebius m : ℂ)‖ := norm_sum_le _ _
        _ = ∑ r ∈ Finset.range q, ‖∑ m ∈ (Finset.Ioc (n + k * L) (n + k * L + L)).filter (fun m => m % q = r),
              (ArithmeticFunction.moebius m : ℂ)‖ := by
            refine Finset.sum_congr rfl fun r _ => by rw [norm_mul, norm_bvExp, one_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr_lt : r < q := Finset.mem_range.mp hr
            have hfl1 : ⌊((n + k * L : ℕ) : ℝ)⌋₊ = n + k * L := Nat.floor_natCast _
            have hfl2 : ⌊((n + k * L : ℕ) : ℝ) + (L : ℝ)⌋₊ = n + k * L + L := by
              rw [← Nat.cast_add, Nat.floor_natCast]
            have hbd := norm_moebius_residue_sum_le_chars hr_lt
              (x := ((n + k * L : ℕ) : ℝ)) (L := (L : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            rw [hfl1, hfl2] at hbd
            exact hbd
    -- Step C: Divide by `H` and use `L / H ≤ 1 / K` and `1 / H ≤ (1 / K) * (1 / (L / d))`
    have hLH : (L : ℝ) / (H : ℝ) ≤ 1 / (K : ℝ) := by
      rw [div_le_div_iff₀ hH_pos hK_pos, one_mul]
      exact_mod_cast (by rw [Nat.mul_comm]; exact hKL_le : L * K ≤ H)
    have htri : ‖S_full‖ ≤ ‖S_full - S_frz‖ + ‖S_frz‖ := by
      have : S_full = (S_full - S_frz) + S_frz := by ring
      conv_lhs => rw [this]
      exact norm_add_le _ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : (1 / (H : ℝ)) * ‖S_full - S_frz‖ ≤ (1 / (K : ℝ)) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) := by
      calc (1 / (H : ℝ)) * ‖S_full - S_frz‖
          ≤ (1 / (H : ℝ)) * ((L : ℝ) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiff_frz (by positivity)
        _ = ((L : ℝ) / (H : ℝ)) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) := by ring
        _ ≤ (1 / (K : ℝ)) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right hLH (by positivity)
    have h2 : (1 / (H : ℝ)) * ‖S_frz‖ ≤
        (1 / (K : ℝ)) * ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
          ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
            ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
              (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := by
      calc (1 / (H : ℝ)) * ‖S_frz‖
          ≤ (1 / (H : ℝ)) * ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
              ‖∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                  ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ :=
            mul_le_mul_of_nonneg_left hfrz_bd (by positivity)
        _ = ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
              (1 / (H : ℝ)) * ‖∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                  ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum ..
        _ ≤ ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
              (1 / (K : ℝ)) * ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
                ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                    ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                  (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun χ _ => ?_
            have hd_pos : 0 < Nat.gcd r q := Nat.gcd_pos_of_pos_right r hq_pos
            have hd_ge1 : (1 : ℝ) ≤ (Nat.gcd r q : ℝ) := by exact_mod_cast hd_pos
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hKL_pos : (0 : ℝ) < (K : ℝ) * (L : ℝ) := by positivity
            have hKL_real : (K : ℝ) * (L : ℝ) ≤ (H : ℝ) := by exact_mod_cast hKL_le
            calc 1 / (H : ℝ) ≤ 1 / ((K : ℝ) * (L : ℝ)) := one_div_le_one_div_of_le hKL_pos hKL_real
              _ = (1 / (K : ℝ)) * (1 / (L : ℝ)) := by ring
              _ ≤ (1 / (K : ℝ)) * (1 / ((L : ℝ) / (Nat.gcd r q : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact one_div_le_one_div_of_le (by positivity) (div_le_self hL_pos.le hd_ge1)
        _ = _ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
    have htri' : (1 / (H : ℝ)) * ‖S_full‖ ≤ (1 / (H : ℝ)) * ‖S_full - S_frz‖ + (1 / (H : ℝ)) * ‖S_frz‖ := by
      have := mul_le_mul_of_nonneg_left htri (show 0 ≤ 1 / (H : ℝ) by positivity)
      linarith
    linarith
  -- Assemble all blocks + remainder
  rw [hsplit_top, mul_add]
  have hmain_bd : ‖((1 / (H : ℝ) : ℝ) : ℂ) *
      ∑ h ∈ Finset.Icc 1 (K * L), (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
      (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) +
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
        ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
          ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
              ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
            (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := by
    rw [hblk_part, Finset.mul_sum]
    calc ‖∑ k ∈ Finset.range K, _‖
        ≤ ∑ k ∈ Finset.range K, ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 L,
            (ArithmeticFunction.moebius (n + (k * L + j)) : ℂ) * bvExp (((k * L + j : ℕ) : ℝ) * α)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range K, ((1 / (K : ℝ)) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) +
            (1 / (K : ℝ)) * ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
              ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
                ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                    ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                  (ArithmeticFunction.moebius m' : ℂ) * χ m'‖) := Finset.sum_le_sum hblk_bd
      _ = (K : ℝ) * ((1 / (K : ℝ)) * (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ))) +
            (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
              ‖((1 / ((L : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
                ∑ m' ∈ Finset.Ioc ⌊((n + k * L : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                    ⌊(((n + k * L : ℕ) : ℝ) + (L : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                  (ArithmeticFunction.moebius m' : ℂ) * χ m'‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      _ = _ := by field_simp [hK_pos.ne']
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- Non-vacuity witness for `T3D_MatomakiRadziwillPart3`. -/
example : ‖bvExp (1 / 2 : ℝ) - bvExp (1 / 4 : ℝ)‖ ≤ 2 * Real.pi * |(1 / 2 : ℝ) - (1 / 4 : ℝ)| :=
  norm_bvExp_sub_le (1 / 2) (1 / 4)

end HardGapBarrier1.ShellLowerBound
