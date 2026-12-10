/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_GonekPart1C_Tail

/-!
# Track 3A — Landau–Gonek Part 1D: Proper Prime-Power & Full Near-Distance Sums

Completes the near-distance von Mangoldt bound `sum_vonMangoldt_div_dist_near`:
1. `sum_proper_primePow_div_dist_near`: `p^k` (`k ≥ 2`) contribution `≤ 200 log(2x) log log(3x)`.
2. `sum_vonMangoldt_div_dist_near`: full `∑_{n ∈ [⌊x/2⌋, ⌈2x⌉], 1 ≤ |x - n|} Λ(n) / |x - n| ≤ 7200 log(2x) log log(3x)`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Real Finset

namespace HardGapBarrier1.LandauGonek

noncomputable section

/-- Proper prime-power (`p^k`, `k ≥ 2`) contribution to the near-distance sum. -/
theorem sum_proper_primePow_div_dist_near {x : ℝ} (hx : 3 / 2 ≤ x) :
    ∑ n ∈ (Finset.Icc (Nat.floor (x / 2)) (Nat.ceil (2 * x))).filter
        (fun n : ℕ => IsPrimePow n ∧ ¬Nat.Prime n ∧ (1 : ℝ) ≤ |x - (n : ℝ)|),
      Λ n / |x - (n : ℝ)| ≤ 200 * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
  have hxpos : 0 < x := by linarith
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hll_ge : (1 / 3 : ℝ) ≤ Real.log (Real.log (3 * x)) := log_log_three_mul_ge_const hx
  set T : Finset ℕ := (Finset.Icc (Nat.floor (x / 2)) (Nat.ceil (2 * x))).filter
    (fun n : ℕ => IsPrimePow n ∧ ¬Nat.Prime n ∧ (1 : ℝ) ≤ |x - (n : ℝ)|)
  set K : ℕ := Nat.log 2 (Nat.ceil (2 * x) + 2) + 1
  let expOf : ℕ → ℕ := fun n => n.factorization n.minFac
  have hexp_spec : ∀ n ∈ T,
      Nat.Prime n.minFac ∧ 2 ≤ expOf n ∧ expOf n ≤ K ∧ n.minFac ^ expOf n = n := by
    intro n hn
    obtain ⟨hnI, hpp, hnotp, _⟩ := Finset.mem_filter.mp hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, hpk⟩ := hpp
    have hmin : n.minFac = p := by
      have hpk_gt1 : 1 < p ^ k := Nat.one_lt_pow hkpos.ne' hp.one_lt
      have hmp : Nat.Prime (p ^ k).minFac := Nat.minFac_prime (by omega)
      have hdvd : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
      rw [← hpk]
      exact ((hp.dvd_iff_eq hmp.ne_one).mp hdvd).symm
    have hfac : expOf n = k := by
      show n.factorization n.minFac = k
      rw [hmin, ← hpk, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self,
        smul_eq_mul, mul_one]
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk
      exact hnotp (hpk ▸ hp)
    have hkK : k ≤ K := by
      have h2k : 2 ^ k ≤ Nat.ceil (2 * x) + 2 := by
        have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have h2 : n ≤ Nat.ceil (2 * x) := (Finset.mem_Icc.mp hnI).2
        omega
      have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2k
      omega
    exact ⟨hmin ▸ hp, hfac ▸ hk2, hfac ▸ hkK, by rw [hmin, hfac, hpk]⟩
  have hmaps : ∀ n ∈ T, expOf n ∈ Finset.Icc 2 K := fun n hn =>
    Finset.mem_Icc.mpr ⟨(hexp_spec n hn).2.1, (hexp_spec n hn).2.2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ k ∈ Finset.Icc 2 K,
      ∑ n ∈ T.filter (fun n : ℕ => expOf n = k), Λ n / |x - (n : ℝ)| ≤
        8 * Real.log (2 * x) / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    set Fk : Finset ℕ := T.filter (fun n : ℕ => expOf n = k)
    have hΛk : ∀ n ∈ Fk, Λ n ≤ (8 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ) := by
      intro n hn
      obtain ⟨hnT, hek⟩ := Finset.mem_filter.mp hn
      obtain ⟨hp, _, _, hpow⟩ := hexp_spec n hnT
      rw [hek] at hpow
      have hΛ_eq : Λ n = Real.log (n.minFac : ℝ) := by
        conv_lhs => rw [← hpow]
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hnle : (n : ℝ) ≤ 2 * x + 1 := by
        have h1 : (n : ℝ) ≤ (Nat.ceil (2 * x) : ℝ) :=
          by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hnT).1).2
        linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * x)]
      have hlogp : (k : ℝ) * Real.log (n.minFac : ℝ) ≤ Real.log (2 * x + 1) := by
        rw [← Real.log_pow]
        have : ((n.minFac : ℝ) ^ k) = (n : ℝ) := by exact_mod_cast hpow
        rw [this]
        have hn0 : (0 : ℝ) < (n : ℝ) := by
          have : 0 < n.minFac ^ k := pow_pos hp.pos k
          rw [hpow] at this; exact_mod_cast this
        exact Real.log_le_log hn0 hnle
      rw [hΛ_eq, le_div_iff₀ hkpos]
      linarith [log_two_mul_add_one_le hx]
    set Fk_near : Finset ℕ := Fk.filter (fun n : ℕ => |x - (n : ℝ)| < Real.sqrt x)
    set Fk_far : Finset ℕ := Fk.filter (fun n : ℕ => Real.sqrt x ≤ |x - (n : ℝ)|)
    have hsplit_k : ∑ n ∈ Fk, Λ n / |x - (n : ℝ)| =
        (∑ n ∈ Fk_near, Λ n / |x - (n : ℝ)|) + ∑ n ∈ Fk_far, Λ n / |x - (n : ℝ)| := by
      have h := Finset.sum_filter_add_sum_filter_not Fk
        (fun n : ℕ => |x - (n : ℝ)| < Real.sqrt x) (fun n : ℕ => Λ n / |x - (n : ℝ)|)
      rw [← h]; congr 1
      refine Finset.sum_congr (Finset.filter_congr fun _ _ => not_lt) fun _ _ => rfl
    rw [hsplit_k]
    have hsep : ∀ n₁ ∈ Fk, ∀ n₂ ∈ Fk, n₁ < n₂ → Real.sqrt x ≤ (n₂ : ℝ) - (n₁ : ℝ) := by
      intro n₁ hn₁ n₂ hn₂ hlt
      obtain ⟨hn₁T, hek₁⟩ := Finset.mem_filter.mp hn₁
      obtain ⟨hn₂T, hek₂⟩ := Finset.mem_filter.mp hn₂
      obtain ⟨hp₁, _, _, hpow₁⟩ := hexp_spec n₁ hn₁T
      obtain ⟨hp₂, _, _, hpow₂⟩ := hexp_spec n₂ hn₂T
      rw [hek₁] at hpow₁; rw [hek₂] at hpow₂
      have hm_lt : n₁.minFac < n₂.minFac := by
        by_contra hge
        have : n₂.minFac ^ k ≤ n₁.minFac ^ k := Nat.pow_le_pow_left (by omega) k
        rw [hpow₁, hpow₂] at this; omega
      have hstep : (n₁.minFac + 1) ^ k ≤ n₂ := by
        rw [← hpow₂]; exact Nat.pow_le_pow_left (by omega) k
      have hm2 : 2 ≤ n₁.minFac := hp₁.two_le
      have hbin : n₁.minFac ^ k + 2 * n₁.minFac ^ (k - 1) ≤ (n₁.minFac + 1) ^ k := by
        have hgeom : ∀ j : ℕ, ∀ m : ℕ, m ^ j + j * m ^ (j - 1) ≤ (m + 1) ^ j := by
          intro j m
          induction j with
          | zero => simp
          | succ d ih =>
            rcases Nat.eq_zero_or_pos d with rfl | hd
            · simp
            · rw [pow_succ, pow_succ]
              have hd1 : d - 1 + 1 = d := by omega
              have hm_pow : m ^ d = m ^ (d - 1) * m := by rw [← pow_succ, hd1]
              have hle : (m ^ d + d * m ^ (d - 1)) * (m + 1) ≤ (m + 1) ^ d * (m + 1) :=
                Nat.mul_le_mul_right _ ih
              have hexp : (m ^ d + d * m ^ (d - 1)) * (m + 1) =
                  m ^ d * m + (d + 1) * m ^ d + d * m ^ (d - 1) := by
                rw [hm_pow]; ring
              have hsub : d + 1 - 1 = d := by omega
              rw [hsub]; omega
        have h1 := hgeom k n₁.minFac
        have h2 : 2 * n₁.minFac ^ (k - 1) ≤ k * n₁.minFac ^ (k - 1) :=
          Nat.mul_le_mul_right _ hk2
        omega
      have hdiff_nat : 2 * n₁.minFac ^ (k - 1) ≤ n₂ - n₁ := by omega
      have hdiffR : 2 * ((n₁.minFac : ℝ) ^ (k - 1)) ≤ (n₂ : ℝ) - (n₁ : ℝ) := by
        have h1 : ((2 * n₁.minFac ^ (k - 1) : ℕ) : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) := by
          exact_mod_cast hdiff_nat
        rw [Nat.cast_sub hlt.le] at h1
        push_cast at h1; exact h1
      have h4n1 : x ≤ 4 * (n₁ : ℝ) := by
        have hlo : Nat.floor (x / 2) ≤ n₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁T).1).1
        have hn1_ge4 : 4 ≤ n₁ := by
          have : 4 ≤ n₁.minFac ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 2)
            (le_trans (Nat.pow_le_pow_left hm2 2) (Nat.pow_le_pow_right (by omega) hk2))
          omega
        have hfl : x / 2 - 1 < (Nat.floor (x / 2) : ℝ) := by linarith [Nat.lt_floor_add_one (x / 2)]
        have hn1R : (Nat.floor (x / 2) : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hlo
        have hn1_4 : (4 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1_ge4
        linarith
      have hpow_ge : (n₁ : ℝ) ≤ ((n₁.minFac : ℝ) ^ (k - 1)) ^ 2 := by
        have h1 : n₁ ≤ (n₁.minFac ^ (k - 1)) ^ 2 := by
          conv_lhs => rw [← hpow₁]
          rw [← pow_mul]
          exact Nat.pow_le_pow_right hp₁.pos (by omega)
        exact_mod_cast h1
      have hsq : Real.sqrt x ≤ 2 * ((n₁.minFac : ℝ) ^ (k - 1)) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [h4n1, hpow_ge]
      linarith
    have hcard_near : Fk_near.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ Fk_near.card := by omega
      obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      set a := s.min' hne
      set c := s.max' hne
      have ha_mem : a ∈ s := Finset.min'_mem s hne
      have hc_mem : c ∈ s := Finset.max'_mem s hne
      have hac : a ≠ c := by
        intro heq
        have hsub1 : s ⊆ {a} := by
          intro y hy
          rw [Finset.mem_singleton]
          have h1 : a ≤ y := Finset.min'_le s y hy
          have h2 : y ≤ a := heq ▸ Finset.le_max' s y hy
          omega
        have hle1 := Finset.card_le_card hsub1
        rw [Finset.card_singleton, hs_card] at hle1; omega
      have hmid_ne : ((s.erase a).erase c).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hac.symm, hc_mem⟩),
          Finset.card_erase_of_mem ha_mem, hs_card]
        omega
      obtain ⟨b, hb⟩ := hmid_ne
      have hbc : b ≠ c := (Finset.mem_erase.mp hb).1
      have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      have hb_mem : b ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
      have hab_lt : a < b := lt_of_le_of_ne (Finset.min'_le s b hb_mem) hba.symm
      have hbc_lt : b < c := lt_of_le_of_ne (Finset.le_max' s b hb_mem) hbc
      have ha_Fk : a ∈ Fk := (Finset.mem_filter.mp (hs_sub ha_mem)).1
      have hb_Fk : b ∈ Fk := (Finset.mem_filter.mp (hs_sub hb_mem)).1
      have hc_Fk : c ∈ Fk := (Finset.mem_filter.mp (hs_sub hc_mem)).1
      have h1 := hsep a ha_Fk b hb_Fk hab_lt
      have h2 := hsep b hb_Fk c hc_Fk hbc_lt
      have ha_abs : |x - (a : ℝ)| < Real.sqrt x := (Finset.mem_filter.mp (hs_sub ha_mem)).2
      have hc_abs : |x - (c : ℝ)| < Real.sqrt x := (Finset.mem_filter.mp (hs_sub hc_mem)).2
      rw [abs_lt] at ha_abs hc_abs
      linarith
    have hnear_bound : ∑ n ∈ Fk_near, Λ n / |x - (n : ℝ)| ≤
        (16 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ) := by
      have hterm : ∀ n ∈ Fk_near, Λ n / |x - (n : ℝ)| ≤ (8 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ) := by
        intro n hn
        have hnFk := (Finset.mem_filter.mp hn).1
        have hge1 : (1 : ℝ) ≤ |x - (n : ℝ)| := (Finset.mem_filter.mp (Finset.mem_filter.mp hnFk).1).2.2.2
        exact (div_le_self ArithmeticFunction.vonMangoldt_nonneg hge1).trans (hΛk n hnFk)
      calc ∑ n ∈ Fk_near, Λ n / |x - (n : ℝ)|
          ≤ (Fk_near.card : ℝ) * ((8 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ)) := by
            calc ∑ n ∈ Fk_near, Λ n / |x - (n : ℝ)|
                ≤ ∑ _ ∈ Fk_near, ((8 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ)) := Finset.sum_le_sum hterm
              _ = _ := by simp
        _ ≤ 2 * ((8 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ)) := by
            have : (Fk_near.card : ℝ) ≤ 2 := by exact_mod_cast hcard_near
            gcongr
        _ = (16 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ) := by ring
    have hcard_far : (Fk_far.card : ℝ) ≤ 2 * Real.sqrt x := by
      have hmaps_p : ∀ n ∈ Fk_far, n.minFac ∈ Finset.Icc 1 (Nat.floor (2 * Real.sqrt x)) := by
        intro n hn
        have hnFk := (Finset.mem_filter.mp hn).1
        obtain ⟨hnT, hek⟩ := Finset.mem_filter.mp hnFk
        obtain ⟨hp, _, _, hpow⟩ := hexp_spec n hnT
        rw [hek] at hpow
        have hnle : (n : ℝ) ≤ 2 * x + 1 := by
          have h1 : (n : ℝ) ≤ (Nat.ceil (2 * x) : ℝ) :=
            by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hnT).1).2
          linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * x)]
        have hp_sq : (n.minFac : ℝ) ^ 2 ≤ 4 * x := by
          have h1 : n.minFac ^ 2 ≤ n := by
            conv_rhs => rw [← hpow]
            exact Nat.pow_le_pow_right hp.pos hk2
          have h1R : (n.minFac : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h1
          linarith
        have hp_le : (n.minFac : ℝ) ≤ 2 * Real.sqrt x := by
          have hsq : (2 * Real.sqrt x) ^ 2 = 4 * x := by
            rw [mul_pow, Real.sq_sqrt hxpos.le]; norm_num
          nlinarith [Real.sqrt_nonneg x]
        exact Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor hp_le⟩
      have hinj_p : Set.InjOn Nat.minFac (Fk_far : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨hn₁T, hek₁⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1
        obtain ⟨hn₂T, hek₂⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn₂).1
        have h1 := (hexp_spec n₁ hn₁T).2.2.2
        have h2 := (hexp_spec n₂ hn₂T).2.2.2
        rw [hek₁] at h1; rw [hek₂] at h2
        rw [← h1, ← h2, heq]
      have hcard_le : Fk_far.card ≤ Nat.floor (2 * Real.sqrt x) := by
        calc Fk_far.card = (Fk_far.image Nat.minFac).card := (Finset.card_image_of_injOn hinj_p).symm
          _ ≤ (Finset.Icc 1 (Nat.floor (2 * Real.sqrt x))).card :=
            Finset.card_le_card fun p hp => by
              obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp; exact hmaps_p n hn
          _ = Nat.floor (2 * Real.sqrt x) := by simp
      exact (Nat.cast_le.mpr hcard_le).trans (Nat.floor_le (by positivity))
    have hfar_bound : ∑ n ∈ Fk_far, Λ n / |x - (n : ℝ)| ≤
        (16 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ) := by
      have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      have hterm : ∀ n ∈ Fk_far, Λ n / |x - (n : ℝ)| ≤
          ((8 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ)) / Real.sqrt x := by
        intro n hn
        obtain ⟨hnFk, hge_s⟩ := Finset.mem_filter.mp hn
        exact div_le_div₀ (by positivity) (hΛk n hnFk) hsqrt_pos hge_s
      calc ∑ n ∈ Fk_far, Λ n / |x - (n : ℝ)|
          ≤ (Fk_far.card : ℝ) * (((8 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ)) / Real.sqrt x) := by
            calc ∑ n ∈ Fk_far, Λ n / |x - (n : ℝ)|
                ≤ ∑ _ ∈ Fk_far, (((8 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ)) / Real.sqrt x) :=
                  Finset.sum_le_sum hterm
              _ = _ := by simp
        _ ≤ (2 * Real.sqrt x) * (((8 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ)) / Real.sqrt x) := by
            gcongr
        _ = (16 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ) := by
            field_simp [hsqrt_pos.ne']; ring
    calc (∑ n ∈ Fk_near, Λ n / |x - (n : ℝ)|) + ∑ n ∈ Fk_far, Λ n / |x - (n : ℝ)|
        ≤ (16 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ) + (16 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ) :=
          add_le_add hnear_bound hfar_bound
      _ = (32 / 5 : ℝ) * Real.log (2 * x) / (k : ℝ) := by ring
      _ ≤ 8 * Real.log (2 * x) / (k : ℝ) := by gcongr; norm_num
  have hharmK := harmonic_natLog_le hx
  calc ∑ k ∈ Finset.Icc 2 K, ∑ n ∈ T.filter (fun n : ℕ => expOf n = k), Λ n / |x - (n : ℝ)|
      ≤ ∑ k ∈ Finset.Icc 2 K, 8 * Real.log (2 * x) / (k : ℝ) := Finset.sum_le_sum hfiber
    _ = 8 * Real.log (2 * x) * ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 8 * Real.log (2 * x) * (harmonic K : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [harmonic_eq_sum_Icc]; push_cast
        have hrew : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ = ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) :=
          Finset.sum_congr rfl fun k _ => by simp [one_div]
        rw [hrew]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
          fun _ _ _ => by positivity
    _ ≤ 8 * Real.log (2 * x) * (10 * Real.log (Real.log (3 * x))) :=
        mul_le_mul_of_nonneg_left hharmK (by positivity)
    _ ≤ 200 * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by nlinarith [hlog2x_pos, hll_ge]

/-- **Combined near-distance von Mangoldt sum** for all `3 / 2 ≤ x`:
`∑_{n ∈ [⌊x/2⌋, ⌈2x⌉], |x - n| ≥ 1} Λ(n) / |x - n| ≤ 7200 * log (2 * x) * log (log (3 * x))`. -/
theorem sum_vonMangoldt_div_dist_near {x : ℝ} (hx : 3 / 2 ≤ x) :
    ∑ n ∈ (Finset.Icc (Nat.floor (x / 2)) (Nat.ceil (2 * x))).filter
        (fun n : ℕ => (1 : ℝ) ≤ |x - (n : ℝ)|),
      Λ n / |x - (n : ℝ)| ≤ 7200 * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
  set I : Finset ℕ := (Finset.Icc (Nat.floor (x / 2)) (Nat.ceil (2 * x))).filter
    (fun n : ℕ => (1 : ℝ) ≤ |x - (n : ℝ)|)
  have hzero : ∑ n ∈ I, Λ n / |x - (n : ℝ)| =
      ∑ n ∈ I.filter IsPrimePow, Λ n / |x - (n : ℝ)| := by
    rw [← Finset.sum_filter_add_sum_filter_not I IsPrimePow (fun n : ℕ => Λ n / |x - (n : ℝ)|)]
    have h0 : ∑ n ∈ I.filter (fun n : ℕ => ¬IsPrimePow n), Λ n / |x - (n : ℝ)| = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2, zero_div]
    linarith
  rw [hzero, ← Finset.sum_filter_add_sum_filter_not (I.filter IsPrimePow) Nat.Prime]
  have hp_eq : (I.filter IsPrimePow).filter Nat.Prime =
      (Finset.Icc (Nat.floor (x / 2)) (Nat.ceil (2 * x))).filter
        (fun n : ℕ => Nat.Prime n ∧ (1 : ℝ) ≤ |x - (n : ℝ)|) := by
    ext n; simp only [I, Finset.mem_filter]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ => ⟨h1, h3, h2⟩,
      fun ⟨h1, h3, h2⟩ => ⟨⟨⟨h1, h2⟩, h3.isPrimePow⟩, h3⟩⟩
  have hpp_eq : (I.filter IsPrimePow).filter (fun n : ℕ => ¬Nat.Prime n) =
      (Finset.Icc (Nat.floor (x / 2)) (Nat.ceil (2 * x))).filter
        (fun n : ℕ => IsPrimePow n ∧ ¬Nat.Prime n ∧ (1 : ℝ) ≤ |x - (n : ℝ)|) := by
    ext n; simp only [I, Finset.mem_filter]; tauto
  rw [hp_eq, hpp_eq]
  linarith [sum_prime_div_dist_near hx, sum_proper_primePow_div_dist_near hx]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_vonMangoldt_div_dist_near` instantiated at `x = 2`. -/
example :
    (∑ n ∈ (Finset.Icc (Nat.floor ((2 : ℝ) / 2)) (Nat.ceil (2 * (2 : ℝ)))).filter
        (fun n : ℕ => (1 : ℝ) ≤ |(2 : ℝ) - (n : ℝ)|),
      Λ n / |(2 : ℝ) - (n : ℝ)|) ≤ 7200 * Real.log (2 * 2) * Real.log (Real.log (3 * 2)) :=
  sum_vonMangoldt_div_dist_near (by norm_num)

end HardGapBarrier1.LandauGonek
