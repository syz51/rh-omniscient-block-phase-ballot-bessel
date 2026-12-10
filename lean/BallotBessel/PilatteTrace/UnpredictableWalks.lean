/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteTrace.UnpredictableLift
import BallotBessel.PilatteTrace.UnpredictableWords
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §12.3 (Part 2): Contribution of Unpredictable Walks (Proposition 12.1)

This module completes Pilatte (`arXiv:2310.19357`) §12:
- `tri_of_unp_subtuple`: lifting Proposition 12.10 patterns on compressed words to Lemmas 12.15–12.17
  after avoiding unlit indices `U`;
- **Pilatte Proposition 12.1 (explicit non-asymptotic form)** (`pilatte_prop_12_1_explicit`) and
  its `E_{S,L,U,r}` corollary (`pilatte_unpredictable_E_bound`).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open scoped BigOperators
open Finset BallotBessel.PilatteWalks

noncomputable section

/-- Core §12.3 sub-tuple bridge: if `u ∈ Red_{R, S_u, L_u}` avoids `U_u` (`|U_u| ≤ U_max`) outside
`S_u ∪ L_u` and `(compressWord (blockWord P u j)).2` is NOT `t_pred`-predictable, then either
`concatNeg u` or `concatNeg (u ∘ Fin.rev)` satisfies a `2`-interval triangular system of `s_tri / 4`
constraints with shift `≤ R * H_max`. -/
theorem tri_of_unp_subtuple {J' R : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hRH₀ : (R : ℝ) < H₀)
    {H_max L U_max t_pred m₀ m₁ s_tri : ℕ}
    {S_u L_u U_u : Finset (Fin R × Fin J')} {u : Fin R → ℤ}
    (hHmax : ∀ i : Fin R, (u i).natAbs ≤ H_max)
    (hu : InRedRSL P L S_u L_u u)
    (hpart : ∀ ij : Fin R × Fin J', ij ∈ S_u ∨ ij ∈ L_u ∨ ij ∈ U_u)
    (hU_le : U_u.card ≤ U_max)
    {j : Fin J'} (hunp : ¬ IsTPredictable t_pred (compressWord (fun i : Fin R => dPrime P (u i) j)).2)
    (hs : 1 ≤ s_tri) (hRL : 4 * R ≤ s_tri * L)
    (hm1 : 20 * s_tri ^ 2 ≤ m₁)
    (hm0 : (2 * U_max + 1) * (m₁ + 2) + 2 * U_max ≤ m₀)
    (ht : (8 * m₀ + 1) ^ 12 + 2 ≤ t_pred) :
    SatisfiesTriangularSystemWith P (concatNeg u) 2 (s_tri / 4) (R * H_max) ∨
    SatisfiesTriangularSystemWith P (concatNeg (u ∘ Fin.rev)) 2 (s_tri / 4) (R * H_max) := by
  classical
  have hm0_pos : 1 ≤ m₀ := by nlinarith
  let v : Fin R → ℕ := fun i => dPrime P (u i) j
  let w := (compressWord v).2
  let emb := (runStarts v).orderEmbOfFin rfl
  have hw_red : IsReducedWord w := compressWord_isReduced v
  have hdvd_iff : ∀ (i : Fin R) (p : ℕ), p ∈ P j → (p ∣ (u i).natAbs ↔ v i = p) := fun i p hp => by
    constructor
    · intro hdvd; exact ((prime_dvd_natAbs_unique hP (hu.1 i) j).2.2 p hp hdvd).symm
    · intro heq; rw [← heq]; exact (prime_dvd_natAbs_unique hP (hu.1 i) j).2.1
  rcases pilatte_prop_12_10 w hm0_pos ht hunp with hrep | hpat2
  · -- Case 1: `HasSeparatedReps w m₀` → avoid `U_u` → `pilatte_lemma_12_15`
    obtain ⟨kw, lw, hkl, hsep, hweq⟩ := hrep
    let x : Fin m₀ → Fin R := fun i => emb (kw i)
    let y : Fin m₀ → Fin R := fun i => emb (lw i)
    have hxy_lt : ∀ i : Fin m₀, x i < y i := fun i => emb.strictMono (hkl i)
    have hsep_xy : ∀ (i : Fin m₀) (hi : i.1 + 1 < m₀), y i < x ⟨i.1 + 1, hi⟩ :=
      fun i hi => emb.strictMono (hsep i hi)
    let Bad := Finset.univ.filter fun i : Fin m₀ =>
      ∃ a ∈ U_u, x i ≤ a.1 ∧ (if h : i.1 + 1 < m₀ then a.1 < x ⟨i.1 + 1, h⟩ else a.1 ≤ y i)
    have hBad_card : Bad.card ≤ U_max := by
      have hex_a : ∀ i ∈ Bad, ∃ a ∈ U_u, x i ≤ a.1 ∧ (if h : i.1 + 1 < m₀ then a.1 < x ⟨i.1 + 1, h⟩ else a.1 ≤ y i) :=
        fun i hi => (Finset.mem_filter.mp hi).2
      let pick : Fin m₀ → Fin R × Fin J' := fun i =>
        if h : i ∈ Bad then Classical.choose (hex_a i h) else (x ⟨0, hm0_pos⟩, j)
      have hpick_sub : Bad.image pick ⊆ U_u := fun a ha => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        dsimp only [pick]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hex_a i hi)).1
      have hpick_inj : Set.InjOn pick ↑Bad := by
        intro i₁ h1 i₂ h2 heq
        have h1' : i₁ ∈ Bad := Finset.mem_coe.mp h1
        have h2' : i₂ ∈ Bad := Finset.mem_coe.mp h2
        have hs1 := (Classical.choose_spec (hex_a i₁ h1')).2
        have hs2 := (Classical.choose_spec (hex_a i₂ h2')).2
        have haeq : Classical.choose (hex_a i₁ h1') = Classical.choose (hex_a i₂ h2') := by
          dsimp only [pick] at heq; rwa [dite_eq_left h1', dite_eq_left h2'] at heq
        rw [haeq] at hs1
        by_contra hne
        have hx_mono : StrictMono x := by
          intro a b hab
          have hind : ∀ (k : ℕ) (hk : k < m₀), a.1 < k → x a < x ⟨k, hk⟩ := by
            intro k; induction k with
            | zero => intro _ h; omega
            | succ k ih =>
              intro hk hlt
              have hprev : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ :=
                lt_trans (hxy_lt ⟨k, by omega⟩) (hsep_xy ⟨k, by omega⟩ hk)
              by_cases he : a.1 = k
              · exact (show a = ⟨k, by omega⟩ from Fin.ext he) ▸ hprev
              · exact lt_trans (ih (by omega) (by omega)) hprev
          exact hind b.1 b.2 hab
        have hstep_le : ∀ a b : Fin m₀, a < b → ∀ (h : a.1 + 1 < m₀), x ⟨a.1 + 1, h⟩ ≤ x b := fun a b hab h =>
          hx_mono.monotone (show a.1 + 1 ≤ b.1 from hab)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1m : i₁.1 + 1 < m₀ := by have := i₂.2; have : i₁.1 < i₂.1 := hlt; omega
          rw [dite_eq_left h1m] at hs1
          exact not_lt.mpr (le_trans (hstep_le i₁ i₂ hlt h1m) hs2.1) hs1.2
        · have h2m : i₂.1 + 1 < m₀ := by have := i₁.2; have : i₂.1 < i₁.1 := hgt; omega
          rw [dite_eq_left h2m] at hs2
          exact not_lt.mpr (le_trans (hstep_le i₂ i₁ hgt h2m) hs1.1) hs2.2
      calc Bad.card = (Bad.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
        _ ≤ U_u.card := Finset.card_le_card hpick_sub
        _ ≤ U_max := hU_le
    have hclean_cond : (Bad.card + 1) * m₁ + Bad.card ≤ m₀ := by nlinarith
    obtain ⟨a₀, ha₀, hclean⟩ := exists_clean_subinterval Bad m₁ hclean_cond
    let x' : Fin m₁ → Fin R := fun t => x ⟨a₀ + t.1, by have := t.2; omega⟩
    let y' : Fin m₁ → Fin R := fun t => y ⟨a₀ + t.1, by have := t.2; omega⟩
    have hm1_L : 4 * R ≤ m₁ * L := le_trans hRL (Nat.mul_le_mul_right L (by nlinarith))
    have htri := pilatte_lemma_12_15 hP hRH₀ hu hm1_L x' y' (fun t => v (x' t))
      (fun t => by
        let t0 : Fin m₀ := ⟨a₀ + t.1, by have := t.2; omega⟩
        have hlt_kw : (kw t0).1 < (lw t0).1 := hkl t0
        have hlw_lt : (lw t0).1 < (compressWord v).1 := (lw t0).2
        have hne_adj : (kw t0).1 + 1 < (lw t0).1 := by
          by_contra hle; push Not at hle
          have heq1 : (⟨(kw t0).1 + 1, by omega⟩ : Fin (compressWord v).1) = lw t0 := Fin.ext (by dsimp; omega)
          have hred_step := hw_red (kw t0) (by omega)
          rw [heq1] at hred_step; exact hred_step (hweq t0).symm
        let mid : Fin (compressWord v).1 := ⟨(kw t0).1 + 1, by omega⟩
        have hp_mem : v (x' t) ∈ P j := (prime_dvd_natAbs_unique hP (hu.1 (x' t)) j).1
        refine ⟨hxy_lt t0, dPrime_prime hP (hu.1 (x' t)) j,
          (prime_dvd_natAbs_unique hP (hu.1 (x' t)) j).2.1, ?_,
          emb mid, emb.strictMono (by show (kw t0).1 < (kw t0).1 + 1; omega), emb.strictMono hne_adj, ?_⟩
        · rw [hdvd_iff (y' t) (v (x' t)) hp_mem]; exact (hweq t0).symm
        · rw [hdvd_iff (emb mid) (v (x' t)) hp_mem]
          exact hw_red (kw t0) (by omega))
      (fun t ht => hsep_xy ⟨a₀ + t.1, by omega⟩ (by dsimp; omega))
      (fun k j' i0 h1 h2 => by
        rcases hpart (k, j') with hS | hL | hU
        · exact Or.inl hS
        · exact Or.inr hL
        · exfalso
          have hm1_pos : 0 < m₁ := by nlinarith
          let S_le := Finset.univ.filter fun t : Fin m₁ => x' t ≤ k
          have hSle_ne : S_le.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          set tm := S_le.max' hSle_ne
          have htm_le : x' tm ≤ k := (Finset.mem_filter.mp (Finset.max'_mem S_le hSle_ne)).2
          apply hclean tm
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (k, j'), hU, htm_le, ?_⟩
          by_cases hnext : tm.1 + 1 < m₁
          · have hlt_m0 : a₀ + tm.1 + 1 < m₀ := by omega
            rw [dite_eq_left hlt_m0]
            by_contra hge; push Not at hge
            have hmem_next : (⟨tm.1 + 1, hnext⟩ : Fin m₁) ∈ S_le :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
            have hle := Finset.le_max' S_le ⟨tm.1 + 1, hnext⟩ hmem_next
            have : tm.1 + 1 ≤ tm.1 := hle; omega
          · have htm_last : tm = ⟨m₁ - 1, by omega⟩ := Fin.ext (by dsimp; have := tm.2; omega)
            split_ifs with hlt_m0
            · exact lt_of_le_of_lt (htm_last ▸ h2) (hsep_xy ⟨a₀ + tm.1, by omega⟩ hlt_m0)
            · exact htm_last ▸ h2)
    left
    exact satisfiesTriangularSystemWith_mono (by decide) (Nat.div_le_div_right (by nlinarith))
      (Nat.zero_le _) (lift_tri_to_concatNeg htri)
  · -- Case 2: `HasUnpPattern2 w m₀` → lift to `u` → `tri_of_unp_pat2_inc` on `u` or `u ∘ Fin.rev`
    obtain ⟨xw, zw, yw, hxz_w, hy_w, hdisj_w, hmatch_w, hqi_w, hpi_w⟩ := hpat2
    let xu : Fin (m₀ + 1) → Fin R := fun i => emb (xw i)
    let zu : Fin m₀ → Fin R := fun i => emb (zw i)
    let yu : Fin (m₀ + 1) → Fin R := fun i => emb (yw i)
    have hqi_u : ∀ (i : Fin m₀) (k : Fin R),
        (min (xu 0) (xu i.castSucc) ≤ k ∧ k ≤ max (xu 0) (xu i.castSucc) ∨
         min (yu 0) (yu i.succ) ≤ k ∧ k ≤ max (yu 0) (yu i.succ)) →
        ¬ (dPrime P (u (zu i)) j ∣ (u k).natAbs) := by
      intro i k hk hdvd
      have hvk : v k = v (zu i) := (hdvd_iff k (v (zu i)) (prime_dvd_natAbs_unique hP (hu.1 (zu i)) j).1).mp hdvd
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hmin_eq : min (xu 0) (xu i.castSucc) = emb (min (xw 0) (xw i.castSucc)) := (emb.monotone.map_min).symm
        have hmax_eq : max (xu 0) (xu i.castSucc) = emb (max (xw 0) (xw i.castSucc)) := (emb.monotone.map_max).symm
        rw [hmin_eq] at h1; rw [hmax_eq] at h2
        obtain ⟨r, hr1, hr2, hvr⟩ := runStart_mem_span v (min_le_max) h1 h2
        exact hqi_w i r (Or.inl ⟨hr1, hr2⟩) (hvr.symm.trans hvk)
      · have hmin_eq : min (yu 0) (yu i.succ) = emb (min (yw 0) (yw i.succ)) := (emb.monotone.map_min).symm
        have hmax_eq : max (yu 0) (yu i.succ) = emb (max (yw 0) (yw i.succ)) := (emb.monotone.map_max).symm
        rw [hmin_eq] at h1; rw [hmax_eq] at h2
        obtain ⟨r, hr1, hr2, hvr⟩ := runStart_mem_span v (min_le_max) h1 h2
        exact hqi_w i r (Or.inr ⟨hr1, hr2⟩) (hvr.symm.trans hvk)
    have hpi_u : ∀ (i : Fin m₀) (k : Fin R),
        min (xu 0) (zu i) ≤ k → k ≤ max (xu 0) (zu i) →
        ¬ (dPrime P (u (xu i.succ)) j ∣ (u k).natAbs) := by
      intro i k h1 h2 hdvd
      have hvk : v k = v (xu i.succ) := (hdvd_iff k (v (xu i.succ)) (prime_dvd_natAbs_unique hP (hu.1 (xu i.succ)) j).1).mp hdvd
      have hmin_eq : min (xu 0) (zu i) = emb (min (xw 0) (zw i)) := (emb.monotone.map_min).symm
      have hmax_eq : max (xu 0) (zu i) = emb (max (xw 0) (zw i)) := (emb.monotone.map_max).symm
      rw [hmin_eq] at h1; rw [hmax_eq] at h2
      obtain ⟨r, hr1, hr2, hvr⟩ := runStart_mem_span v (min_le_max) h1 h2
      exact hpi_w i r ⟨hr1, hr2⟩ (hvr.symm.trans hvk)
    rcases hxz_w with hinc | hdec
    · left
      have hx_m : StrictMono xu := Fin.strictMono_iff_lt_succ.mpr fun i =>
        emb.strictMono (lt_trans (hinc i).1 (hinc i).2)
      refine tri_of_unp_pat2_inc hP hRH₀ hHmax hu hpart hU_le hs hRL hm1 hm0 xu zu yu
        (fun i => ⟨emb.strictMono (hinc i).1, emb.strictMono (hinc i).2⟩)
        (hy_w.imp (fun h => emb.strictMono.comp h) (fun h => emb.strictMono.comp_strictAnti h))
        (hdisj_w.imp (fun h a b => emb.strictMono (h a b)) (fun h a b => emb.strictMono (h a b)))
        (fun i => hmatch_w i)
        (fun i k hk => hqi_u i k (hk.imp (fun h => by
          rw [min_eq_left (hx_m.monotone (Fin.zero_le _)), max_eq_right (hx_m.monotone (Fin.zero_le _))]; exact h) id))
        (fun i k h1 h2 => hpi_u i k
          (by rw [min_eq_left (le_trans (hx_m.monotone (Fin.zero_le _)) (emb.strictMono (hinc i).1).le)]; exact h1)
          (by rw [max_eq_right (le_trans (hx_m.monotone (Fin.zero_le _)) (emb.strictMono (hinc i).1).le)]; exact h2))
    · right
      let xur : Fin (m₀ + 1) → Fin R := fun i => (xu i).rev
      let zur : Fin m₀ → Fin R := fun i => (zu i).rev
      let yur : Fin (m₀ + 1) → Fin R := fun i => (yu i).rev
      have hU_rev : (pullLset Fin.rev U_u).card ≤ U_max := by
        have hbij : (pullLset Fin.rev U_u).card = U_u.card := by
          refine Finset.card_nbij (fun ij : Fin R × Fin J' => (ij.1.rev, ij.2))
            (fun ij hij => (Finset.mem_filter.mp hij).2)
            (fun a _ b _ h => Prod.ext (Fin.rev_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
            (fun ij hij => ⟨(ij.1.rev, ij.2), Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa using hij⟩), by simp⟩)
        omega
      refine tri_of_unp_pat2_inc hP hRH₀ (fun i => hHmax i.rev) (inRedRSL_rev hu)
        (fun ij => by
          rcases hpart (ij.1.rev, ij.2) with hS | hL | hU
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
          · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩))
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)))
        hU_rev hs hRL hm1 hm0 xur zur yur
        (fun i => ⟨Fin.rev_lt_rev.mpr (emb.strictMono (hdec i).2), Fin.rev_lt_rev.mpr (emb.strictMono (hdec i).1)⟩)
        (hy_w.elim (fun h => Or.inr fun a b hab => Fin.rev_lt_rev.mpr (emb.strictMono (h hab)))
          (fun h => Or.inl fun a b hab => Fin.rev_lt_rev.mpr (emb.strictMono (h hab))))
        (hdisj_w.elim (fun h => Or.inr fun a b => Fin.rev_lt_rev.mpr (emb.strictMono (h a b)))
          (fun h => Or.inl fun a b => Fin.rev_lt_rev.mpr (emb.strictMono (h a b))))
        (fun i => by dsimp [Function.comp, xur, yur]; rw [Fin.rev_rev, Fin.rev_rev]; exact hmatch_w i)
        (fun i k hk => by
          dsimp [Function.comp, zur]; rw [Fin.rev_rev]
          refine hqi_u i k.rev ?_
          rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            have hx_a : StrictAnti xu := Fin.strictAnti_iff_succ_lt.mpr fun t =>
              emb.strictMono (lt_trans (hdec t).1 (hdec t).2)
            rw [min_eq_right (hx_a.antitone (Fin.zero_le _)), max_eq_left (hx_a.antitone (Fin.zero_le _))]
            exact ⟨Fin.rev_le_rev.mp (by simpa [xur] using h2), Fin.rev_le_rev.mp (by simpa [xur] using h1)⟩
          · right
            have hmin_r : min (yu 0) (yu i.succ) = (max (yur 0) (yur i.succ)).rev := by
              rcases le_total (yu 0) (yu i.succ) with hle | hle
              · rw [min_eq_left hle, max_eq_left (Fin.rev_le_rev.mpr hle)]; simp
              · rw [min_eq_right hle, max_eq_right (Fin.rev_le_rev.mpr hle)]; simp
            have hmax_r : max (yu 0) (yu i.succ) = (min (yur 0) (yur i.succ)).rev := by
              rcases le_total (yu 0) (yu i.succ) with hle | hle
              · rw [max_eq_right hle, min_eq_right (Fin.rev_le_rev.mpr hle)]; simp
              · rw [max_eq_left hle, min_eq_left (Fin.rev_le_rev.mpr hle)]; simp
            rw [hmin_r, hmax_r]; exact ⟨Fin.rev_le_rev.mpr h2, Fin.rev_le_rev.mpr h1⟩)
        (fun i k h1 h2 => by
          dsimp [Function.comp, xur]; rw [Fin.rev_rev]
          have hx_a : StrictAnti xu := Fin.strictAnti_iff_succ_lt.mpr fun t =>
            emb.strictMono (lt_trans (hdec t).1 (hdec t).2)
          have hzu_le : zu i ≤ xu 0 := le_trans (emb.strictMono (hdec i).2).le (hx_a.antitone (Fin.zero_le _))
          refine hpi_u i k.rev (by rw [min_eq_right hzu_le]; exact Fin.rev_le_rev.mp (by simpa [zur] using h2))
            (by rw [max_eq_left hzu_le]; exact Fin.rev_le_rev.mp (by simpa [xur] using h1)))

/-! ### 4. Pilatte Proposition 12.1 (Explicit Form & `E`-Bound Corollary) -/

/-- **Pilatte Proposition 12.1 (explicit non-asymptotic form):**
For `S ⊔ Lset ⊔ U = Fin (2 * K) × Fin J'` with `U.card ≤ U_max`, `r ≤ K`, `(2 * K : ℝ) < H₀`,
and `t_pred ≥ (8 * m₀ + 1)^12 + 2` where `m₀ ≥ (2*U_max + 1)*(m₁ + 2) + 2*U_max`, `m₁ ≥ 20*s_tri^2`,
`8 * K ≤ s_tri * L`, every `d ∈ Unp_SLr P L K S Lset r t_pred` yields a triangular system of
`T = s_tri / 4` constraints on `concatNeg d : Fin (4*K) → ℤ` with shift `≤ 2 * K * H_max`, whence
`pilatte_lemma_11_6` bounds `∑ d ∈ Unp_SLr, ∏ p ∈ dStarSet P d, 1/p`. -/
theorem pilatte_prop_12_1_explicit {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H)
    {H_max : ℕ} (hHmax : ∀ d ∈ primeProducts P, d ≤ H_max)
    (h2KH₀ : ((2 * K : ℕ) : ℝ) < H₀)
    {L : ℕ} {S Lset U : Finset (Fin (2 * K) × Fin J')} (hpart : IsPartition3 S Lset U)
    {r U_max t_pred m₀ m₁ s_tri : ℕ} (hr : r ≤ K) (hU : U.card ≤ U_max)
    (hs : 1 ≤ s_tri) (hKL : 8 * K ≤ s_tri * L)
    (hm1 : 20 * s_tri ^ 2 ≤ m₁)
    (hm0 : (2 * U_max + 1) * (m₁ + 2) + 2 * U_max ≤ m₀)
    (ht : (8 * m₀ + 1) ^ 12 + 2 ≤ t_pred) :
    ∑ d ∈ Unp_SLr P L K S Lset r t_pred, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ (4 * K) * ((4 * K * J' : ℕ) : ℝ) ^ (4 * K * J') *
        ((((4 * K + 1 : ℕ) : ℝ) ^ 20 * ((4 * K * J' : ℕ) : ℝ) ^ 2) ^ (s_tri / 4)) *
        ((2 * (2 * K * H_max) + 1 : ℕ) : ℝ) * (max 1 V) ^ (4 * K * J') *
        ((2 + Real.log H) / H₀) ^ (s_tri / 4) := by
  classical
  let Unp := Unp_SLr P L K S Lset r t_pred
  have h4K : 2 * (2 * K) = 4 * K := by ring
  let 𝒯' : Finset (Fin (2 * (2 * K)) → ℤ) := Unp.image concatNeg
  have hsum_eq : ∑ d ∈ Unp, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) =
      ∑ v ∈ 𝒯', ∏ p ∈ dStarSet P v, (1 / (p : ℝ)) := by
    rw [Finset.sum_image (fun a _ b _ h => concatNeg_inj h)]
    exact Finset.sum_congr rfl fun d _ => by rw [dStarSet_concatNeg]
  rw [hsum_eq]
  have h𝒯_mem : ∀ v ∈ 𝒯', ∀ i, v i ∈ signedPrimeProducts P := by
    intro v hv; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    exact concatNeg_mem ((mem_D_SLr_iff P L K S Lset r d).mp (Finset.mem_sdiff.mp hd).1).1
  have h𝒯_tri : ∀ v ∈ 𝒯', SatisfiesTriangularSystem P v (s_tri / 4) (2 * K * H_max) := by
    intro v hv; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    have hd_D := (mem_D_SLr_iff P L K S Lset r d).mp (Finset.mem_sdiff.mp hd).1
    have hd_notP : ¬ IsPredictableWalk P L K S Lset r t_pred d := fun hP' =>
      (Finset.mem_sdiff.mp hd).2 ((mem_Prd_SLr_iff P L K S Lset r t_pred d).mpr hP')
    have hnot_all : ¬ ∀ j : Fin J',
        IsTPredictable t_pred (compressWord (subWord1 P d j)).2 ∧
        IsTPredictable t_pred (compressWord (subWord2 P d j)).2 ∧
        IsTPredictable t_pred (compressWord (subWord3 P d r hr j)).2 := fun hall =>
      hd_notP ⟨hd_D, fun _ j => hall j⟩
    push Not at hnot_all
    obtain ⟨j, hj⟩ := hnot_all
    have hd_abs : ∀ i : Fin (2 * K), (d i).natAbs ≤ H_max := fun i =>
      hHmax (d i).natAbs (mem_signedPrimeProducts_iff.mp (hd_D.1 i))
    have hpull_part : ∀ {R : ℕ} (f : Fin R → Fin (2 * K)),
        ∀ ij : Fin R × Fin J', ij ∈ pullLset f S ∨ ij ∈ pullLset f Lset ∨ ij ∈ pullLset f U := by
      intro R f ij
      have hm : (f ij.1, ij.2) ∈ S ∪ Lset ∪ U := hpart.2.2.2.symm ▸ Finset.mem_univ _
      rcases Finset.mem_union.mp hm with hSL | hU'
      · rcases Finset.mem_union.mp hSL with hS' | hL'
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL'⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'⟩))
    have hpull_U : ∀ {R : ℕ} (f : Fin R → Fin (2 * K)), Function.Injective f →
        (pullLset f U).card ≤ U_max := by
      intro R f hfinj
      have hsub : (pullLset f U).image (fun ij : Fin R × Fin J' => (f ij.1, ij.2)) ⊆ U := fun x hx => by
        obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hij).2
      have hinj : Set.InjOn (fun ij : Fin R × Fin J' => (f ij.1, ij.2)) ↑(pullLset f U) :=
        fun a _ b _ h => Prod.ext (hfinj (Prod.mk.inj h).1) (Prod.mk.inj h).2
      exact le_trans (Finset.card_image_of_injOn hinj ▸ Finset.card_le_card hsub) hU
    have hlift_from : ∀ {R : ℕ} (f : Fin R → Fin (2 * K)), Function.Injective f → R ≤ 2 * K →
        (∀ a b : ℕ, b ≤ R → IsUnionOfIntervals 2 ((Finset.univ.filter fun i : Fin R => a ≤ i.1 ∧ i.1 < b).image f)) →
        (SatisfiesTriangularSystemWith P (concatNeg (d ∘ f)) 2 (s_tri / 4) (R * H_max) ∨
         SatisfiesTriangularSystemWith P (concatNeg ((d ∘ f) ∘ Fin.rev)) 2 (s_tri / 4) (R * H_max)) →
        SatisfiesTriangularSystem P (concatNeg d) (s_tri / 4) (2 * K * H_max) := by
      intro R f hfinj hRle hfint hor
      rcases hor with h1 | h2
      · exact satisfiesTriangularSystem_of_with (by decide : 2 * (2 + 2) ≤ 10)
          (satisfiesTriangularSystemWith_mono le_rfl le_rfl (Nat.mul_le_mul_right H_max hRle)
            (lift_concatNeg_along hfinj hfint h1))
      · exact satisfiesTriangularSystem_of_with (by decide : 2 * (2 + 2) ≤ 10)
          (satisfiesTriangularSystemWith_mono le_rfl le_rfl (Nat.mul_le_mul_right H_max hRle)
            (lift_concatNeg_along (hfinj.comp Fin.rev_injective) (interval_image_rev hfint) h2))
    by_cases h1 : ¬ IsTPredictable t_pred (compressWord (subWord1 P d j)).2
    · exact hlift_from (subIdx1 K) (fun _ _ h => Fin.ext (by simpa [subIdx1] using congrArg Fin.val h)) (by omega)
        (interval_image_sub1 K)
        (tri_of_unp_subtuple hP (lt_of_le_of_lt (by exact_mod_cast (by omega : K ≤ 2 * K)) h2KH₀)
          (fun i => hd_abs _) (inRedRSL_sub1 hpart.1 hd_D) (hpull_part _)
          (hpull_U _ (fun _ _ h => Fin.ext (by simpa [subIdx1] using congrArg Fin.val h))) h1 hs (by omega) hm1 hm0 ht)
    · push Not at h1
      by_cases h2 : ¬ IsTPredictable t_pred (compressWord (subWord2 P d j)).2
      · exact hlift_from (subIdx2 K)
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [subIdx2] at this; omega)) (by omega)
          (interval_image_sub2 K)
          (tri_of_unp_subtuple hP (lt_of_le_of_lt (by exact_mod_cast (by omega : K ≤ 2 * K)) h2KH₀)
            (fun i => hd_abs _) (inRedRSL_sub2 hpart.1 hd_D) (hpull_part _)
            (hpull_U _ (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [subIdx2] at this; omega)))
            h2 hs (by omega) hm1 hm0 ht)
      · push Not at h2
        have h3 : ¬ IsTPredictable t_pred (compressWord (subWord3 P d r hr j)).2 := hj h1 h2
        exact hlift_from (subIdx3 K r hr) (subIdx3_strictMono K r hr).injective (by omega)
          (interval_image_sub3 K r hr)
          (tri_of_unp_subtuple hP (lt_of_le_of_lt (by exact_mod_cast (by omega : 2 * (K - r) ≤ 2 * K)) h2KH₀)
            (fun i => hd_abs _) (inRedRSL_sub3 hpart.1 hd_D hr) (hpull_part _)
            (hpull_U _ (subIdx3_strictMono K r hr).injective) h3 hs (by omega) hm1 hm0 ht)
  have h116 := pilatte_lemma_11_6 hP hH₀ hH 𝒯' h𝒯_mem h𝒯_tri
  exact le_trans h116 (le_of_eq (by simp only [h4K]))

/-- Unpredictable walk contribution to `E_{S,L,U,r}` (combining `abs_innerSumSLU_le` and
`pilatte_prop_12_1_explicit`). -/
theorem pilatte_unpredictable_E_bound {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H)
    {H_max : ℕ} (hHmax : ∀ d ∈ primeProducts P, d ≤ H_max)
    (h2KH₀ : ((2 * K : ℕ) : ℝ) < H₀)
    {L : ℕ} {a b : ℤ} {S Lset U : Finset (Fin (2 * K) × Fin J')} (hpart : IsPartition3 S Lset U)
    {r U_max t_pred m₀ m₁ s_tri : ℕ} (hr : r ≤ K) (hU : U.card ≤ U_max)
    (hs : 1 ≤ s_tri) (hKL : 8 * K ≤ s_tri * L)
    (hm1 : 20 * s_tri ^ 2 ≤ m₁)
    (hm0 : (2 * U_max + 1) * (m₁ + 2) + 2 * U_max ≤ m₀)
    (ht : (8 * m₀ + 1) ^ 12 + 2 ≤ t_pred)
    (hN_ge : ∀ d ∈ Unp_SLr P L K S Lset r t_pred, ∏ p ∈ dStarSet P d, p ≤ (Finset.Icc a b).card) :
    ∑ d ∈ Unp_SLr P L K S Lset r t_pred, |innerSumSLU P L a b Lset U d| ≤
      2 * (2 : ℝ) ^ S.card * ((Finset.Icc a b).card : ℝ) *
      ((2 : ℝ) ^ (4 * K) * ((4 * K * J' : ℕ) : ℝ) ^ (4 * K * J') *
        ((((4 * K + 1 : ℕ) : ℝ) ^ 20 * ((4 * K * J' : ℕ) : ℝ) ^ 2) ^ (s_tri / 4)) *
        ((2 * (2 * K * H_max) + 1 : ℕ) : ℝ) * (max 1 V) ^ (4 * K * J') *
        ((2 + Real.log H) / H₀) ^ (s_tri / 4)) := by
  have hH0_le1 : H₀ ^ (-(U.card : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hH₀ (by linarith [Nat.cast_nonneg (α := ℝ) U.card])
  have h1 : ∀ d ∈ Unp_SLr P L K S Lset r t_pred,
      |innerSumSLU P L a b Lset U d| ≤
        2 * (2 : ℝ) ^ S.card * ((Finset.Icc a b).card : ℝ) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
    intro d hd
    have hdin := (mem_D_SLr_iff P L K S Lset r d).mp (Finset.mem_sdiff.mp hd).1
    have hbase := abs_innerSumSLU_le hP hH₀ L a b hpart hdin.1 hdin.2.1 (hN_ge d hd)
    have hnn : 0 ≤ ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
    have hpref : 0 ≤ 2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card := by positivity
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH0_le1 hpref) hnn
    linarith [hbase, hstep]
  calc ∑ d ∈ Unp_SLr P L K S Lset r t_pred, |innerSumSLU P L a b Lset U d|
      ≤ ∑ d ∈ Unp_SLr P L K S Lset r t_pred,
          (2 * (2 : ℝ) ^ S.card * ((Finset.Icc a b).card : ℝ) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ))) :=
          Finset.sum_le_sum h1
    _ = 2 * (2 : ℝ) ^ S.card * ((Finset.Icc a b).card : ℝ) *
          ∑ d ∈ Unp_SLr P L K S Lset r t_pred, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
          (pilatte_prop_12_1_explicit hP hH₀ hH hHmax h2KH₀ hpart hr hU hs hKL hm1 hm0 ht) (by positivity)

/-- Concrete non-vacuity witness for `pilatte_prop_12_1_explicit`:
for `K = 1, J' = 1, P = {5}, L = 8, r = 1`, `Unp_SLr` satisfies the explicit Prop. 12.1 bound. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {5}
    ∑ d ∈ Unp_SLr P 8 1 ∅ Finset.univ 1 ((8 * 22 + 1) ^ 12 + 2), ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ (4 * 1) * ((4 * 1 * 1 : ℕ) : ℝ) ^ (4 * 1 * 1) *
        ((((4 * 1 + 1 : ℕ) : ℝ) ^ 20 * ((4 * 1 * 1 : ℕ) : ℝ) ^ 2) ^ (1 / 4)) *
        ((2 * (2 * 1 * 5) + 1 : ℕ) : ℝ) * (max 1 (1 : ℝ)) ^ (4 * 1 * 1) *
        ((2 + Real.log 7) / 4) ^ (1 / 4) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({5} : Finset ℕ)) 4 7 1 :=
    ⟨fun _ p hp => by simp at hp; subst hp; exact ⟨by decide, by norm_num, by norm_num⟩,
     fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
     fun _ => by simp; norm_num⟩
  have hpart : IsPartition3 (∅ : Finset (Fin 2 × Fin 1)) Finset.univ ∅ :=
    ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_right _, by simp⟩
  have hHmax : ∀ d ∈ primeProducts (J' := 1) (fun _ => ({5} : Finset ℕ)), d ≤ 5 := by
    intro d hd; obtain ⟨f, hf, rfl⟩ := mem_primeProducts_iff.mp hd
    have h0 : f 0 = 5 := by simpa using hf 0
    simp [h0]
  exact pilatte_prop_12_1_explicit (H_max := 5) (U_max := 0) (m₀ := 22) (m₁ := 20) (s_tri := 1)
    hP (by norm_num) (by norm_num) hHmax (by norm_num) hpart le_rfl (by simp)
    le_rfl (by decide) (by decide) (by decide) le_rfl

end

end BallotBessel.PilatteTrace
