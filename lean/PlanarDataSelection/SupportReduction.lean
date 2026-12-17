import PlanarDataSelection.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Init
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Mean-preserving support reduction (Lemma 1)

This module proves Lemma 1 (`lem:cara`) of the paper: every finitely supported
probability law `P` on `ℝ²` can be replaced by a finitely supported probability law `P'`
with `supp P' ⊆ supp P`, `|supp P'| ≤ 3`, `μ(P') = μ(P)`, and `V(P') ≤ V(P)`.
Consequently `q_n(P) ≤ q_n(P')` for every `n`.

We also package the padding of any law with `|supp P'| ≤ 3` into three labelled points
`v : Fin 3 → Point` with simplex weights `p : Fin 3 → ℝ` (padding unused labels with
weight `0`), and record the reduction chain of Equation `(3)`.
-/

namespace PlanarDataSelection

/-- Any four points in `ℝ²` admit a nontrivial affine dependence. -/
lemma exists_affine_dep_four (z0 z1 z2 z3 : Point) :
    ∃ u0 u1 u2 u3 : ℝ,
      (u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0) ∧
      u0 + u1 + u2 + u3 = 0 ∧
      u0 * z0.1 + u1 * z1.1 + u2 * z2.1 + u3 * z3.1 = 0 ∧
      u0 * z0.2 + u1 * z1.2 + u2 * z2.2 + u3 * z3.2 = 0 := by
  let x1 : ℝ := z1.1 - z0.1
  let y1 : ℝ := z1.2 - z0.2
  let x2 : ℝ := z2.1 - z0.1
  let y2 : ℝ := z2.2 - z0.2
  let x3 : ℝ := z3.1 - z0.1
  let y3 : ℝ := z3.2 - z0.2
  let c1 : ℝ := x2 * y3 - x3 * y2
  let c2 : ℝ := x3 * y1 - x1 * y3
  let c3 : ℝ := x1 * y2 - x2 * y1
  by_cases hcross : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0
  · refine ⟨-(c1 + c2 + c3), c1, c2, c3, Or.inr hcross, ?_, ?_, ?_⟩
    · ring
    · dsimp only [c1, c2, c3, x1, y1, x2, y2, x3, y3]; ring
    · dsimp only [c1, c2, c3, x1, y1, x2, y2, x3, y3]; ring
  · have hc3 : c3 = 0 := by
      by_contra h
      exact hcross (Or.inr (Or.inr h))
    by_cases hx1 : x1 ≠ 0
    · refine ⟨x2 - x1, -x2, x1, 0, Or.inr (Or.inr (Or.inl hx1)), ?_, ?_, ?_⟩
      · ring
      · dsimp only [x1, x2]; ring
      · calc
          (x2 - x1) * z0.2 + -x2 * z1.2 + x1 * z2.2 + 0 * z3.2 = c3 := by
            dsimp only [c3, x1, y1, x2, y2]; ring
          _ = 0 := hc3
    · by_cases hy1 : y1 ≠ 0
      · refine ⟨y2 - y1, -y2, y1, 0, Or.inr (Or.inr (Or.inl hy1)), ?_, ?_, ?_⟩
        · ring
        · calc
            (y2 - y1) * z0.1 + -y2 * z1.1 + y1 * z2.1 + 0 * z3.1 = -c3 := by
              dsimp only [c3, x1, y1, x2, y2]; ring
            _ = 0 := by rw [hc3, neg_zero]
        · dsimp only [y1, y2]; ring
      · have hx1_eq : x1 = 0 := by
          by_contra h
          exact hx1 h
        have hy1_eq : y1 = 0 := by
          by_contra h
          exact hy1 h
        refine ⟨-1, 1, 0, 0, Or.inr (Or.inl one_ne_zero), by ring, ?_, ?_⟩
        · dsimp only [x1] at hx1_eq; linarith
        · dsimp only [y1] at hy1_eq; linarith

/-- One Carathéodory-type reduction step: if `|supp P| ≥ 4`, there is a probability law `P'`
with strictly smaller support contained in `supp P`, the same mean, and variance at most `V(P)`. -/
lemma reduce_step (P : ProbLaw) (hcard : 4 ≤ P.supp.card) :
    ∃ P' : ProbLaw, P'.supp ⊆ P.supp ∧ P'.supp.card < P.supp.card ∧
      P'.mean = P.mean ∧ P'.variance ≤ P.variance := by
  classical
  -- Select four distinct points in `P.supp`.
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < P.supp.card)
  let s1 := P.supp.erase z0
  have hs1_card : s1.card = P.supp.card - 1 := Finset.card_erase_of_mem hz0
  obtain ⟨z1, hz1'⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
  have ⟨hz10, hz1⟩ := Finset.mem_erase.mp hz1'
  let s2 := s1.erase z1
  have hs2_card : s2.card = s1.card - 1 := Finset.card_erase_of_mem hz1'
  obtain ⟨z2, hz2'⟩ := Finset.card_pos.mp (by omega : 0 < s2.card)
  have ⟨hz21, hz2_s1⟩ := Finset.mem_erase.mp hz2'
  have ⟨hz20, hz2⟩ := Finset.mem_erase.mp hz2_s1
  let s3 := s2.erase z2
  have hs3_card : s3.card = s2.card - 1 := Finset.card_erase_of_mem hz2'
  obtain ⟨z3, hz3'⟩ := Finset.card_pos.mp (by omega : 0 < s3.card)
  have ⟨hz32, hz3_s2⟩ := Finset.mem_erase.mp hz3'
  have ⟨hz31, hz3_s1⟩ := Finset.mem_erase.mp hz3_s2
  have ⟨hz30, hz3⟩ := Finset.mem_erase.mp hz3_s1
  let z : Fin 4 → Point := fun r =>
    match r.val with
    | 0 => z0
    | 1 => z1
    | 2 => z2
    | _ => z3
  have hz_mem : ∀ r : Fin 4, z r ∈ P.supp := by
    intro r
    fin_cases r
    · exact hz0
    · exact hz1
    · exact hz2
    · exact hz3
  have hz_inj : Function.Injective z := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [z] at hab <;>
      first
      | rfl
      | exact absurd hab hz10
      | exact absurd hab.symm hz10
      | exact absurd hab hz20
      | exact absurd hab.symm hz20
      | exact absurd hab hz21
      | exact absurd hab.symm hz21
      | exact absurd hab hz30
      | exact absurd hab.symm hz30
      | exact absurd hab hz31
      | exact absurd hab.symm hz31
      | exact absurd hab hz32
      | exact absurd hab.symm hz32
  -- Build a nontrivial affine dependence with nonpositive second-moment direction.
  obtain ⟨v0, v1, v2, v3, hv_ne, hv_sum, hv_x, hv_y⟩ := exists_affine_dep_four z0 z1 z2 z3
  let Jval : ℝ := v0 * sqNorm z0 + v1 * sqNorm z1 + v2 * sqNorm z2 + v3 * sqNorm z3
  let sgn : ℝ := if Jval ≤ 0 then 1 else -1
  have hsgn_ne : sgn ≠ 0 := by
    dsimp only [sgn]
    split_ifs <;> intro h <;> linarith
  let u : Fin 4 → ℝ := fun r =>
    sgn * match r.val with
      | 0 => v0
      | 1 => v1
      | 2 => v2
      | _ => v3
  have hu_ne : ∃ r : Fin 4, u r ≠ 0 := by
    rcases hv_ne with h | h | h | h
    · exact ⟨0, mul_ne_zero hsgn_ne h⟩
    · exact ⟨1, mul_ne_zero hsgn_ne h⟩
    · exact ⟨2, mul_ne_zero hsgn_ne h⟩
    · exact ⟨3, mul_ne_zero hsgn_ne h⟩
  have hu_sum : ∑ r : Fin 4, u r = 0 := by
    rw [Fin.sum_univ_four]
    dsimp [u]
    calc
      sgn * v0 + sgn * v1 + sgn * v2 + sgn * v3 = sgn * (v0 + v1 + v2 + v3) := by ring
      _ = 0 := by rw [hv_sum, mul_zero]
  have hu_x : ∑ r : Fin 4, u r * (z r).1 = 0 := by
    rw [Fin.sum_univ_four]
    dsimp [u, z]
    calc
      sgn * v0 * z0.1 + sgn * v1 * z1.1 + sgn * v2 * z2.1 + sgn * v3 * z3.1
        = sgn * (v0 * z0.1 + v1 * z1.1 + v2 * z2.1 + v3 * z3.1) := by ring
      _ = 0 := by rw [hv_x, mul_zero]
  have hu_y : ∑ r : Fin 4, u r * (z r).2 = 0 := by
    rw [Fin.sum_univ_four]
    dsimp [u, z]
    calc
      sgn * v0 * z0.2 + sgn * v1 * z1.2 + sgn * v2 * z2.2 + sgn * v3 * z3.2
        = sgn * (v0 * z0.2 + v1 * z1.2 + v2 * z2.2 + v3 * z3.2) := by ring
      _ = 0 := by rw [hv_y, mul_zero]
  have hu_J : ∑ r : Fin 4, u r * sqNorm (z r) ≤ 0 := by
    rw [Fin.sum_univ_four]
    dsimp [u, z, sgn]
    split_ifs with hJ
    · calc
        1 * v0 * sqNorm z0 + 1 * v1 * sqNorm z1 + 1 * v2 * sqNorm z2 + 1 * v3 * sqNorm z3
          = Jval := by dsimp only [Jval]; ring
        _ ≤ 0 := hJ
    · calc
        -1 * v0 * sqNorm z0 + -1 * v1 * sqNorm z1 + -1 * v2 * sqNorm z2 + -1 * v3 * sqNorm z3
          = -Jval := by dsimp only [Jval]; ring
        _ ≤ 0 := by linarith
  -- Choose the maximal step `t0 > 0` keeping all weights nonnegative.
  let negIdx : Finset (Fin 4) := Finset.univ.filter (fun r => u r < 0)
  have hneg_nonempty : negIdx.Nonempty := by
    by_contra hemp
    have hall : ∀ r : Fin 4, 0 ≤ u r := by
      intro r
      by_contra hlt
      have hneg : u r < 0 := by linarith
      exact hemp ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hneg⟩⟩
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h3 := hall 3
    rw [Fin.sum_univ_four] at hu_sum
    obtain ⟨r, hr⟩ := hu_ne
    fin_cases r
    · exact hr (show u 0 = 0 by linarith)
    · exact hr (show u 1 = 0 by linarith)
    · exact hr (show u 2 = 0 by linarith)
    · exact hr (show u 3 = 0 by linarith)
  obtain ⟨rStar, hrStar_mem, hrStar_min⟩ :=
    Finset.exists_min_image negIdx (fun r => P.weight (z r) / (-u r)) hneg_nonempty
  have hu_star_neg : u rStar < 0 := (Finset.mem_filter.mp hrStar_mem).2
  let t0 : ℝ := P.weight (z rStar) / (-u rStar)
  have ht0_pos : 0 < t0 :=
    div_pos (P.weight_pos (z rStar) (hz_mem rStar)) (by linarith)
  -- Perturb `P.weight` by `t0 * δ`.
  let δ : Point → ℝ := fun x => ∑ r : Fin 4, if x = z r then u r else 0
  have hδ_at : ∀ r : Fin 4, δ (z r) = u r := by
    intro r
    dsimp only [δ]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr
      have hne : z r ≠ z s := fun h => hsr (hz_inj h).symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ r) h
  have hδ_off : ∀ x : Point, (∀ r : Fin 4, x ≠ z r) → δ x = 0 := by
    intro x hx
    dsimp only [δ]
    exact Finset.sum_eq_zero fun r _ => by simp [hx r]
  have hδ_sum : ∀ g : Point → ℝ,
      ∑ x ∈ P.supp, δ x * g x = ∑ r : Fin 4, u r * g (z r) := by
    intro g
    calc
      ∑ x ∈ P.supp, δ x * g x
          = ∑ x ∈ P.supp, ∑ r : Fin 4, (if x = z r then u r * g x else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [δ]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs <;> ring
      _ = ∑ r : Fin 4, ∑ x ∈ P.supp, (if x = z r then u r * g x else 0) := Finset.sum_comm
      _ = ∑ r : Fin 4, u r * g (z r) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            exact sum_ite_eq_of_mem (hz_mem r) (fun x => u r * g x)
  let w' : Point → ℝ := fun x => P.weight x + t0 * δ x
  have hw'_nonneg : ∀ x : Point, 0 ≤ w' x := by
    intro x
    by_cases hx : ∃ r : Fin 4, x = z r
    · obtain ⟨r, rfl⟩ := hx
      dsimp only [w']
      rw [hδ_at r]
      by_cases hur : u r < 0
      · have hr_mem : r ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hur⟩
        have hle : t0 ≤ P.weight (z r) / (-u r) := hrStar_min r hr_mem
        have hmul : t0 * (-u r) ≤ P.weight (z r) := (le_div_iff₀ (by linarith)).mp hle
        linarith
      · have hge : 0 ≤ u r := by linarith
        have hmul : 0 ≤ t0 * u r := mul_nonneg (le_of_lt ht0_pos) hge
        linarith [P.weight_nonneg (z r)]
    · have hall : ∀ r : Fin 4, x ≠ z r := fun r hr => hx ⟨r, hr⟩
      dsimp only [w']
      rw [hδ_off x hall, mul_zero, add_zero]
      exact P.weight_nonneg x
  have hw'_zero_star : w' (z rStar) = 0 := by
    dsimp only [w', t0]
    rw [hδ_at rStar]
    have hne : u rStar ≠ 0 := ne_of_lt hu_star_neg
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hne, add_neg_cancel]
  let supp' : Finset Point := P.supp.filter (fun x => 0 < w' x)
  have hw'_zero_outside : ∀ x : Point, x ∉ supp' → w' x = 0 := by
    intro x hx
    by_cases hxp : x ∈ P.supp
    · have hnotpos : ¬ (0 < w' x) := fun hpos => hx (Finset.mem_filter.mpr ⟨hxp, hpos⟩)
      linarith [hw'_nonneg x]
    · have hall : ∀ r : Fin 4, x ≠ z r := fun r hr => hxp (hr ▸ hz_mem r)
      dsimp only [w']
      rw [P.weight_eq_zero x hxp, hδ_off x hall, mul_zero, add_zero]
  have hsum_w' : ∀ g : Point → ℝ,
      ∑ x ∈ supp', w' x * g x =
        (∑ x ∈ P.supp, P.weight x * g x) + t0 * ∑ r : Fin 4, u r * g (z r) := by
    intro g
    have hlhs : ∑ x ∈ supp', w' x * g x = ∑ x ∈ P.supp, w' x * g x := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x _ hxnot
      rw [hw'_zero_outside x hxnot, zero_mul]
    rw [hlhs]
    have hexp : ∑ x ∈ P.supp, w' x * g x =
        ∑ x ∈ P.supp, (P.weight x * g x + t0 * (δ x * g x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [w']
      ring
    rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hδ_sum g]
  let P' : ProbLaw :=
    { supp := supp'
      weight := w'
      weight_pos := fun x hx => (Finset.mem_filter.mp hx).2
      weight_eq_zero := hw'_zero_outside
      sum_weight := by
        have h := hsum_w' (fun _ => (1 : ℝ))
        simp only [mul_one] at h
        rw [h, P.sum_weight, hu_sum, mul_zero, add_zero] }
  have hmean_eq : P'.mean = P.mean := by
    apply Prod.ext
    · change ∑ x ∈ supp', w' x * x.1 = P.mean.1
      rw [hsum_w' Prod.fst, hu_x, mul_zero, add_zero]
      rfl
    · change ∑ x ∈ supp', w' x * x.2 = P.mean.2
      rw [hsum_w' Prod.snd, hu_y, mul_zero, add_zero]
      rfl
  refine ⟨P', Finset.filter_subset _ _, ?_, hmean_eq, ?_⟩
  · have hss : supp' ⊂ P.supp := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hmem : z rStar ∈ supp' := heq ▸ hz_mem rStar
      have hpos : 0 < w' (z rStar) := (Finset.mem_filter.mp hmem).2
      linarith [hw'_zero_star]
    exact Finset.card_lt_card hss
  · rw [P'.variance_eq_secondMoment_sub_sqNorm_mean, P.variance_eq_secondMoment_sub_sqNorm_mean,
      hmean_eq]
    have hsec : P'.secondMoment ≤ P.secondMoment := by
      change ∑ x ∈ supp', w' x * sqNorm x ≤ ∑ x ∈ P.supp, P.weight x * sqNorm x
      rw [hsum_w' sqNorm]
      have hmul : t0 * ∑ r : Fin 4, u r * sqNorm (z r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht0_pos) hu_J
      linarith
    linarith

/-- Lemma 1 (`lem:cara`, Mean-preserving support reduction): every finitely supported
probability law `P` on `ℝ²` admits a probability law `P'` with `supp P' ⊆ supp P`,
`|supp P'| ≤ 3`, `μ(P') = μ(P)`, and `V(P') ≤ V(P)`. -/
theorem support_reduction (P : ProbLaw) :
    ∃ P' : ProbLaw, P'.supp ⊆ P.supp ∧ P'.supp.card ≤ 3 ∧
      P'.mean = P.mean ∧ P'.variance ≤ P.variance := by
  have hmain : ∀ k : ℕ, ∀ Q : ProbLaw, Q.supp.card = k →
      ∃ P' : ProbLaw, P'.supp ⊆ Q.supp ∧ P'.supp.card ≤ 3 ∧
        P'.mean = Q.mean ∧ P'.variance ≤ Q.variance := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro Q hQ
      by_cases hle : k ≤ 3
      · exact ⟨Q, Finset.Subset.refl _, hQ ▸ hle, rfl, le_refl _⟩
      · have h4 : 4 ≤ Q.supp.card := by omega
        obtain ⟨Q1, hsub1, hlt1, hmean1, hvar1⟩ := reduce_step Q h4
        obtain ⟨P', hsub2, hcard2, hmean2, hvar2⟩ := ih Q1.supp.card (hQ ▸ hlt1) Q1 rfl
        exact ⟨P', Finset.Subset.trans hsub2 hsub1, hcard2, hmean2.trans hmean1,
          le_trans hvar2 hvar1⟩
  exact hmain P.supp.card P rfl

/-- Consequence of Lemma 1: if `supp P' ⊆ supp P` and `μ(P') = μ(P)`, then `q_n(P) ≤ q_n(P')`. -/
theorem qn_le_of_supp_subset_mean_eq {P P' : ProbLaw} (n : ℕ)
    (hsub : P'.supp ⊆ P.supp) (hmean : P'.mean = P.mean) :
    P.qn n ≤ P'.qn n := by
  obtain ⟨x, hx, hEq⟩ := (P'.qn_isLeast n).1
  have hmem : P'.qn n ∈ P.selectionSqErrs n := by
    refine ⟨x, fun k => hsub (hx k), ?_⟩
    rw [← hmean, hEq]
  exact (P.qn_isLeast n).2 hmem

/-- Equation `(3)` reduction chain: if `q_n(P') ≤ r_n V(P')` for every law `P'` with at most
three support points, then `q_n(P) ≤ r_n V(P)` for every finitely supported law `P`. -/
theorem qn_le_of_three_point_bound {n : ℕ} (hn : 2 ≤ n)
    (h3 : ∀ P' : ProbLaw, P'.supp.card ≤ 3 → P'.qn n ≤ rConst n * P'.variance)
    (P : ProbLaw) :
    P.qn n ≤ rConst n * P.variance := by
  obtain ⟨P', hsub, hcard, hmean, hvar⟩ := support_reduction P
  calc
    P.qn n ≤ P'.qn n := qn_le_of_supp_subset_mean_eq n hsub hmean
    _ ≤ rConst n * P'.variance := h3 P' hcard
    _ ≤ rConst n * P.variance := mul_le_mul_of_nonneg_left hvar (le_of_lt (rConst_pos hn))

/-- Any probability law with at most three support points can be represented on three labelled
points `v : Fin 3 → Point` with simplex weights `p : Fin 3 → ℝ` (padding with weight `0`). -/
theorem exists_three_point_rep (P : ProbLaw) (hcard : P.supp.card ≤ 3) :
    ∃ (v : Fin 3 → Point) (p : Fin 3 → ℝ),
      (∀ i : Fin 3, 0 ≤ p i) ∧
      p 0 + p 1 + p 2 = 1 ∧
      (∀ i : Fin 3, 0 < p i → v i ∈ P.supp) ∧
      (∑ i : Fin 3, p i * (v i).1 = P.mean.1) ∧
      (∑ i : Fin 3, p i * (v i).2 = P.mean.2) ∧
      (∑ i : Fin 3, p i * sqDist (v i) P.mean = P.variance) := by
  classical
  obtain ⟨v0, hv0⟩ := P.supp_nonempty
  let s1 := P.supp.erase v0
  have hs1_card : s1.card = P.supp.card - 1 := Finset.card_erase_of_mem hv0
  by_cases h1 : s1 = ∅
  · have hsupp : P.supp = {v0} := by
      have h := Finset.insert_erase hv0
      rw [show P.supp.erase v0 = ∅ from h1] at h
      simpa using h.symm
    let v : Fin 3 → Point := fun _ => v0
    let p : Fin 3 → ℝ := fun i => if i = 0 then P.weight v0 else 0
    have hsum_all : ∀ g : Point → ℝ,
        ∑ i : Fin 3, p i * g (v i) = ∑ z ∈ P.supp, P.weight z * g z := by
      intro g
      rw [Fin.sum_univ_three, hsupp, Finset.sum_singleton]
      simp [v, p]
    refine ⟨v, p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact show 0 ≤ p 0 by simp [p, P.weight_nonneg v0]
      · exact show 0 ≤ p 1 by simp [p]
      · exact show 0 ≤ p 2 by simp [p]
    · have hw := P.sum_weight
      rw [hsupp, Finset.sum_singleton] at hw
      simp [p, hw]
    · intro i hi
      fin_cases i
      · exact hv0
      · exfalso
        have hp1 : p 1 = 0 := by simp [p]
        linarith [show 0 < p 1 from hi]
      · exfalso
        have hp2 : p 2 = 0 := by simp [p]
        linarith [show 0 < p 2 from hi]
    · exact hsum_all Prod.fst
    · exact hsum_all Prod.snd
    · exact hsum_all (fun z => sqDist z P.mean)
  · obtain ⟨v1, hv1'⟩ := Finset.nonempty_iff_ne_empty.mpr h1
    have ⟨hv10, hv1⟩ := Finset.mem_erase.mp hv1'
    let s2 := s1.erase v1
    have hs2_card : s2.card = s1.card - 1 := Finset.card_erase_of_mem hv1'
    by_cases h2 : s2 = ∅
    · have hs1_eq : s1 = {v1} := by
        have h := Finset.insert_erase hv1'
        rw [show s1.erase v1 = ∅ from h2] at h
        simpa using h.symm
      have hsupp : P.supp = insert v0 {v1} := by
        have h := Finset.insert_erase hv0
        rw [show P.supp.erase v0 = {v1} from hs1_eq] at h
        exact h.symm
      have hv0_not : v0 ∉ ({v1} : Finset Point) := by
        simp [Ne.symm hv10]
      let v : Fin 3 → Point := fun i => if i = 0 then v0 else if i = 1 then v1 else v0
      let p : Fin 3 → ℝ := fun i =>
        if i = 0 then P.weight v0 else if i = 1 then P.weight v1 else 0
      have hsum_all : ∀ g : Point → ℝ,
          ∑ i : Fin 3, p i * g (v i) = ∑ z ∈ P.supp, P.weight z * g z := by
        intro g
        rw [Fin.sum_univ_three, hsupp, Finset.sum_insert hv0_not, Finset.sum_singleton]
        simp [v, p]
      refine ⟨v, p, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact show 0 ≤ p 0 by simp [p, P.weight_nonneg v0]
        · exact show 0 ≤ p 1 by simp [p, P.weight_nonneg v1]
        · exact show 0 ≤ p 2 by simp [p]
      · have hw := P.sum_weight
        rw [hsupp, Finset.sum_insert hv0_not, Finset.sum_singleton] at hw
        simp [p, hw]
      · intro i hi
        fin_cases i
        · exact show v 0 ∈ P.supp by simp [v, hv0]
        · exact show v 1 ∈ P.supp by simp [v, hv1]
        · exfalso
          have hp2 : p 2 = 0 := by simp [p]
          linarith [show 0 < p 2 from hi]
      · exact hsum_all Prod.fst
      · exact hsum_all Prod.snd
      · exact hsum_all (fun z => sqDist z P.mean)
    · obtain ⟨v2, hv2'⟩ := Finset.nonempty_iff_ne_empty.mpr h2
      have ⟨hv21, hv2_s1⟩ := Finset.mem_erase.mp hv2'
      have ⟨hv20, hv2⟩ := Finset.mem_erase.mp hv2_s1
      let s3 := s2.erase v2
      have hs3_card : s3.card = s2.card - 1 := Finset.card_erase_of_mem hv2'
      have hs3_zero : s3.card = 0 := by omega
      have hs3_eq : s3 = ∅ := Finset.card_eq_zero.mp hs3_zero
      have hs2_eq : s2 = {v2} := by
        have h := Finset.insert_erase hv2'
        rw [show s2.erase v2 = ∅ from hs3_eq] at h
        simpa using h.symm
      have hs1_eq : s1 = insert v1 {v2} := by
        have h := Finset.insert_erase hv1'
        rw [show s1.erase v1 = {v2} from hs2_eq] at h
        exact h.symm
      have hsupp : P.supp = insert v0 (insert v1 {v2}) := by
        have h := Finset.insert_erase hv0
        rw [show P.supp.erase v0 = insert v1 {v2} from hs1_eq] at h
        exact h.symm
      have hv1_not : v1 ∉ ({v2} : Finset Point) := by
        simp [Ne.symm hv21]
      have hv0_not : v0 ∉ (insert v1 {v2} : Finset Point) := by
        simp [Ne.symm hv10, Ne.symm hv20]
      let v : Fin 3 → Point := fun i => if i = 0 then v0 else if i = 1 then v1 else v2
      let p : Fin 3 → ℝ := fun i =>
        if i = 0 then P.weight v0 else if i = 1 then P.weight v1 else P.weight v2
      have hsum_all : ∀ g : Point → ℝ,
          ∑ i : Fin 3, p i * g (v i) = ∑ z ∈ P.supp, P.weight z * g z := by
        intro g
        rw [Fin.sum_univ_three, hsupp, Finset.sum_insert hv0_not, Finset.sum_insert hv1_not,
          Finset.sum_singleton]
        simp [v, p]
        ring
      refine ⟨v, p, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact show 0 ≤ p 0 by simp [p, P.weight_nonneg v0]
        · exact show 0 ≤ p 1 by simp [p, P.weight_nonneg v1]
        · exact show 0 ≤ p 2 by simp [p, P.weight_nonneg v2]
      · have hw := P.sum_weight
        rw [hsupp, Finset.sum_insert hv0_not, Finset.sum_insert hv1_not, Finset.sum_singleton] at hw
        simp [p]
        linarith
      · intro i _
        fin_cases i
        · exact show v 0 ∈ P.supp by simp [v, hv0]
        · exact show v 1 ∈ P.supp by simp [v, hv1]
        · exact show v 2 ∈ P.supp by simp [v, hv2]
      · exact hsum_all Prod.fst
      · exact hsum_all Prod.snd
      · exact hsum_all (fun z => sqDist z P.mean)

end PlanarDataSelection
