import PlanarDataSelection.Basic
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Extremal examples (Proposition 10) and Remarks 1–2

This module formalizes:
1. Proposition 10 (`prop:lower`): the one-dimensional extremal multiset `D_n` consisting of
   `2n - 1` copies of `(0, 0)` and one copy of `(1, 0)` attains the exact ratio
   `L_{D_n}^*(n) / L_{D_n}^* = 2n / (2n - 1)` for every `n ≥ 2` (with explicit corollaries
   for `n = 3` and `n = 2`).
2. Remark 1 (Noncollinear equality at `n = 3`): the six-point planar multiset of four copies
   of `(1, -1)` and one copy each of `(1, 5)` and `(-5, -1)` has mean `(0, 0)`, variance `10`,
   optimal 3-point selection loss `12`, and sharp ratio `6 / 5`.
3. Remark 2 (Higher dimensions): the exact triangle second-moment identity and positive
   semidefiniteness of `R_k` extend verbatim to any number `m` of labels, while the floor
   counting argument yields `∑_i ⌊n² p_i / (n - 1)⌋ > n - d + 1 / (n - 1)` for `d + 1` labels.
-/

namespace PlanarDataSelection

/-- Every odd integer `2j - 1` (`j ∈ ℕ`) has square at least `1`. -/
lemma odd_int_sq_ge_one (j : ℕ) : (1 : ℝ) ≤ (2 * (j : ℝ) - 1) ^ 2 := by
  rcases j with _ | j'
  · norm_num
  · have hj : (0 : ℝ) ≤ (j' : ℝ) := Nat.cast_nonneg j'
    have h1 : (1 : ℝ) ≤ 2 * ((j' + 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    nlinarith

/-! ### Proposition 10 (`prop:lower`): Extremal examples for every `n ≥ 2` -/

/-- The extremal multiset `D_n` consisting of `2n - 1` copies of `(0, 0)` and one copy of `(1, 0)`. -/
def extremalMultiset (n : ℕ) : Multiset Point :=
  ((1, 0) : Point) ::ₘ Multiset.replicate (2 * n - 1) (0, 0)

lemma extremalMultiset_ne_zero (n : ℕ) : extremalMultiset n ≠ 0 :=
  Multiset.cons_ne_zero

lemma extremalMultiset_card {n : ℕ} (hn : 1 ≤ n) : (extremalMultiset n).card = 2 * n := by
  rw [extremalMultiset, Multiset.card_cons, Multiset.card_replicate]
  omega

lemma extremalMultiset_sum_map (n : ℕ) (f : Point → ℝ) :
    ((extremalMultiset n).map f).sum = f (1, 0) + ((2 * n - 1 : ℕ) : ℝ) * f (0, 0) := by
  rw [extremalMultiset, Multiset.map_cons, Multiset.map_replicate,
    Multiset.sum_cons, Multiset.sum_replicate, nsmul_eq_mul]

lemma extremalMultiset_loss {n : ℕ} (hn : 1 ≤ n) (h : Point) :
    multisetLoss (extremalMultiset n) h =
      (sqDist h (1, 0) + ((2 * n - 1 : ℕ) : ℝ) * sqDist h (0, 0)) / (2 * (n : ℝ)) := by
  unfold multisetLoss
  rw [extremalMultiset_sum_map, extremalMultiset_card hn, Nat.cast_mul, Nat.cast_ofNat]

lemma extremalMultiset_mean {n : ℕ} (hn : 1 ≤ n) :
    multisetMean (extremalMultiset n) = (1 / (2 * (n : ℝ)), 0) := by
  apply Prod.ext
  · unfold multisetMean
    dsimp only
    rw [extremalMultiset_sum_map, extremalMultiset_card hn, Nat.cast_mul, Nat.cast_ofNat]
    simp
  · unfold multisetMean
    dsimp only
    rw [extremalMultiset_sum_map, extremalMultiset_card hn, Nat.cast_mul, Nat.cast_ofNat]
    simp

lemma extremalMultiset_optLoss {n : ℕ} (hn : 1 ≤ n) :
    optLoss (extremalMultiset n) = (2 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
  rw [optLoss_eq_multisetVar _ (extremalMultiset_ne_zero n), multisetVar,
    extremalMultiset_loss hn, extremalMultiset_mean hn, nat_cast_two_mul_sub_one hn]
  unfold sqDist
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp
  ring

lemma extremalMultiset_optLoss_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < optLoss (extremalMultiset n) := by
  rw [extremalMultiset_optLoss (by omega)]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos (by linarith) (by positivity)

lemma extremalMultiset_selection_loss_ge {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Point) (hx : ∀ k : Fin n, x k ∈ extremalMultiset n) :
    1 / (2 * (n : ℝ)) ≤ multisetLoss (extremalMultiset n) (selectionMean x) := by
  classical
  have hmem : ∀ k : Fin n, x k = (1, 0) ∨ x k = (0, 0) := by
    intro k
    have hk := hx k
    rw [extremalMultiset, Multiset.mem_cons, Multiset.mem_replicate] at hk
    rcases hk with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  let j : ℕ := (Finset.univ.filter (fun k : Fin n => x k = (1, 0))).card
  have hsum1 : ∑ k : Fin n, (x k).1 = (j : ℝ) := by
    have h1 : ∑ k : Fin n, (x k).1 = ∑ k : Fin n, if x k = (1, 0) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases hmem k with h | h <;> simp [h]
    rw [h1, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, j]
  have hsum2 : ∑ k : Fin n, (x k).2 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases hmem k with h | h <;> simp [h]
  have hmean_x : selectionMean x = ((j : ℝ) / (n : ℝ), 0) := by
    unfold selectionMean
    rw [hsum1, hsum2, zero_div]
  rw [multisetLoss_eq_var_add_sqDist _ (extremalMultiset_ne_zero n),
    ← optLoss_eq_multisetVar _ (extremalMultiset_ne_zero n),
    extremalMultiset_optLoss (by omega), extremalMultiset_mean (by omega), hmean_x]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hsq_eq : sqDist ((j : ℝ) / (n : ℝ), 0) (1 / (2 * (n : ℝ)), 0) =
      (2 * (j : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2) := by
    unfold sqDist
    dsimp only
    field_simp
    ring
  rw [hsq_eq]
  have hsq_ge : 1 / (4 * (n : ℝ) ^ 2) ≤ (2 * (j : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (odd_int_sq_ge_one j) (by positivity)
  have hsum_eq : (2 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) =
      1 / (2 * (n : ℝ)) := by
    field_simp
    ring
  linarith

lemma extremalMultiset_optSelectionLoss {n : ℕ} (hn : 2 ≤ n) :
    optSelectionLoss (extremalMultiset n) n = 1 / (2 * (n : ℝ)) := by
  apply le_antisymm
  · let x0 : Fin n → Point := fun _ => (0, 0)
    have hx0 : ∀ k : Fin n, x0 k ∈ extremalMultiset n := fun _ =>
      Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
    have hmean0 : selectionMean x0 = (0, 0) := by
      unfold selectionMean
      dsimp only [x0]
      simp
    have hloss0 : multisetLoss (extremalMultiset n) (selectionMean x0) = 1 / (2 * (n : ℝ)) := by
      rw [hmean0, extremalMultiset_loss (by omega)]
      unfold sqDist
      simp
    rw [← hloss0]
    exact optSelectionLoss_le_of_selection (extremalMultiset n) (extremalMultiset_ne_zero n) x0 hx0
  · exact le_optSelectionLoss_of_forall (extremalMultiset n) (extremalMultiset_ne_zero n)
      (extremalMultiset_selection_loss_ge hn)

/-- Proposition 10 (`prop:lower`, Extremal examples): for every `n ≥ 2`, the multiset `D_n`
of `2n - 1` copies of `(0, 0)` and one copy of `(1, 0)` attains
`L_{D_n}^*(n) = (2n / (2n - 1)) L_{D_n}^*` and `L_{D_n}^*(n) / L_{D_n}^* = 2n / (2n - 1)`. -/
theorem prop_lower {n : ℕ} (hn : 2 ≤ n) :
    optSelectionLoss (extremalMultiset n) n =
      (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * optLoss (extremalMultiset n) ∧
    optSelectionLoss (extremalMultiset n) n / optLoss (extremalMultiset n) =
      (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) ∧
    lossRatio (extremalMultiset n) n = (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hden : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hopt := extremalMultiset_optLoss (n := n) (by omega)
  have hsel := extremalMultiset_optSelectionLoss hn
  have hmul : optSelectionLoss (extremalMultiset n) n =
      (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * optLoss (extremalMultiset n) := by
    rw [hsel, hopt]
    field_simp
    ring
  have hdiv : optSelectionLoss (extremalMultiset n) n / optLoss (extremalMultiset n) =
      (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) := by
    rw [hsel, hopt]
    field_simp
    ring
  have hrat : lossRatio (extremalMultiset n) n = (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) := by
    unfold lossRatio
    rw [if_neg (ne_of_gt (extremalMultiset_optLoss_pos hn)), hdiv]
  exact ⟨hmul, hdiv, hrat⟩

/-- Explicit numbers for `n = 3` (`V = 5/36`, `L_D^*(3) = 1/6`, ratio `6/5`). -/
theorem extremal_three_values :
    optLoss (extremalMultiset 3) = 5 / 36 ∧
    optSelectionLoss (extremalMultiset 3) 3 = 1 / 6 ∧
    lossRatio (extremalMultiset 3) 3 = 6 / 5 := by
  have h1 := extremalMultiset_optLoss (n := 3) (by omega)
  have h2 := extremalMultiset_optSelectionLoss (n := 3) (by omega)
  have h3 := (prop_lower (n := 3) (by omega)).2.2
  norm_num at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Explicit numbers for `n = 2` (`V = 3/16`, `L_D^*(2) = 1/4`, ratio `4/3`). -/
theorem extremal_two_values :
    optLoss (extremalMultiset 2) = 3 / 16 ∧
    optSelectionLoss (extremalMultiset 2) 2 = 1 / 4 ∧
    lossRatio (extremalMultiset 2) 2 = 4 / 3 := by
  have h1 := extremalMultiset_optLoss (n := 2) (by omega)
  have h2 := extremalMultiset_optSelectionLoss (n := 2) (by omega)
  have h3 := (prop_lower (n := 2) (by omega)).2.2
  norm_num at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### Remark 1: Noncollinear six-point equality example at `n = 3` -/

/-- The noncollinear six-point multiset from Remark 1: four copies of `(1, -1)` and one copy
each of `(1, 5)` and `(-5, -1)`. -/
def noncollinearSix : Multiset Point :=
  ((1, 5) : Point) ::ₘ ((-5, -1) : Point) ::ₘ Multiset.replicate 4 (1, -1)

lemma noncollinearSix_ne_zero : noncollinearSix ≠ 0 :=
  Multiset.cons_ne_zero

lemma noncollinearSix_card : noncollinearSix.card = 6 := by
  rw [noncollinearSix, Multiset.card_cons, Multiset.card_cons, Multiset.card_replicate]

lemma noncollinearSix_sum_map (f : Point → ℝ) :
    (noncollinearSix.map f).sum = f (1, 5) + f (-5, -1) + 4 * f (1, -1) := by
  rw [noncollinearSix, Multiset.map_cons, Multiset.map_cons, Multiset.map_replicate,
    Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate, nsmul_eq_mul]
  norm_num
  ring

lemma noncollinearSix_mean : multisetMean noncollinearSix = (0, 0) := by
  apply Prod.ext
  · unfold multisetMean
    dsimp only
    rw [noncollinearSix_sum_map, noncollinearSix_card]
    norm_num
  · unfold multisetMean
    dsimp only
    rw [noncollinearSix_sum_map, noncollinearSix_card]
    norm_num

lemma noncollinearSix_optLoss : optLoss noncollinearSix = 10 := by
  rw [optLoss_eq_multisetVar _ noncollinearSix_ne_zero, multisetVar, noncollinearSix_mean]
  unfold multisetLoss
  rw [noncollinearSix_sum_map, noncollinearSix_card]
  unfold sqDist
  norm_num

lemma noncollinearSix_selection_loss_ge (x : Fin 3 → Point)
    (hx : ∀ k : Fin 3, x k ∈ noncollinearSix) :
    12 ≤ multisetLoss noncollinearSix (selectionMean x) := by
  classical
  have hmem : ∀ k : Fin 3, x k = (1, 5) ∨ x k = (-5, -1) ∨ x k = (1, -1) := by
    intro k
    have hk := hx k
    rw [noncollinearSix, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_replicate] at hk
    rcases hk with h | h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hne1 : ((1, 5) : Point) ≠ (-5, -1) := by
    intro h
    have h1 := congrArg Prod.fst h
    norm_num at h1
  have hne2 : ((1, -1) : Point) ≠ (-5, -1) := by
    intro h
    have h1 := congrArg Prod.fst h
    norm_num at h1
  have hne3 : ((-5, -1) : Point) ≠ (1, 5) := hne1.symm
  have hne4 : ((1, -1) : Point) ≠ (1, 5) := by
    intro h
    have h2 := congrArg Prod.snd h
    norm_num at h2
  let k2 : ℕ := (Finset.univ.filter (fun k : Fin 3 => x k = (1, 5))).card
  let k3 : ℕ := (Finset.univ.filter (fun k : Fin 3 => x k = (-5, -1))).card
  have hsum1 : ∑ k : Fin 3, (x k).1 = 3 - 6 * (k3 : ℝ) := by
    have h1 : ∑ k : Fin 3, (x k).1 =
        ∑ k : Fin 3, ((1 : ℝ) - if x k = (-5, -1) then (6 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases hmem k with h | h | h
      · rw [h, if_neg hne1]; norm_num
      · rw [h, if_pos rfl]; norm_num
      · rw [h, if_neg hne2]; norm_num
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, k3]
    norm_num
    ring
  have hsum2 : ∑ k : Fin 3, (x k).2 = -3 + 6 * (k2 : ℝ) := by
    have h2 : ∑ k : Fin 3, (x k).2 =
        ∑ k : Fin 3, ((-1 : ℝ) + if x k = (1, 5) then (6 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases hmem k with h | h | h
      · rw [h, if_pos rfl]; norm_num
      · rw [h, if_neg hne3]; norm_num
      · rw [h, if_neg hne4]; norm_num
    rw [h2, Finset.sum_add_distrib, ← Finset.sum_filter]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, k2]
    norm_num
    ring
  have hmean_x : selectionMean x = (1 - 2 * (k3 : ℝ), 2 * (k2 : ℝ) - 1) := by
    unfold selectionMean
    rw [hsum1, hsum2]
    apply Prod.ext <;> dsimp only <;> rw [Nat.cast_ofNat] <;> ring
  rw [multisetLoss_eq_var_add_sqDist _ noncollinearSix_ne_zero,
    ← optLoss_eq_multisetVar _ noncollinearSix_ne_zero,
    noncollinearSix_optLoss, noncollinearSix_mean, hmean_x]
  unfold sqDist
  dsimp only
  have hsq1 : (1 : ℝ) ≤ (1 - 2 * (k3 : ℝ) - 0) ^ 2 := by
    have h := odd_int_sq_ge_one k3
    have heq : (1 - 2 * (k3 : ℝ) - 0) ^ 2 = (2 * (k3 : ℝ) - 1) ^ 2 := by ring
    linarith
  have hsq2 : (1 : ℝ) ≤ (2 * (k2 : ℝ) - 1 - 0) ^ 2 := by
    have h := odd_int_sq_ge_one k2
    have heq : (2 * (k2 : ℝ) - 1 - 0) ^ 2 = (2 * (k2 : ℝ) - 1) ^ 2 := by ring
    linarith
  linarith

/-- Remark 1: the noncollinear six-point multiset attains `L_D^* = 10`, `L_D^*(3) = 12`,
and the sharp ratio `L_D^*(3) / L_D^* = 6 / 5`. -/
theorem noncollinearSix_ratio :
    optLoss noncollinearSix = 10 ∧
    optSelectionLoss noncollinearSix 3 = 12 ∧
    optSelectionLoss noncollinearSix 3 / optLoss noncollinearSix = 6 / 5 ∧
    lossRatio noncollinearSix 3 = 6 / 5 := by
  have hopt := noncollinearSix_optLoss
  have hsel : optSelectionLoss noncollinearSix 3 = 12 := by
    apply le_antisymm
    · let x0 : Fin 3 → Point := fun _ => (1, -1)
      have hx0 : ∀ k : Fin 3, x0 k ∈ noncollinearSix := fun _ =>
        Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
          (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      have hmean0 : selectionMean x0 = (1, -1) := by
        unfold selectionMean
        dsimp only [x0]
        simp only [Fin.sum_univ_three]
        apply Prod.ext <;> norm_num
      have hloss0 : multisetLoss noncollinearSix (selectionMean x0) = 12 := by
        rw [hmean0]
        unfold multisetLoss
        rw [noncollinearSix_sum_map, noncollinearSix_card]
        unfold sqDist
        norm_num
      rw [← hloss0]
      exact optSelectionLoss_le_of_selection noncollinearSix noncollinearSix_ne_zero x0 hx0
    · exact le_optSelectionLoss_of_forall noncollinearSix noncollinearSix_ne_zero
        noncollinearSix_selection_loss_ge
  have hdiv : optSelectionLoss noncollinearSix 3 / optLoss noncollinearSix = 6 / 5 := by
    rw [hsel, hopt]
    norm_num
  have hrat : lossRatio noncollinearSix 3 = 6 / 5 := by
    unfold lossRatio
    rw [if_neg (by rw [hopt]; norm_num), hdiv]
  exact ⟨hopt, hsel, hdiv, hrat⟩

/-! ### Remark 2: Higher-dimensional extension of Lemma 7 and counting gap of Lemma 8 -/

/-- General `m`-label categorical covariance `C_p = diag(p) - p pᵀ`. -/
def catCovGen {m : ℕ} (p : Fin m → ℝ) (i j : Fin m) : ℝ :=
  (if i = j then p i else 0) - p i * p j

/-- General `m`-label remainder matrix `R_k = (n - 1) diag(k) - k kᵀ`. -/
def triangleRemainderGen {m : ℕ} (n : ℕ) (k : Fin m → ℕ) (i j : Fin m) : ℝ :=
  ((n - 1 : ℕ) : ℝ) * (if i = j then (k i : ℝ) else 0) - (k i : ℝ) * (k j : ℝ)

/-- General `m`-label triangle weights `β_h = (n² p_h - (n - 1) k_h) / (2n - 1)`. -/
noncomputable def triangleWeightsGen {m : ℕ} (n : ℕ) (p : Fin m → ℝ) (k : Fin m → ℕ)
    (h : Fin m) : ℝ :=
  ((n : ℝ) ^ 2 * p h - ((n - 1 : ℕ) : ℝ) * (k h : ℝ)) / (2 * (n : ℝ) - 1)

/-- Remark 2 (part 1): the triangle second-moment identity `M_λ = r_n C_p - (r_n / n²) R_k`
extends verbatim to any number `m` of labels. -/
theorem triangle_identity_general {m : ℕ} (n : ℕ) (hn : 2 ≤ n)
    (p : Fin m → ℝ) (hp_sum : ∑ i : Fin m, p i = 1)
    (k : Fin m → ℕ) (hk_sum : ∑ i : Fin m, k i = n - 1) (i j : Fin m) :
    ∑ h : Fin m, triangleWeightsGen n p k h *
        (((k i + if i = h then (1 : ℕ) else 0 : ℕ) : ℝ) / (n : ℝ) - p i) *
        (((k j + if j = h then (1 : ℕ) else 0 : ℕ) : ℝ) / (n : ℝ) - p j) =
      rConst n * catCovGen p i j - (rConst n / (n : ℝ) ^ 2) * triangleRemainderGen n k i j := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hden : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := nat_cast_sub_one (by omega)
  have hk_real : ∑ h : Fin m, (k h : ℝ) = (n : ℝ) - 1 := by
    have h : ∑ h : Fin m, (k h : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk_sum
    rw [h, hnm1]
  have hβ_sum : ∑ h : Fin m, triangleWeightsGen n p k h = 1 := by
    unfold triangleWeightsGen
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hp_sum, hk_real, hnm1]
    rw [← div_eq_mul_inv, div_eq_iff hden]
    ring
  let β : Fin m → ℝ := triangleWeightsGen n p k
  let a : Fin m → ℝ := fun idx => (k idx : ℝ) / (n : ℝ) - p idx
  have hcoord : ∀ (h idx : Fin m),
      ((k idx + if idx = h then (1 : ℕ) else 0 : ℕ) : ℝ) / (n : ℝ) - p idx =
        a idx + if idx = h then 1 / (n : ℝ) else 0 := by
    intro h idx
    dsimp only [a]
    by_cases hih : idx = h
    · simp [hih, Nat.cast_add, add_div]
      ring
    · simp [hih]
  have hM : ∑ h : Fin m, β h *
        (((k i + if i = h then (1 : ℕ) else 0 : ℕ) : ℝ) / (n : ℝ) - p i) *
        (((k j + if j = h then (1 : ℕ) else 0 : ℕ) : ℝ) / (n : ℝ) - p j) =
      a i * a j + a i * β j / (n : ℝ) + a j * β i / (n : ℝ) +
      (if i = j then β i / (n : ℝ) ^ 2 else 0) := by
    have hterm : ∀ h : Fin m,
        β h * (((k i + if i = h then (1 : ℕ) else 0 : ℕ) : ℝ) / (n : ℝ) - p i) *
              (((k j + if j = h then (1 : ℕ) else 0 : ℕ) : ℝ) / (n : ℝ) - p j) =
          β h * (a i * a j) +
          (if j = h then β h * (a i / (n : ℝ)) else 0) +
          (if i = h then β h * (a j / (n : ℝ)) else 0) +
          (if i = h then if j = h then β h / (n : ℝ) ^ 2 else 0 else 0) := by
      intro h
      rw [hcoord h i, hcoord h j]
      by_cases hi : i = h <;> by_cases hj : j = h <;> simp [hi, hj] <;> ring
    rw [Finset.sum_congr rfl fun h _ => hterm h]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hβ_sum, one_mul]
    rw [sum_ite_eq_left_of_mem (Finset.mem_univ j) (fun h => β h * (a i / (n : ℝ)))]
    rw [sum_ite_eq_left_of_mem (Finset.mem_univ i) (fun h => β h * (a j / (n : ℝ)))]
    have h4 : ∑ h : Fin m, (if i = h then if j = h then β h / (n : ℝ) ^ 2 else 0 else 0) =
        if i = j then β i / (n : ℝ) ^ 2 else 0 := by
      rw [sum_ite_eq_left_of_mem (Finset.mem_univ i)
        (fun h => if j = h then β h / (n : ℝ) ^ 2 else 0)]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [h4]
    ring
  have hM' : ∑ h : Fin m, triangleWeightsGen n p k h *
        (((k i + if i = h then (1 : ℕ) else 0 : ℕ) : ℝ) / (n : ℝ) - p i) *
        (((k j + if j = h then (1 : ℕ) else 0 : ℕ) : ℝ) / (n : ℝ) - p j) =
      a i * a j + a i * β j / (n : ℝ) + a j * β i / (n : ℝ) +
      (if i = j then β i / (n : ℝ) ^ 2 else 0) := hM
  rw [hM']
  dsimp only [a, β]
  unfold triangleWeightsGen rConst catCovGen triangleRemainderGen
  rw [hnm1]
  generalize hd_eq : 2 * (n : ℝ) - 1 = d
  have hd : d ≠ 0 := by rw [← hd_eq]; exact hden
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    field_simp
    rw [← hd_eq]
    ring
  · simp only [hij, ↓reduceIte]
    field_simp
    rw [← hd_eq]
    ring

/-- Remark 2 (part 2): the remainder matrix `R_k = (n - 1) diag(k) - k kᵀ` is positive
semidefinite for any number `m` of labels. -/
theorem triangleRemainderGen_psd {m n : ℕ} {k : Fin m → ℕ} (hk : ∑ i : Fin m, k i = n - 1)
    (x : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, x i * triangleRemainderGen n k i j * x j := by
  have hks : ∑ i : Fin m, (k i : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk
  have hsplit : ∑ i : Fin m, ∑ j : Fin m, x i * triangleRemainderGen n k i j * x j =
      ((n - 1 : ℕ) : ℝ) * (∑ i : Fin m, (k i : ℝ) * x i ^ 2) -
      (∑ i : Fin m, (k i : ℝ) * x i) ^ 2 := by
    have hrow : ∀ i : Fin m, ∑ j : Fin m, x i * triangleRemainderGen n k i j * x j =
        ((n - 1 : ℕ) : ℝ) * ((k i : ℝ) * x i ^ 2) -
        ((k i : ℝ) * x i) * ∑ j : Fin m, (k j : ℝ) * x j := by
      intro i
      have heq : ∑ j : Fin m, x i * triangleRemainderGen n k i j * x j =
          (∑ j : Fin m, if i = j then ((n - 1 : ℕ) : ℝ) * ((k i : ℝ) * x i ^ 2) else 0) -
          ∑ j : Fin m, ((k i : ℝ) * x i) * ((k j : ℝ) * x j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold triangleRemainderGen
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]; ring
      rw [heq,
        sum_ite_eq_left_of_mem (Finset.mem_univ i)
          (fun _ => ((n - 1 : ℕ) : ℝ) * ((k i : ℝ) * x i ^ 2)),
        ← Finset.mul_sum]
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hpair : ∑ i : Fin m, ∑ j : Fin m, (k i : ℝ) * (k j : ℝ) * (x i - x j) ^ 2 =
      2 * (((n - 1 : ℕ) : ℝ) * (∑ i : Fin m, (k i : ℝ) * x i ^ 2) -
        (∑ i : Fin m, (k i : ℝ) * x i) ^ 2) := by
    have hrow : ∀ i : Fin m, ∑ j : Fin m, (k i : ℝ) * (k j : ℝ) * (x i - x j) ^ 2 =
        ((k i : ℝ) * x i ^ 2) * (∑ j : Fin m, (k j : ℝ)) -
        2 * ((k i : ℝ) * x i) * (∑ j : Fin m, (k j : ℝ) * x j) +
        (k i : ℝ) * (∑ j : Fin m, (k j : ℝ) * x j ^ 2) := by
      intro i
      have hexp : ∑ j : Fin m, (k i : ℝ) * (k j : ℝ) * (x i - x j) ^ 2 =
          ∑ j : Fin m, (((k i : ℝ) * x i ^ 2) * (k j : ℝ) -
            (2 * ((k i : ℝ) * x i)) * ((k j : ℝ) * x j) +
            (k i : ℝ) * ((k j : ℝ) * x j ^ 2)) := by
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [hrow, hks]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hks]
    have h2pull : ∑ i : Fin m, 2 * ((k i : ℝ) * x i) = 2 * ∑ i : Fin m, (k i : ℝ) * x i := by
      rw [Finset.mul_sum]
    rw [h2pull]
    ring
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (k i : ℝ) * (k j : ℝ) * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [hsplit]
  linarith

/-- Remark 2 (part 3): for `d + 1` labels, the floor-counting argument gives
`∑_i ⌊n² p_i / (n - 1)⌋ > n - d + 1 / (n - 1)`. -/
theorem floor_sum_lower_bound_general (d n : ℕ) (hn : 2 ≤ n)
    (p : Fin (d + 1) → ℝ) (hp_sum : ∑ i : Fin (d + 1), p i = 1) :
    (n : ℝ) - (d : ℝ) + 1 / ((n : ℝ) - 1) <
      ∑ i : Fin (d + 1), (Nat.floor ((n : ℝ) ^ 2 * p i / ((n - 1 : ℕ) : ℝ)) : ℝ) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := nat_cast_sub_one (by omega)
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  let x : Fin (d + 1) → ℝ := fun i => (n : ℝ) ^ 2 * p i / ((n - 1 : ℕ) : ℝ)
  have hstrict : ∀ i : Fin (d + 1), x i - 1 < (Nat.floor (x i) : ℝ) := fun i => by
    linarith [Nat.lt_floor_add_one (x i)]
  have hsum_lt : ∑ i : Fin (d + 1), (x i - 1) < ∑ i : Fin (d + 1), (Nat.floor (x i) : ℝ) :=
    Finset.sum_lt_sum (fun i _ => le_of_lt (hstrict i)) ⟨0, Finset.mem_univ 0, hstrict 0⟩
  have hsum_x : ∑ i : Fin (d + 1), x i = (n : ℝ) ^ 2 / ((n : ℝ) - 1) := by
    dsimp only [x]
    rw [hnm1]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hp_sum, mul_one]
  have hsum_lhs : ∑ i : Fin (d + 1), (x i - 1) = (n : ℝ) - (d : ℝ) + 1 / ((n : ℝ) - 1) := by
    rw [Finset.sum_sub_distrib, hsum_x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [← hsum_lhs]
  exact hsum_lt

end PlanarDataSelection
