import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Basic definitions for planar data selection

This module defines planar points, mean squared loss on finite multisets `D ⊂ ℝ²`,
the optimal unconstrained loss `L_D^*`, the optimal `n`-point selection loss `L_D^*(n)`,
the worst-case planar approximation ratio `F(2, n)`, and finitely supported planar
probability laws `ProbLaw`.

It establishes the Pythagorean decomposition (Equation `(1)` of the paper) and the
variance-ratio reformulation (Equation `(2)` of the paper).
-/

namespace PlanarDataSelection

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Point : Type := ℝ × ℝ

/-- Squared Euclidean norm `‖p‖²` on `ℝ²`. -/
def sqNorm (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Squared Euclidean distance `‖p - q‖²` on `ℝ²`. -/
def sqDist (p q : Point) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Euclidean inner product `⟨p, q⟩` on `ℝ²`. -/
def innerProd (p q : Point) : ℝ := p.1 * q.1 + p.2 * q.2

/-- The constant `r_n = 1 / (2n - 1)` appearing throughout the paper. -/
noncomputable def rConst (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) - 1)

lemma nat_cast_sub_one {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

lemma nat_cast_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

lemma sqNorm_nonneg (p : Point) : 0 ≤ sqNorm p :=
  add_nonneg (sq_nonneg p.1) (sq_nonneg p.2)

lemma sqDist_nonneg (p q : Point) : 0 ≤ sqDist p q :=
  add_nonneg (sq_nonneg (p.1 - q.1)) (sq_nonneg (p.2 - q.2))

lemma sqDist_self (p : Point) : sqDist p p = 0 := by
  unfold sqDist
  ring

lemma sqDist_comm (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

lemma sqDist_eq_zero_iff (p q : Point) : sqDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold sqDist at h
    have h1 : (p.1 - q.1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : (p.2 - q.2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))
  · rintro rfl
    exact sqDist_self p

lemma rConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < rConst n := by
  unfold rConst
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos one_pos (by linarith)

lemma one_add_rConst {n : ℕ} (hn : 2 ≤ n) :
    1 + rConst n = (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) := by
  unfold rConst
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

lemma sum_ite_eq_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∈ s) (f : α → ℝ) :
    ∑ z ∈ s, (if z = a then f z else 0) = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd ha h

lemma sum_ite_eq_left_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∈ s) (f : α → ℝ) :
    ∑ z ∈ s, (if a = z then f z else 0) = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd ha h

/-! ### Multiset helper lemmas -/

lemma multiset_exists_mem_of_ne_zero {α : Type*} {D : Multiset α} (hD : D ≠ 0) :
    ∃ z : α, z ∈ D := by
  induction D using Multiset.induction_on with
  | empty => exact absurd rfl hD
  | cons a s _ => exact ⟨a, Multiset.mem_cons_self a s⟩

lemma multiset_card_pos_of_ne_zero {α : Type*} {D : Multiset α} (hD : D ≠ 0) :
    0 < D.card := by
  induction D using Multiset.induction_on with
  | empty => exact absurd rfl hD
  | cons a s _ => simp [Multiset.card_cons]

lemma multiset_sum_map_const_one {α : Type*} (D : Multiset α) :
    (D.map (fun _ => (1 : ℝ))).sum = (D.card : ℝ) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring

lemma multiset_sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α]
    (D : Multiset α) (f : α → ℝ) :
    (D.map f).sum = ∑ z ∈ D.toFinset, (D.count z : ℝ) * f z := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hsplit : ∑ z ∈ s.toFinset, ((a ::ₘ s).count z : ℝ) * f z =
          ∑ z ∈ s.toFinset, ((s.count z : ℝ) * f z + if z = a then f a else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hza : z = a
        · subst hza
          rw [Multiset.count_cons_self]
          simp [Nat.cast_add, add_mul]
        · rw [Multiset.count_cons_of_ne hza]
          simp [hza]
      rw [hsplit, Finset.sum_add_distrib, sum_ite_eq_of_mem ha (fun _ => f a)]
      ring
    · rw [Finset.sum_insert ha]
      have hnot : a ∉ s := fun h => ha (Multiset.mem_toFinset.mpr h)
      have hca : s.count a = 0 := Multiset.count_eq_zero.mpr hnot
      rw [Multiset.count_cons_self, hca]
      have hrest : ∑ z ∈ s.toFinset, ((a ::ₘ s).count z : ℝ) * f z =
          ∑ z ∈ s.toFinset, (s.count z : ℝ) * f z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hne : z ≠ a := fun h => ha (h ▸ hz)
        rw [Multiset.count_cons_of_ne hne]
      rw [hrest]
      simp

lemma multiset_sum_count_eq_card {α : Type*} [DecidableEq α] (D : Multiset α) :
    ∑ z ∈ D.toFinset, (D.count z : ℝ) = (D.card : ℝ) := by
  have h := multiset_sum_map_eq_sum_toFinset D (fun _ => (1 : ℝ))
  rw [multiset_sum_map_const_one] at h
  simpa using h.symm

/-! ### Multiset loss, optimal losses, and `F(2, n)` -/

/-- Mean squared loss `L_D(h) = (1/|D|) ∑_{z ∈ D} ‖h - z‖²`. -/
noncomputable def multisetLoss (D : Multiset Point) (h : Point) : ℝ :=
  (D.map (fun z => sqDist h z)).sum / (D.card : ℝ)

/-- Arithmetic mean `μ(D)` of a finite multiset `D ⊂ ℝ²`. -/
noncomputable def multisetMean (D : Multiset Point) : Point :=
  ((D.map Prod.fst).sum / (D.card : ℝ), (D.map Prod.snd).sum / (D.card : ℝ))

/-- Population variance `V(D) = L_D(μ(D))` of a finite multiset `D ⊂ ℝ²`. -/
noncomputable def multisetVar (D : Multiset Point) : ℝ :=
  multisetLoss D (multisetMean D)

/-- Unconstrained optimal mean squared loss `L_D^* = inf_{h ∈ ℝ²} L_D(h)`. -/
noncomputable def optLoss (D : Multiset Point) : ℝ :=
  sInf (Set.range (multisetLoss D))

/-- Sample mean `(1/n) ∑_{k=1}^n x_k` of an `n`-point selection. -/
noncomputable def selectionMean {n : ℕ} (x : Fin n → Point) : Point :=
  ((∑ k : Fin n, (x k).1) / (n : ℝ), (∑ k : Fin n, (x k).2) / (n : ℝ))

/-- Set of mean squared losses attained by all `n`-point selections from `D` with repetition. -/
def selectionLosses (D : Multiset Point) (n : ℕ) : Set ℝ :=
  { r : ℝ | ∃ x : Fin n → Point, (∀ k : Fin n, x k ∈ D) ∧ r = multisetLoss D (selectionMean x) }

/-- Optimal `n`-point data-selection loss `L_D^*(n)`. -/
noncomputable def optSelectionLoss (D : Multiset Point) (n : ℕ) : ℝ :=
  sInf (selectionLosses D n)

/-- Worst-case loss ratio `L_D^*(n) / L_D^*` with the paper's convention `0 / 0 = 1`. -/
noncomputable def lossRatio (D : Multiset Point) (n : ℕ) : ℝ :=
  if optLoss D = 0 then 1 else optSelectionLoss D n / optLoss D

/-- The planar data-selection constant `F(2, n) = sup_{D ⊂ ℝ², D ≠ ∅} L_D^*(n) / L_D^*`. -/
noncomputable def F2 (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ D : Multiset Point, D ≠ 0 ∧ r = lossRatio D n }

/-! ### Finitely supported probability laws on `ℝ²` -/

/-- A finitely supported probability law `P` on `ℝ²` with exact support `supp`. -/
structure ProbLaw where
  supp : Finset Point
  weight : Point → ℝ
  weight_pos : ∀ z ∈ supp, 0 < weight z
  weight_eq_zero : ∀ z, z ∉ supp → weight z = 0
  sum_weight : ∑ z ∈ supp, weight z = 1

namespace ProbLaw

lemma weight_nonneg (P : ProbLaw) (z : Point) : 0 ≤ P.weight z := by
  by_cases hz : z ∈ P.supp
  · exact le_of_lt (P.weight_pos z hz)
  · rw [P.weight_eq_zero z hz]

lemma supp_nonempty (P : ProbLaw) : P.supp.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h := P.sum_weight
  rw [hemp, Finset.sum_empty] at h
  linarith

/-- Mean `μ(P) = ∑_i p_i z_i`. -/
noncomputable def mean (P : ProbLaw) : Point :=
  (∑ z ∈ P.supp, P.weight z * z.1, ∑ z ∈ P.supp, P.weight z * z.2)

/-- Variance `V(P) = ∑_i p_i ‖z_i - μ(P)‖²`. -/
noncomputable def variance (P : ProbLaw) : ℝ :=
  ∑ z ∈ P.supp, P.weight z * sqDist z P.mean

/-- Second moment `J(P) = ∑_i p_i ‖z_i‖²`. -/
noncomputable def secondMoment (P : ProbLaw) : ℝ :=
  ∑ z ∈ P.supp, P.weight z * sqNorm z

/-- Expected squared distance `L_P(h) = ∑_i p_i ‖h - z_i‖²`. -/
noncomputable def lawLoss (P : ProbLaw) (h : Point) : ℝ :=
  ∑ z ∈ P.supp, P.weight z * sqDist h z

/-- Set of squared distances `‖(1/n) ∑ x_k - μ(P)‖²` over all legal `n`-point selections. -/
def selectionSqErrs (P : ProbLaw) (n : ℕ) : Set ℝ :=
  { r : ℝ | ∃ x : Fin n → Point, (∀ k : Fin n, x k ∈ P.supp) ∧
      r = sqDist (selectionMean x) P.mean }

/-- Minimum squared selection error `q_n(P)`. -/
noncomputable def qn (P : ProbLaw) (n : ℕ) : ℝ :=
  sInf (P.selectionSqErrs n)

lemma variance_nonneg (P : ProbLaw) : 0 ≤ P.variance := by
  unfold variance
  exact Finset.sum_nonneg fun z _ => mul_nonneg (P.weight_nonneg z) (sqDist_nonneg z P.mean)

/-- Variance-second-moment identity `V(P) = ∑ p_i ‖z_i‖² - ‖μ(P)‖²`. -/
theorem variance_eq_secondMoment_sub_sqNorm_mean (P : ProbLaw) :
    P.variance = P.secondMoment - sqNorm P.mean := by
  unfold variance secondMoment
  have hpoint : ∀ z ∈ P.supp,
      P.weight z * sqDist z P.mean =
        P.weight z * sqNorm z -
        2 * P.mean.1 * (P.weight z * z.1) -
        2 * P.mean.2 * (P.weight z * z.2) +
        P.weight z * sqNorm P.mean := by
    intro z _
    unfold sqDist sqNorm
    ring
  rw [Finset.sum_congr rfl hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, P.sum_weight]
  have hm1 : ∑ z ∈ P.supp, P.weight z * z.1 = P.mean.1 := rfl
  have hm2 : ∑ z ∈ P.supp, P.weight z * z.2 = P.mean.2 := rfl
  rw [hm1, hm2]
  unfold sqNorm
  ring

/-- Pythagorean identity `L_P(h) = V(P) + ‖h - μ(P)‖²` (Equation `(1)`). -/
theorem lawLoss_eq_variance_add_sqDist (P : ProbLaw) (h : Point) :
    P.lawLoss h = P.variance + sqDist h P.mean := by
  unfold lawLoss variance
  have hpoint : ∀ z ∈ P.supp,
      P.weight z * sqDist h z =
        P.weight z * sqDist z P.mean +
        P.weight z * sqDist h P.mean +
        2 * (h.1 - P.mean.1) * (P.weight z * P.mean.1 - P.weight z * z.1) +
        2 * (h.2 - P.mean.2) * (P.weight z * P.mean.2 - P.weight z * z.2) := by
    intro z _
    unfold sqDist
    ring
  rw [Finset.sum_congr rfl hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, P.sum_weight, one_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, P.sum_weight, one_mul, one_mul]
  have hm1 : ∑ z ∈ P.supp, P.weight z * z.1 = P.mean.1 := rfl
  have hm2 : ∑ z ∈ P.supp, P.weight z * z.2 = P.mean.2 := rfl
  rw [hm1, hm2]
  ring

lemma exists_isLeast_selectionSqErrs (P : ProbLaw) (n : ℕ) :
    ∃ r : ℝ, IsLeast (P.selectionSqErrs n) r := by
  obtain ⟨z0, hz0⟩ := P.supp_nonempty
  let T : Finset (Fin n → P.supp) := Finset.univ
  have hT : T.Nonempty := ⟨fun _ => ⟨z0, hz0⟩, Finset.mem_univ _⟩
  obtain ⟨yMin, _, hyMin⟩ :=
    Finset.exists_min_image T (fun y => sqDist (selectionMean (fun k => (y k).1)) P.mean) hT
  refine ⟨sqDist (selectionMean (fun k => (yMin k).1)) P.mean, ?_, ?_⟩
  · exact ⟨fun k => (yMin k).1, fun k => (yMin k).2, rfl⟩
  · rintro r ⟨x, hx, rfl⟩
    exact hyMin (fun k => ⟨x k, hx k⟩) (Finset.mem_univ _)

theorem qn_isLeast (P : ProbLaw) (n : ℕ) : IsLeast (P.selectionSqErrs n) (P.qn n) := by
  obtain ⟨r, hr⟩ := P.exists_isLeast_selectionSqErrs n
  have hEq : P.qn n = r := IsGLB.csInf_eq hr.isGLB ⟨r, hr.1⟩
  rw [hEq]
  exact hr

lemma qn_le_of_selection (P : ProbLaw) {n : ℕ} (x : Fin n → Point)
    (hx : ∀ k : Fin n, x k ∈ P.supp) :
    P.qn n ≤ sqDist (selectionMean x) P.mean :=
  (P.qn_isLeast n).2 ⟨x, hx, rfl⟩

open Classical in
/-- Empirical probability law of a nonempty finite multiset `D ⊂ ℝ²`. -/
noncomputable def ofMultiset (D : Multiset Point) (hD : D ≠ 0) : ProbLaw where
  supp := D.toFinset
  weight := fun z => (D.count z : ℝ) / (D.card : ℝ)
  weight_pos := by
    intro z hz
    have hcard : (0 : ℝ) < (D.card : ℝ) := by
      exact_mod_cast multiset_card_pos_of_ne_zero hD
    have hcnt : (0 : ℝ) < (D.count z : ℝ) := by
      exact_mod_cast Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz)
    exact div_pos hcnt hcard
  weight_eq_zero := by
    intro z hz
    have hnot : z ∉ D := fun h => hz (Multiset.mem_toFinset.mpr h)
    rw [Multiset.count_eq_zero.mpr hnot, Nat.cast_zero, zero_div]
  sum_weight := by
    have hcard : (D.card : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (multiset_card_pos_of_ne_zero hD)
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, multiset_sum_count_eq_card, mul_inv_cancel₀ hcard]

lemma mem_supp_ofMultiset (D : Multiset Point) (hD : D ≠ 0) (z : Point) :
    z ∈ (ofMultiset D hD).supp ↔ z ∈ D :=
  Multiset.mem_toFinset

lemma ofMultiset_sum_mul (D : Multiset Point) (hD : D ≠ 0) (f : Point → ℝ) :
    ∑ z ∈ (ofMultiset D hD).supp, (ofMultiset D hD).weight z * f z =
      (D.map f).sum / (D.card : ℝ) := by
  unfold ofMultiset
  dsimp only
  simp_rw [div_eq_mul_inv, mul_right_comm _ (D.card : ℝ)⁻¹]
  rw [← Finset.sum_mul, ← multiset_sum_map_eq_sum_toFinset]

lemma ofMultiset_mean (D : Multiset Point) (hD : D ≠ 0) :
    (ofMultiset D hD).mean = multisetMean D := by
  apply Prod.ext
  · exact ofMultiset_sum_mul D hD Prod.fst
  · exact ofMultiset_sum_mul D hD Prod.snd

lemma ofMultiset_lawLoss (D : Multiset Point) (hD : D ≠ 0) (h : Point) :
    (ofMultiset D hD).lawLoss h = multisetLoss D h :=
  ofMultiset_sum_mul D hD (fun z => sqDist h z)

lemma ofMultiset_variance (D : Multiset Point) (hD : D ≠ 0) :
    (ofMultiset D hD).variance = multisetVar D := by
  unfold variance multisetVar
  rw [ofMultiset_mean D hD]
  have hcomm : ∀ z ∈ (ofMultiset D hD).supp,
      (ofMultiset D hD).weight z * sqDist z (multisetMean D) =
      (ofMultiset D hD).weight z * sqDist (multisetMean D) z := by
    intro z _
    rw [sqDist_comm]
  rw [Finset.sum_congr rfl hcomm]
  exact ofMultiset_sum_mul D hD (fun z => sqDist (multisetMean D) z)

end ProbLaw

/-! ### Consequences for finite multisets (Equations `(1)` and `(2)`) -/

/-- Equation `(1)`: `L_D(h) = V(D) + ‖h - μ(D)‖²` for every nonempty finite multiset `D ⊂ ℝ²`. -/
theorem multisetLoss_eq_var_add_sqDist (D : Multiset Point) (hD : D ≠ 0) (h : Point) :
    multisetLoss D h = multisetVar D + sqDist h (multisetMean D) := by
  have hP := (ProbLaw.ofMultiset D hD).lawLoss_eq_variance_add_sqDist h
  rw [ProbLaw.ofMultiset_lawLoss, ProbLaw.ofMultiset_variance, ProbLaw.ofMultiset_mean] at hP
  exact hP

theorem isLeast_multisetLoss (D : Multiset Point) (hD : D ≠ 0) :
    IsLeast (Set.range (multisetLoss D)) (multisetVar D) := by
  refine ⟨⟨multisetMean D, rfl⟩, ?_⟩
  rintro r ⟨h, rfl⟩
  rw [multisetLoss_eq_var_add_sqDist D hD h]
  linarith [sqDist_nonneg h (multisetMean D)]

theorem optLoss_eq_multisetVar (D : Multiset Point) (hD : D ≠ 0) :
    optLoss D = multisetVar D := by
  have h := isLeast_multisetLoss D hD
  exact IsGLB.csInf_eq h.isGLB ⟨multisetVar D, h.1⟩

lemma optLoss_nonneg (D : Multiset Point) (hD : D ≠ 0) : 0 ≤ optLoss D := by
  rw [optLoss_eq_multisetVar D hD, ← ProbLaw.ofMultiset_variance D hD]
  exact (ProbLaw.ofMultiset D hD).variance_nonneg

theorem multisetLoss_eq_optLoss_iff (D : Multiset Point) (hD : D ≠ 0) (h : Point) :
    multisetLoss D h = optLoss D ↔ h = multisetMean D := by
  rw [optLoss_eq_multisetVar D hD, multisetLoss_eq_var_add_sqDist D hD h]
  constructor
  · intro heq
    have h0 : sqDist h (multisetMean D) = 0 := by linarith
    exact (sqDist_eq_zero_iff h (multisetMean D)).mp h0
  · rintro rfl
    rw [sqDist_self, add_zero]

theorem isLeast_selectionLosses (D : Multiset Point) (hD : D ≠ 0) (n : ℕ) :
    IsLeast (selectionLosses D n) (multisetVar D + (ProbLaw.ofMultiset D hD).qn n) := by
  have hq := (ProbLaw.ofMultiset D hD).qn_isLeast n
  constructor
  · rcases hq.1 with ⟨x, hx, hxq⟩
    refine ⟨x, fun k => (ProbLaw.mem_supp_ofMultiset D hD (x k)).mp (hx k), ?_⟩
    rw [multisetLoss_eq_var_add_sqDist D hD (selectionMean x), ← ProbLaw.ofMultiset_mean D hD, hxq]
  · rintro r ⟨x, hx, rfl⟩
    rw [multisetLoss_eq_var_add_sqDist D hD (selectionMean x), ← ProbLaw.ofMultiset_mean D hD]
    have hle : (ProbLaw.ofMultiset D hD).qn n ≤
        sqDist (selectionMean x) (ProbLaw.ofMultiset D hD).mean :=
      hq.2 ⟨x, fun k => (ProbLaw.mem_supp_ofMultiset D hD (x k)).mpr (hx k), rfl⟩
    linarith

/-- `L_D^*(n) = V(D) + q_n(P)` for every nonempty finite multiset `D ⊂ ℝ²`. -/
theorem optSelectionLoss_eq_var_add_qn (D : Multiset Point) (hD : D ≠ 0) (n : ℕ) :
    optSelectionLoss D n = multisetVar D + (ProbLaw.ofMultiset D hD).qn n := by
  have h := isLeast_selectionLosses D hD n
  exact IsGLB.csInf_eq h.isGLB ⟨_, h.1⟩

lemma optSelectionLoss_le_of_selection (D : Multiset Point) (hD : D ≠ 0) {n : ℕ}
    (x : Fin n → Point) (hx : ∀ k : Fin n, x k ∈ D) :
    optSelectionLoss D n ≤ multisetLoss D (selectionMean x) := by
  rw [optSelectionLoss_eq_var_add_qn D hD n]
  exact (isLeast_selectionLosses D hD n).2 ⟨x, hx, rfl⟩

lemma le_optSelectionLoss_of_forall (D : Multiset Point) (hD : D ≠ 0) {n : ℕ} {B : ℝ}
    (hB : ∀ x : Fin n → Point, (∀ k : Fin n, x k ∈ D) → B ≤ multisetLoss D (selectionMean x)) :
    B ≤ optSelectionLoss D n := by
  rw [optSelectionLoss_eq_var_add_qn D hD n]
  rcases (isLeast_selectionLosses D hD n).1 with ⟨x, hx, hEq⟩
  rw [hEq]
  exact hB x hx

/-- Equation `(2)`: when `L_D^* > 0`, the ratio bound `L_D^*(n) / L_D^* ≤ 2n / (2n - 1)` is
equivalent to `q_n(P) ≤ r_n V(P)`. -/
theorem ratio_le_iff_qn_le {n : ℕ} (hn : 2 ≤ n) (D : Multiset Point) (hD : D ≠ 0)
    (hV : 0 < optLoss D) :
    optSelectionLoss D n / optLoss D ≤ (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) ↔
      (ProbLaw.ofMultiset D hD).qn n ≤ rConst n * (ProbLaw.ofMultiset D hD).variance := by
  rw [optSelectionLoss_eq_var_add_qn D hD n, optLoss_eq_multisetVar D hD] at *
  rw [ProbLaw.ofMultiset_variance D hD, ← one_add_rConst hn]
  rw [div_le_iff₀ hV, add_mul, one_mul]
  constructor <;> intro h <;> linarith

end PlanarDataSelection
