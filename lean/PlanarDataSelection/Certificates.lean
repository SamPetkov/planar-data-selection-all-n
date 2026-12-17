import PlanarDataSelection.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

/-!
# Grid certificates, extraction, and moments criterion (Section 3)

This module formalizes the grid `G_n` of `n`-point selection weight vectors on three
labelled points, probability distributions `λ` on `G_n`, the categorical covariance matrix
`C_p = diag(p) - p pᵀ`, the second-moment matrix `M_λ`, general certificates
(`M_λ ⪯ r_n C_p`, Equation `(4)`), exact certificates (`M_λ = r_n C_p`, Equation `(5)`),
the Extraction Lemma (Lemma 2, `lem:extract`), the Moments Lemma (Lemma 3, `lem:moments`),
and permutation transport for label relabelling.
-/

namespace PlanarDataSelection

/-- A probability weight vector `p = (p_0, p_1, p_2)` in the standard 2-simplex. -/
def IsSimplex3 (p : Fin 3 → ℝ) : Prop :=
  (∀ i : Fin 3, 0 ≤ p i) ∧ p 0 + p 1 + p 2 = 1

/-- An integer multiplicity triple `k ∈ ℤ_{≥ 0}^3` with `k_0 + k_1 + k_2 = n`,
encoding the grid point `s = k / n ∈ G_n`. -/
structure GridPoint (n : ℕ) where
  counts : Fin 3 → ℕ
  sum_counts : counts 0 + counts 1 + counts 2 = n

/-- Real coordinate `s_i = k_i / n` of a grid point `g ∈ G_n`. -/
noncomputable def GridPoint.coord {n : ℕ} (g : GridPoint n) (i : Fin 3) : ℝ :=
  (g.counts i : ℝ) / (n : ℝ)

lemma GridPoint.sum_coord {n : ℕ} (hn : 1 ≤ n) (g : GridPoint n) :
    g.coord 0 + g.coord 1 + g.coord 2 = 1 := by
  unfold GridPoint.coord
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsum : (g.counts 0 : ℝ) + (g.counts 1 : ℝ) + (g.counts 2 : ℝ) = (n : ℝ) := by
    exact_mod_cast g.sum_counts
  field_simp
  linarith

/-- A finitely supported probability distribution `λ` on `G_n`. -/
structure GridDistribution (n : ℕ) where
  atoms : ℕ
  point : Fin atoms → GridPoint n
  prob : Fin atoms → ℝ
  prob_nonneg : ∀ a : Fin atoms, 0 ≤ prob a
  sum_prob : ∑ a : Fin atoms, prob a = 1

/-- Categorical covariance matrix `C_p = diag(p) - p pᵀ`. -/
def catCov (p : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then p i else 0) - p i * p j

/-- Second-moment matrix `M_λ = ∑_s λ_s (s - p)(s - p)ᵀ` around `p`. -/
noncomputable def secondMomentMat {n : ℕ} (lam : GridDistribution n) (p : Fin 3 → ℝ)
    (i j : Fin 3) : ℝ :=
  ∑ a : Fin lam.atoms,
    lam.prob a * ((lam.point a).coord i - p i) * ((lam.point a).coord j - p j)

/-- Positive semidefiniteness of a `3 × 3` real matrix (`xᵀ A x ≥ 0` for all `x ∈ ℝ³`). -/
def IsPSD3 (A : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ x : Fin 3 → ℝ, 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, x i * A i j * x j

/-- A certificate for `(n, p)` (Definition in Section 3, Equation `(4)`): a distribution `λ`
on `G_n` placing zero probability on selections using zero-weight labels and satisfying
`M_λ ⪯ r_n C_p`. -/
structure Certificate (n : ℕ) (p : Fin 3 → ℝ) where
  dist : GridDistribution n
  padding : ∀ a : Fin dist.atoms, ∀ i : Fin 3,
    p i = 0 → 0 < (dist.point a).counts i → dist.prob a = 0
  psd_gap : IsPSD3 (fun i j => rConst n * catCov p i j - secondMomentMat dist p i j)

/-- An exact certificate for `(n, p)` (Equation `(5)`): `M_λ = r_n C_p`. -/
structure ExactCertificate (n : ℕ) (p : Fin 3 → ℝ) where
  dist : GridDistribution n
  padding : ∀ a : Fin dist.atoms, ∀ i : Fin 3,
    p i = 0 → 0 < (dist.point a).counts i → dist.prob a = 0
  exact_eq : ∀ i j : Fin 3, secondMomentMat dist p i j = rConst n * catCov p i j

/-- Every exact certificate is in particular a certificate. -/
def ExactCertificate.toCertificate {n : ℕ} {p : Fin 3 → ℝ}
    (c : ExactCertificate n p) : Certificate n p where
  dist := c.dist
  padding := c.padding
  psd_gap := by
    intro x
    have hzero : ∀ i j : Fin 3,
        x i * (rConst n * catCov p i j - secondMomentMat c.dist p i j) * x j = 0 := by
      intro i j
      rw [c.exact_eq i j, sub_self, mul_zero, zero_mul]
    simp only [hzero, Finset.sum_const_zero]
    exact le_refl 0

/-! ### Converting a grid point to an explicit `n`-point selection -/

/-- Explicit `n`-point selection of `(v 0, v 1, v 2)` with multiplicities given by `g.counts`. -/
def gridSelection {n : ℕ} (g : GridPoint n) (v : Fin 3 → Point) (k : Fin n) : Point :=
  if k.val < g.counts 0 then v 0
  else if k.val < g.counts 0 + g.counts 1 then v 1
  else v 2

lemma gridSelection_mem {n : ℕ} {S : Finset Point} {g : GridPoint n} {v : Fin 3 → Point}
    (hmem : ∀ i : Fin 3, 0 < g.counts i → v i ∈ S) (k : Fin n) :
    gridSelection g v k ∈ S := by
  unfold gridSelection
  split_ifs with h0 h1
  · exact hmem 0 (by omega)
  · exact hmem 1 (by omega)
  · have hlt : k.val < n := k.isLt
    have hsum := g.sum_counts
    exact hmem 2 (by omega)

lemma sum_three_blocks (a b c n : ℕ) (hsum : a + b + c = n) (y0 y1 y2 : ℝ) :
    ∑ k : Fin n, (if k.val < a then y0 else if k.val < a + b then y1 else y2) =
      (a : ℝ) * y0 + (b : ℝ) * y1 + (c : ℝ) * y2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < a then y0 else if k < a + b then y1 else y2) n]
  rw [← hsum, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range a, (if k < a then y0 else if k < a + b then y1 else y2) =
      (a : ℝ) * y0 := by
    have hcongr : ∑ k ∈ Finset.range a, (if k < a then y0 else if k < a + b then y1 else y2) =
        ∑ _k ∈ Finset.range a, y0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hka : k < a := Finset.mem_range.mp hk
      simp [hka]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑ k ∈ Finset.range b,
      (if a + k < a then y0 else if a + k < a + b then y1 else y2) = (b : ℝ) * y1 := by
    have hcongr : ∑ k ∈ Finset.range b,
        (if a + k < a then y0 else if a + k < a + b then y1 else y2) =
        ∑ _k ∈ Finset.range b, y1 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkb : k < b := Finset.mem_range.mp hk
      have hnot : ¬ (a + k < a) := by omega
      have hlt : a + k < a + b := by omega
      simp [hnot, hlt]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : ∑ k ∈ Finset.range c,
      (if a + b + k < a then y0 else if a + b + k < a + b then y1 else y2) = (c : ℝ) * y2 := by
    have hcongr : ∑ k ∈ Finset.range c,
        (if a + b + k < a then y0 else if a + b + k < a + b then y1 else y2) =
        ∑ _k ∈ Finset.range c, y2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hnot1 : ¬ (a + b + k < a) := by omega
      have hnot2 : ¬ (a + b + k < a + b) := by omega
      simp [hnot1, hnot2]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h1, h2, h3]

lemma selectionMean_gridSelection_fst {n : ℕ} (g : GridPoint n) (v : Fin 3 → Point) :
    (selectionMean (gridSelection g v)).1 = ∑ i : Fin 3, g.coord i * (v i).1 := by
  unfold selectionMean GridPoint.coord
  have hrew : ∑ k : Fin n, (gridSelection g v k).1 =
      ∑ k : Fin n,
        (if k.val < g.counts 0 then (v 0).1
          else if k.val < g.counts 0 + g.counts 1 then (v 1).1
          else (v 2).1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold gridSelection
    split_ifs <;> rfl
  rw [hrew, sum_three_blocks (g.counts 0) (g.counts 1) (g.counts 2) n g.sum_counts,
    Fin.sum_univ_three]
  ring

lemma selectionMean_gridSelection_snd {n : ℕ} (g : GridPoint n) (v : Fin 3 → Point) :
    (selectionMean (gridSelection g v)).2 = ∑ i : Fin 3, g.coord i * (v i).2 := by
  unfold selectionMean GridPoint.coord
  have hrew : ∑ k : Fin n, (gridSelection g v k).2 =
      ∑ k : Fin n,
        (if k.val < g.counts 0 then (v 0).2
          else if k.val < g.counts 0 + g.counts 1 then (v 1).2
          else (v 2).2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold gridSelection
    split_ifs <;> rfl
  rw [hrew, sum_three_blocks (g.counts 0) (g.counts 1) (g.counts 2) n g.sum_counts,
    Fin.sum_univ_three]
  ring

/-! ### Lemma 2 (`lem:extract`, Extraction) -/

/-- Lemma 2 (`lem:extract`, Extraction): if a certificate exists for `(n, p)`, then
`q_n(P) ≤ r_n V(P)`. -/
theorem extract_selection {n : ℕ} (hn : 1 ≤ n)
    {P : ProbLaw} {v : Fin 3 → Point} {p : Fin 3 → ℝ}
    (hp : IsSimplex3 p)
    (hv_mem : ∀ i : Fin 3, 0 < p i → v i ∈ P.supp)
    (hmean1 : ∑ i : Fin 3, p i * (v i).1 = P.mean.1)
    (hmean2 : ∑ i : Fin 3, p i * (v i).2 = P.mean.2)
    (hvar : ∑ i : Fin 3, p i * sqDist (v i) P.mean = P.variance)
    (cert : Certificate n p) :
    P.qn n ≤ rConst n * P.variance := by
  let w : Fin 3 → Point := fun i => ((v i).1 - P.mean.1, (v i).2 - P.mean.2)
  have hw1 : ∑ i : Fin 3, p i * (w i).1 = 0 := by
    rw [Fin.sum_univ_three] at hmean1 ⊢
    dsimp only [w]
    calc
      p 0 * ((v 0).1 - P.mean.1) + p 1 * ((v 1).1 - P.mean.1) + p 2 * ((v 2).1 - P.mean.1)
          = (p 0 * (v 0).1 + p 1 * (v 1).1 + p 2 * (v 2).1) -
              P.mean.1 * (p 0 + p 1 + p 2) := by ring
      _ = P.mean.1 - P.mean.1 * 1 := by rw [hmean1, hp.2]
      _ = 0 := by ring
  have hw2 : ∑ i : Fin 3, p i * (w i).2 = 0 := by
    rw [Fin.sum_univ_three] at hmean2 ⊢
    dsimp only [w]
    calc
      p 0 * ((v 0).2 - P.mean.2) + p 1 * ((v 1).2 - P.mean.2) + p 2 * ((v 2).2 - P.mean.2)
          = (p 0 * (v 0).2 + p 1 * (v 1).2 + p 2 * (v 2).2) -
              P.mean.2 * (p 0 + p 1 + p 2) := by ring
      _ = P.mean.2 - P.mean.2 * 1 := by rw [hmean2, hp.2]
      _ = 0 := by ring
  -- Squared error of each atom `a` expressed via `s - p` and centred vectors `w`.
  let err : Fin cert.dist.atoms → ℝ := fun a =>
    sqDist (selectionMean (gridSelection (cert.dist.point a) v)) P.mean
  have herr_eq : ∀ a : Fin cert.dist.atoms,
      err a = ∑ i : Fin 3, ∑ j : Fin 3,
        ((cert.dist.point a).coord i - p i) * ((cert.dist.point a).coord j - p j) *
          innerProd (w i) (w j) := by
    intro a
    let g := cert.dist.point a
    have hg_sum : g.coord 0 + g.coord 1 + g.coord 2 = 1 := g.sum_coord hn
    have hdx : (selectionMean (gridSelection g v)).1 - P.mean.1 =
        ∑ i : Fin 3, (g.coord i - p i) * (w i).1 := by
      rw [selectionMean_gridSelection_fst g v, Fin.sum_univ_three, Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hw1
      dsimp only [w] at hw1 ⊢
      calc
        g.coord 0 * (v 0).1 + g.coord 1 * (v 1).1 + g.coord 2 * (v 2).1 - P.mean.1
            = g.coord 0 * (v 0).1 + g.coord 1 * (v 1).1 + g.coord 2 * (v 2).1 -
                P.mean.1 * (g.coord 0 + g.coord 1 + g.coord 2) -
                (p 0 * ((v 0).1 - P.mean.1) + p 1 * ((v 1).1 - P.mean.1) +
                  p 2 * ((v 2).1 - P.mean.1)) := by rw [hg_sum, hw1]; ring
        _ = (g.coord 0 - p 0) * ((v 0).1 - P.mean.1) +
              (g.coord 1 - p 1) * ((v 1).1 - P.mean.1) +
              (g.coord 2 - p 2) * ((v 2).1 - P.mean.1) := by ring
    have hdy : (selectionMean (gridSelection g v)).2 - P.mean.2 =
        ∑ i : Fin 3, (g.coord i - p i) * (w i).2 := by
      rw [selectionMean_gridSelection_snd g v, Fin.sum_univ_three, Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hw2
      dsimp only [w] at hw2 ⊢
      calc
        g.coord 0 * (v 0).2 + g.coord 1 * (v 1).2 + g.coord 2 * (v 2).2 - P.mean.2
            = g.coord 0 * (v 0).2 + g.coord 1 * (v 1).2 + g.coord 2 * (v 2).2 -
                P.mean.2 * (g.coord 0 + g.coord 1 + g.coord 2) -
                (p 0 * ((v 0).2 - P.mean.2) + p 1 * ((v 1).2 - P.mean.2) +
                  p 2 * ((v 2).2 - P.mean.2)) := by rw [hg_sum, hw2]; ring
        _ = (g.coord 0 - p 0) * ((v 0).2 - P.mean.2) +
              (g.coord 1 - p 1) * ((v 1).2 - P.mean.2) +
              (g.coord 2 - p 2) * ((v 2).2 - P.mean.2) := by ring
    dsimp only [err]
    unfold sqDist
    rw [hdx, hdy]
    dsimp only [g]
    simp only [Fin.sum_univ_three, innerProd]
    ring
  -- `E ‖Y‖² = tr(M_λ Γ)`.
  have hExp : ∑ a : Fin cert.dist.atoms, cert.dist.prob a * err a =
      ∑ i : Fin 3, ∑ j : Fin 3,
        secondMomentMat cert.dist p i j * innerProd (w i) (w j) := by
    calc
      ∑ a : Fin cert.dist.atoms, cert.dist.prob a * err a
          = ∑ a : Fin cert.dist.atoms, ∑ i : Fin 3, ∑ j : Fin 3,
              cert.dist.prob a * ((cert.dist.point a).coord i - p i) *
                ((cert.dist.point a).coord j - p j) * innerProd (w i) (w j) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [herr_eq a, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 3, ∑ a : Fin cert.dist.atoms, ∑ j : Fin 3,
              cert.dist.prob a * ((cert.dist.point a).coord i - p i) *
                ((cert.dist.point a).coord j - p j) * innerProd (w i) (w j) := Finset.sum_comm
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin cert.dist.atoms,
              cert.dist.prob a * ((cert.dist.point a).coord i - p i) *
                ((cert.dist.point a).coord j - p j) * innerProd (w i) (w j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
            secondMomentMat cert.dist p i j * innerProd (w i) (w j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun j _ => ?_
              unfold secondMomentMat
              rw [Finset.sum_mul]
  -- `tr(C_p Γ) = V(P)`.
  have hCov : ∑ i : Fin 3, ∑ j : Fin 3, catCov p i j * innerProd (w i) (w j) = P.variance := by
    have hquad : ∑ i : Fin 3, ∑ j : Fin 3, catCov p i j * innerProd (w i) (w j) =
        (∑ i : Fin 3, p i * sqDist (v i) P.mean) -
        (∑ i : Fin 3, p i * (w i).1) ^ 2 -
        (∑ i : Fin 3, p i * (w i).2) ^ 2 := by
      have hrow : ∀ i : Fin 3,
          ∑ j : Fin 3, catCov p i j * innerProd (w i) (w j) =
            p i * sqDist (v i) P.mean -
            (p i * (w i).1) * (∑ j : Fin 3, p j * (w j).1) -
            (p i * (w i).2) * (∑ j : Fin 3, p j * (w j).2) := by
        intro i
        have hsplit : ∑ j : Fin 3, catCov p i j * innerProd (w i) (w j) =
            (∑ j : Fin 3, if i = j then p i * innerProd (w i) (w i) else 0) -
            (∑ j : Fin 3, (p i * (w i).1) * (p j * (w j).1)) -
            (∑ j : Fin 3, (p i * (w i).2) * (p j * (w j).2)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold catCov innerProd
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]; ring
        rw [hsplit,
          sum_ite_eq_left_of_mem (Finset.mem_univ i) (fun _ => p i * innerProd (w i) (w i)),
          ← Finset.mul_sum, ← Finset.mul_sum]
        have hsq : innerProd (w i) (w i) = sqDist (v i) P.mean := by
          unfold innerProd sqDist
          dsimp only [w]
          ring
        rw [hsq]
      simp_rw [hrow]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        sq, sq]
    rw [hquad, hvar, hw1, hw2]
    ring
  -- `tr((r_n C_p - M_λ) Γ) ≥ 0` because `Γ = x xᵀ + y yᵀ` is rank ≤ 2 PSD.
  have hpsd1 := cert.psd_gap (fun i => (w i).1)
  have hpsd2 := cert.psd_gap (fun i => (w i).2)
  have htr_nonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
      (rConst n * catCov p i j - secondMomentMat cert.dist p i j) * innerProd (w i) (w j) := by
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3,
        (rConst n * catCov p i j - secondMomentMat cert.dist p i j) * innerProd (w i) (w j) =
        (∑ i : Fin 3, ∑ j : Fin 3,
          (w i).1 * (rConst n * catCov p i j - secondMomentMat cert.dist p i j) * (w j).1) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          (w i).2 * (rConst n * catCov p i j - secondMomentMat cert.dist p i j) * (w j).2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold innerProd
      ring
    rw [hsum]
    exact add_nonneg hpsd1 hpsd2
  have hExp_le : ∑ a : Fin cert.dist.atoms, cert.dist.prob a * err a ≤ rConst n * P.variance := by
    have hdiff : ∑ i : Fin 3, ∑ j : Fin 3,
        (rConst n * catCov p i j - secondMomentMat cert.dist p i j) * innerProd (w i) (w j) =
        rConst n * P.variance - ∑ a : Fin cert.dist.atoms, cert.dist.prob a * err a := by
      rw [hExp, ← hCov, Finset.mul_sum]
      have hpull : ∑ i : Fin 3, rConst n * ∑ j : Fin 3, catCov p i j * innerProd (w i) (w j) =
          ∑ i : Fin 3, ∑ j : Fin 3, (rConst n * catCov p i j) * innerProd (w i) (w j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- Some atom `a` with positive probability attains `err a ≤ r_n V(P)`.
  have hexists : ∃ a : Fin cert.dist.atoms,
      0 < cert.dist.prob a ∧ err a ≤ rConst n * P.variance := by
    by_contra hnone
    have hstrict : ∀ a : Fin cert.dist.atoms,
        0 < cert.dist.prob a → rConst n * P.variance < err a := by
      intro a hpos
      by_contra hle
      exact hnone ⟨a, hpos, by linarith⟩
    have hex_pos : ∃ a : Fin cert.dist.atoms, 0 < cert.dist.prob a := by
      by_contra hzero_all
      have h0 : ∀ a : Fin cert.dist.atoms, cert.dist.prob a = 0 := by
        intro a
        have hnotpos : ¬ (0 < cert.dist.prob a) := fun h => hzero_all ⟨a, h⟩
        linarith [cert.dist.prob_nonneg a]
      have hsum0 : ∑ a : Fin cert.dist.atoms, cert.dist.prob a = 0 :=
        Finset.sum_eq_zero fun a _ => h0 a
      linarith [cert.dist.sum_prob]
    obtain ⟨a0, ha0⟩ := hex_pos
    have hlt_sum : ∑ a : Fin cert.dist.atoms, cert.dist.prob a * (rConst n * P.variance) <
        ∑ a : Fin cert.dist.atoms, cert.dist.prob a * err a := by
      refine Finset.sum_lt_sum ?_ ⟨a0, Finset.mem_univ a0, mul_lt_mul_of_pos_left (hstrict a0 ha0) ha0⟩
      intro a _
      by_cases hpa : 0 < cert.dist.prob a
      · exact le_of_lt (mul_lt_mul_of_pos_left (hstrict a hpa) hpa)
      · have hpa0 : cert.dist.prob a = 0 := by linarith [cert.dist.prob_nonneg a]
        rw [hpa0, zero_mul, zero_mul]
    rw [← Finset.sum_mul, cert.dist.sum_prob, one_mul] at hlt_sum
    linarith
  obtain ⟨a, ha_pos, ha_le⟩ := hexists
  have hlegal : ∀ k : Fin n, gridSelection (cert.dist.point a) v k ∈ P.supp := by
    refine gridSelection_mem ?_
    intro i hcnt
    have hpi_ne : p i ≠ 0 := by
      intro hpi0
      have hprob0 := cert.padding a i hpi0 hcnt
      linarith
    have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) hpi_ne.symm
    exact hv_mem i hpi_pos
  exact le_trans (P.qn_le_of_selection (gridSelection (cert.dist.point a) v) hlegal) ha_le

/-! ### Lemma 3 (`lem:moments`, Moments criterion for exact certificates) -/

/-- First moment `m = E[S]` of a grid distribution `λ`. -/
noncomputable def firstMoment {n : ℕ} (lam : GridDistribution n) (i : Fin 3) : ℝ :=
  ∑ a : Fin lam.atoms, lam.prob a * (lam.point a).coord i

/-- Raw second moment `Q = E[S Sᵀ]` of a grid distribution `λ`. -/
noncomputable def rawSecondMoment {n : ℕ} (lam : GridDistribution n) (i j : Fin 3) : ℝ :=
  ∑ a : Fin lam.atoms, lam.prob a * (lam.point a).coord i * (lam.point a).coord j

/-- Lemma 3 (`lem:moments`): if `m = ((1 + r_n)/2) p + c` and `Q = r_n diag(p) + c pᵀ + p cᵀ`,
then `M_λ = r_n C_p`. -/
theorem exact_of_moments {n : ℕ} (lam : GridDistribution n) (p c : Fin 3 → ℝ)
    (hm : ∀ i : Fin 3, firstMoment lam i = (1 + rConst n) / 2 * p i + c i)
    (hQ : ∀ i j : Fin 3,
      rawSecondMoment lam i j =
        rConst n * (if i = j then p i else 0) + c i * p j + p i * c j) :
    ∀ i j : Fin 3, secondMomentMat lam p i j = rConst n * catCov p i j := by
  intro i j
  have hexp : secondMomentMat lam p i j =
      rawSecondMoment lam i j - firstMoment lam i * p j - p i * firstMoment lam j + p i * p j := by
    unfold secondMomentMat rawSecondMoment firstMoment
    have hrew : ∀ a : Fin lam.atoms,
        lam.prob a * ((lam.point a).coord i - p i) * ((lam.point a).coord j - p j) =
          lam.prob a * (lam.point a).coord i * (lam.point a).coord j -
          (lam.prob a * (lam.point a).coord i) * p j -
          p i * (lam.prob a * (lam.point a).coord j) +
          lam.prob a * (p i * p j) := fun a => by ring
    rw [Finset.sum_congr rfl (fun a _ => hrew a)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, lam.sum_prob, one_mul]
  rw [hexp, hQ i j, hm i, hm j]
  unfold catCov
  ring

/-! ### Permutation transport and sorting on `Fin 3` -/

/-- Permute the three labels of a grid point by `σ : Equiv.Perm (Fin 3)`. -/
def GridPoint.permute {n : ℕ} (σ : Equiv.Perm (Fin 3)) (g : GridPoint n) : GridPoint n where
  counts := fun i => g.counts (σ.symm i)
  sum_counts := by
    have h := Equiv.sum_comp σ.symm g.counts
    rw [Fin.sum_univ_three, Fin.sum_univ_three, g.sum_counts] at h
    exact h

/-- Push a grid distribution forward along a label permutation `σ`. -/
def GridDistribution.permute {n : ℕ} (σ : Equiv.Perm (Fin 3))
    (lam : GridDistribution n) : GridDistribution n where
  atoms := lam.atoms
  point := fun a => (lam.point a).permute σ
  prob := lam.prob
  prob_nonneg := lam.prob_nonneg
  sum_prob := lam.sum_prob

/-- Transport an exact certificate for `p ∘ σ` to an exact certificate for `p`. -/
def ExactCertificate.permute {n : ℕ} {p : Fin 3 → ℝ} (σ : Equiv.Perm (Fin 3))
    (cert : ExactCertificate n (fun i => p (σ i))) : ExactCertificate n p where
  dist := cert.dist.permute σ
  padding := by
    intro a i hpi hcnt
    have hpi' : p (σ (σ.symm i)) = 0 := by simpa using hpi
    exact cert.padding a (σ.symm i) hpi' hcnt
  exact_eq := by
    intro i j
    have hM : secondMomentMat (cert.dist.permute σ) p i j =
        secondMomentMat cert.dist (fun k => p (σ k)) (σ.symm i) (σ.symm j) := by
      unfold secondMomentMat GridDistribution.permute GridPoint.permute GridPoint.coord
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    rw [hM, cert.exact_eq (σ.symm i) (σ.symm j)]
    unfold catCov
    simp [σ.symm.injective.eq_iff]

lemma IsSimplex3.comp_perm {p : Fin 3 → ℝ} (hp : IsSimplex3 p) (σ : Equiv.Perm (Fin 3)) :
    IsSimplex3 (fun i => p (σ i)) := by
  refine ⟨fun i => hp.1 (σ i), ?_⟩
  have h := Equiv.sum_comp σ p
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hp.2] at h
  exact h

/-- Any vector `p : Fin 3 → ℝ` can be sorted into nonincreasing order `p(σ 0) ≥ p(σ 1) ≥ p(σ 2)`. -/
lemma exists_perm_antitone (p : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), p (σ 2) ≤ p (σ 1) ∧ p (σ 1) ≤ p (σ 0) := by
  rcases le_total (p 0) (p 1) with h01 | h10
  · rcases le_total (p 1) (p 2) with h12 | h21
    · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
      · have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by simp
        have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by simp [Equiv.swap_apply_def]
        rw [h2, h1]; exact h01
      · have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by simp [Equiv.swap_apply_def]
        have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by simp
        rw [h1, h0]; exact h12
    · rcases le_total (p 0) (p 2) with h02 | h20
      · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), ?_, ?_⟩
        · have h2 : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 2 = 0 := by
            simp
          have h1 : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 2 := by
            simp [Equiv.swap_apply_def]
          rw [h2, h1]; exact h02
        · have h1 : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 2 := by
            simp [Equiv.swap_apply_def]
          have h0 : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 0 = 1 := by
            simp [Equiv.swap_apply_def]
          rw [h1, h0]; exact h21
      · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
        · have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by simp [Equiv.swap_apply_def]
          have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by simp
          rw [h2, h1]; exact h20
        · have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by simp
          have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by simp
          rw [h1, h0]; exact h01
  · rcases le_total (p 0) (p 2) with h02 | h20
    · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), ?_, ?_⟩
      · have h2 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 2 = 1 := by
          simp [Equiv.swap_apply_def]
        have h1 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 1 = 0 := by
          simp [Equiv.swap_apply_def]
        rw [h2, h1]; exact h10
      · have h1 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 1 = 0 := by
          simp [Equiv.swap_apply_def]
        have h0 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 0 = 2 := by
          simp
        rw [h1, h0]; exact h02
    · rcases le_total (p 1) (p 2) with h12 | h21
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by simp
          have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by simp
          rw [h2, h1]; exact h12
        · have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by simp
          have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by simp [Equiv.swap_apply_def]
          rw [h1, h0]; exact h20
      · exact ⟨Equiv.refl (Fin 3), h21, h10⟩

end PlanarDataSelection
