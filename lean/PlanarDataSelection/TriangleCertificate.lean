import PlanarDataSelection.Certificates
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Triangle certificates for every `n ≥ 2` (Section 4: Lemmas 7–8 and Proposition 9)

This module formalizes the general small-triangle certificate construction for all `n ≥ 2`:
- Lemma 7 (`lem:triangle`): given `k ∈ ℤ_{≥ 0}^3` with `k_0 + k_1 + k_2 = n - 1` and
  `(n - 1) k_i ≤ n² p_i`, the three-atom distribution supported on `(k + e_h) / n` with
  weights `β_h = (n² p_h - (n - 1) k_h) / (2n - 1)` satisfies the exact matrix identity
  `M_λ = r_n C_p - (r_n / n²) R_k` (Equation `(6)`), where
  `R_k = (n - 1) diag(k) - k kᵀ ≽ 0`, and forms a certificate for `(n, p)`.
- Lemma 8 (`lem:count`): for every `n ≥ 2` and every `p` in the 2-simplex, such an
  integer triple `k` exists.
- Proposition 9 (`prop:all`): a certificate exists for every `n ≥ 2` and every `p` in the
  2-simplex.
-/

namespace PlanarDataSelection

/-- Remainder matrix `R_k = (n - 1) diag(k) - k kᵀ` in Equation `(6)`. -/
def triangleRemainder (n : ℕ) (k : Fin 3 → ℕ) (i j : Fin 3) : ℝ :=
  ((n - 1 : ℕ) : ℝ) * (if i = j then (k i : ℝ) else 0) - (k i : ℝ) * (k j : ℝ)

/-- Positive semidefiniteness `R_k ≽ 0` via Lagrange's identity. -/
theorem triangleRemainder_psd {n : ℕ} {k : Fin 3 → ℕ} (hk : k 0 + k 1 + k 2 = n - 1) :
    IsPSD3 (triangleRemainder n k) := by
  intro x
  have hks : ∑ i : Fin 3, (k i : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_three]
    exact_mod_cast hk
  have hsplit : ∑ i : Fin 3, ∑ j : Fin 3, x i * triangleRemainder n k i j * x j =
      ((n - 1 : ℕ) : ℝ) * (∑ i : Fin 3, (k i : ℝ) * x i ^ 2) -
      (∑ i : Fin 3, (k i : ℝ) * x i) ^ 2 := by
    have hrow : ∀ i : Fin 3, ∑ j : Fin 3, x i * triangleRemainder n k i j * x j =
        ((n - 1 : ℕ) : ℝ) * ((k i : ℝ) * x i ^ 2) -
        ((k i : ℝ) * x i) * ∑ j : Fin 3, (k j : ℝ) * x j := by
      intro i
      have heq : ∑ j : Fin 3, x i * triangleRemainder n k i j * x j =
          (∑ j : Fin 3, if i = j then ((n - 1 : ℕ) : ℝ) * ((k i : ℝ) * x i ^ 2) else 0) -
          ∑ j : Fin 3, ((k i : ℝ) * x i) * ((k j : ℝ) * x j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold triangleRemainder
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]; ring
      rw [heq,
        sum_ite_eq_left_of_mem (Finset.mem_univ i)
          (fun _ => ((n - 1 : ℕ) : ℝ) * ((k i : ℝ) * x i ^ 2)),
        ← Finset.mul_sum]
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hsplit, ← hks, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  have hLag :
      ((k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ)) *
        ((k 0 : ℝ) * x 0 ^ 2 + (k 1 : ℝ) * x 1 ^ 2 + (k 2 : ℝ) * x 2 ^ 2) -
      ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1 + (k 2 : ℝ) * x 2) ^ 2 =
      (k 0 : ℝ) * (k 1 : ℝ) * (x 0 - x 1) ^ 2 +
      (k 0 : ℝ) * (k 2 : ℝ) * (x 0 - x 2) ^ 2 +
      (k 1 : ℝ) * (k 2 : ℝ) * (x 1 - x 2) ^ 2 := by ring
  rw [hLag]
  positivity

/-- At the corner `k = (n - 1) e_0`, the remainder matrix `R_k` vanishes identically
(remark following Lemma 7). -/
theorem triangleRemainder_corner_eq_zero (n : ℕ) (i j : Fin 3) :
    triangleRemainder n (fun idx => if idx = 0 then n - 1 else 0) i j = 0 := by
  unfold triangleRemainder
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; simp
  · subst hi; simp [hj, Ne.symm hj]
  · subst hj; simp [hi]
  · simp [hi, hj]

/-- Grid vertex `t_h = (k + e_h) / n ∈ G_n` of the small triangle anchored at `k`. -/
def triangleGridPoint (n : ℕ) (k : Fin 3 → ℕ) (hk : k 0 + k 1 + k 2 = n - 1)
    (hn : 1 ≤ n) (h : Fin 3) : GridPoint n where
  counts := fun i => k i + if i = h then 1 else 0
  sum_counts := by
    have hsum : ∑ i : Fin 3, (k i + if i = h then 1 else 0) = n := by
      rw [Finset.sum_add_distrib, Fin.sum_univ_three, hk]
      have h1 : ∑ i : Fin 3, (if i = h then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single h]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ h) hmem
      rw [h1]
      omega
    simpa only [Fin.sum_univ_three] using hsum

/-- Vertex weights `β_h = (n² p_h - (n - 1) k_h) / (2n - 1)` of the triangle distribution. -/
noncomputable def triangleWeights (n : ℕ) (p : Fin 3 → ℝ) (k : Fin 3 → ℕ) (h : Fin 3) : ℝ :=
  ((n : ℝ) ^ 2 * p h - ((n - 1 : ℕ) : ℝ) * (k h : ℝ)) / (2 * (n : ℝ) - 1)

/-- The three-atom triangle probability distribution `λ = ∑_h β_h δ_{t_h}` on `G_n`. -/
noncomputable def triangleDist (n : ℕ) (hn : 2 ≤ n) (p : Fin 3 → ℝ) (hp : IsSimplex3 p)
    (k : Fin 3 → ℕ) (hk : k 0 + k 1 + k 2 = n - 1)
    (hbound : ∀ i : Fin 3, ((n - 1 : ℕ) : ℝ) * (k i : ℝ) ≤ (n : ℝ) ^ 2 * p i) :
    GridDistribution n where
  atoms := 3
  point := triangleGridPoint n k hk (by omega)
  prob := triangleWeights n p k
  prob_nonneg := by
    intro a
    unfold triangleWeights
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (sub_nonneg.mpr (hbound a)) (by linarith)
  sum_prob := by
    rw [Fin.sum_univ_three]
    unfold triangleWeights
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := nat_cast_sub_one (by omega)
    have hks : (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) = (n : ℝ) - 1 := by
      have h : (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk
      rw [h, hnm1]
    have hp2 : p 2 = 1 - p 0 - p 1 := by linarith [hp.2]
    have hk2 : (k 2 : ℝ) = (n : ℝ) - 1 - (k 0 : ℝ) - (k 1 : ℝ) := by linarith
    rw [hnm1, hp2, hk2]
    rw [← add_div, ← add_div, div_eq_iff hden]
    ring

/-- Equation `(6)` (part of Lemma 7): the exact second-moment identity
`M_λ = r_n C_p - (r_n / n²) R_k`. -/
theorem triangle_secondMoment_eq (n : ℕ) (hn : 2 ≤ n) (p : Fin 3 → ℝ) (hp : IsSimplex3 p)
    (k : Fin 3 → ℕ) (hk : k 0 + k 1 + k 2 = n - 1)
    (hbound : ∀ i : Fin 3, ((n - 1 : ℕ) : ℝ) * (k i : ℝ) ≤ (n : ℝ) ^ 2 * p i)
    (i j : Fin 3) :
    secondMomentMat (triangleDist n hn p hp k hk hbound) p i j =
      rConst n * catCov p i j - (rConst n / (n : ℝ) ^ 2) * triangleRemainder n k i j := by
  let β : Fin 3 → ℝ := triangleWeights n p k
  let a : Fin 3 → ℝ := fun idx => (k idx : ℝ) / (n : ℝ) - p idx
  have hβ_sum : ∑ h : Fin 3, β h = 1 := (triangleDist n hn p hp k hk hbound).sum_prob
  have hcoord : ∀ (h idx : Fin 3),
      (triangleGridPoint n k hk (by omega) h).coord idx - p idx =
        a idx + if idx = h then 1 / (n : ℝ) else 0 := by
    intro h idx
    unfold GridPoint.coord triangleGridPoint
    dsimp only [a]
    by_cases hih : idx = h
    · simp [hih, Nat.cast_add, add_div]
      ring
    · simp [hih]
  have hM : secondMomentMat (triangleDist n hn p hp k hk hbound) p i j =
      a i * a j + a i * β j / (n : ℝ) + a j * β i / (n : ℝ) +
      (if i = j then β i / (n : ℝ) ^ 2 else 0) := by
    unfold secondMomentMat triangleDist
    dsimp only
    have hterm : ∀ h : Fin 3,
        β h * ((triangleGridPoint n k hk (by omega) h).coord i - p i) *
              ((triangleGridPoint n k hk (by omega) h).coord j - p j) =
          β h * (a i * a j) +
          (if j = h then β h * (a i / (n : ℝ)) else 0) +
          (if i = h then β h * (a j / (n : ℝ)) else 0) +
          (if i = h then if j = h then β h / (n : ℝ) ^ 2 else 0 else 0) := by
      intro h
      rw [hcoord h i, hcoord h j]
      by_cases hi : i = h <;> by_cases hj : j = h <;> simp [hi, hj] <;> ring
    change ∑ h : Fin 3,
        β h * ((triangleGridPoint n k hk (by omega) h).coord i - p i) *
              ((triangleGridPoint n k hk (by omega) h).coord j - p j) = _
    rw [Finset.sum_congr rfl fun h _ => hterm h]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hβ_sum, one_mul]
    rw [sum_ite_eq_left_of_mem (Finset.mem_univ j) (fun h => β h * (a i / (n : ℝ)))]
    rw [sum_ite_eq_left_of_mem (Finset.mem_univ i) (fun h => β h * (a j / (n : ℝ)))]
    have h4 : ∑ h : Fin 3, (if i = h then if j = h then β h / (n : ℝ) ^ 2 else 0 else 0) =
        if i = j then β i / (n : ℝ) ^ 2 else 0 := by
      rw [sum_ite_eq_left_of_mem (Finset.mem_univ i)
        (fun h => if j = h then β h / (n : ℝ) ^ 2 else 0)]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [h4]
    ring
  rw [hM]
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := nat_cast_sub_one (by omega)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hden : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  dsimp only [a, β]
  unfold triangleWeights rConst catCov triangleRemainder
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

/-- Lemma 7 (`lem:triangle`, Triangle certificate, any `n ≥ 2`): `triangleDist` is a
valid certificate for `(n, p)`. -/
noncomputable def triangleCertificate (n : ℕ) (hn : 2 ≤ n) (p : Fin 3 → ℝ) (hp : IsSimplex3 p)
    (k : Fin 3 → ℕ) (hk : k 0 + k 1 + k 2 = n - 1)
    (hbound : ∀ i : Fin 3, ((n - 1 : ℕ) : ℝ) * (k i : ℝ) ≤ (n : ℝ) ^ 2 * p i) :
    Certificate n p where
  dist := triangleDist n hn p hp k hk hbound
  padding := by
    intro a i hpi hcnt
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      rw [nat_cast_sub_one (by omega)]
      linarith
    have hki_le : ((n - 1 : ℕ) : ℝ) * (k i : ℝ) ≤ 0 := by
      have hb := hbound i
      rw [hpi, mul_zero] at hb
      exact hb
    have hki_zero_real : (k i : ℝ) = 0 := by
      have hki_le0 : (k i : ℝ) ≤ 0 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (k i)]
      linarith [Nat.cast_nonneg (α := ℝ) (k i)]
    have hki_zero : k i = 0 := Nat.cast_eq_zero.mp hki_zero_real
    have hia : i = a := by
      unfold triangleDist triangleGridPoint at hcnt
      dsimp only at hcnt
      rw [hki_zero, zero_add] at hcnt
      by_contra hne
      simp [hne] at hcnt
    subst hia
    unfold triangleDist triangleWeights
    dsimp only
    rw [hpi, hki_zero]
    simp
  psd_gap := by
    intro x
    have hgap : ∀ i j : Fin 3,
        rConst n * catCov p i j - secondMomentMat (triangleDist n hn p hp k hk hbound) p i j =
          (rConst n / (n : ℝ) ^ 2) * triangleRemainder n k i j := by
      intro i j
      rw [triangle_secondMoment_eq n hn p hp k hk hbound i j]
      ring
    have hrew : ∑ i : Fin 3, ∑ j : Fin 3,
          x i * (rConst n * catCov p i j -
            secondMomentMat (triangleDist n hn p hp k hk hbound) p i j) * x j =
        (rConst n / (n : ℝ) ^ 2) *
          ∑ i : Fin 3, ∑ j : Fin 3, x i * triangleRemainder n k i j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hgap i j]
      ring
    rw [hrew]
    have hcoeff : 0 ≤ rConst n / (n : ℝ) ^ 2 :=
      div_nonneg (le_of_lt (rConst_pos hn)) (sq_nonneg _)
    exact mul_nonneg hcoeff (triangleRemainder_psd hk x)

/-- Lemma 8 (`lem:count`): for every `n ≥ 2` and every `p` in the 2-simplex, there exists
`k ∈ ℤ_{≥ 0}^3` with `k_0 + k_1 + k_2 = n - 1` and `(n - 1) k_i ≤ n² p_i` for `i = 0, 1, 2`. -/
theorem exists_triangle_counts (n : ℕ) (hn : 2 ≤ n) (p : Fin 3 → ℝ) (hp : IsSimplex3 p) :
    ∃ k : Fin 3 → ℕ, k 0 + k 1 + k 2 = n - 1 ∧
      ∀ i : Fin 3, ((n - 1 : ℕ) : ℝ) * (k i : ℝ) ≤ (n : ℝ) ^ 2 * p i := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := nat_cast_sub_one (by omega)
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by rw [hnm1_eq]; linarith
  let x : Fin 3 → ℝ := fun i => (n : ℝ) ^ 2 * p i / ((n - 1 : ℕ) : ℝ)
  let c : Fin 3 → ℕ := fun i => Nat.floor (x i)
  have hx_nonneg : ∀ i : Fin 3, 0 ≤ x i := fun i =>
    div_nonneg (mul_nonneg (sq_nonneg _) (hp.1 i)) (le_of_lt hnm1_pos)
  have hx_sum : x 0 + x 1 + x 2 = (n : ℝ) ^ 2 / ((n - 1 : ℕ) : ℝ) := by
    dsimp only [x]
    rw [← add_div, ← add_div, ← mul_add, ← mul_add, hp.2, mul_one]
  have hdiff : x 0 + x 1 + x 2 - 3 - ((n - 2 : ℕ) : ℝ) = 1 / ((n - 1 : ℕ) : ℝ) := by
    rw [hx_sum, Nat.cast_sub hn, Nat.cast_ofNat, hnm1_eq]
    have hne : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have h1pos : (0 : ℝ) < 1 / ((n - 1 : ℕ) : ℝ) := div_pos one_pos hnm1_pos
  have hf0 : x 0 < (c 0 : ℝ) + 1 := Nat.lt_floor_add_one (x 0)
  have hf1 : x 1 < (c 1 : ℝ) + 1 := Nat.lt_floor_add_one (x 1)
  have hf2 : x 2 < (c 2 : ℝ) + 1 := Nat.lt_floor_add_one (x 2)
  have hlt_real : ((n - 2 : ℕ) : ℝ) < ((c 0 + c 1 + c 2 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add]
    linarith
  have hlt_nat : n - 2 < c 0 + c 1 + c 2 := Nat.cast_lt.mp hlt_real
  have hcap : n - 1 ≤ c 0 + c 1 + c 2 := by omega
  let k0 : ℕ := min (c 0) (n - 1)
  let k1 : ℕ := min (c 1) (n - 1 - k0)
  let k2 : ℕ := n - 1 - k0 - k1
  let k : Fin 3 → ℕ := fun i => match i.val with | 0 => k0 | 1 => k1 | _ => k2
  refine ⟨k, ?_, ?_⟩
  · change k0 + k1 + k2 = n - 1
    dsimp only [k0, k1, k2]
    omega
  · intro i
    have hk_le_c : k i ≤ c i := by
      fin_cases i
      · change k0 ≤ c 0; dsimp only [k0]; omega
      · change k1 ≤ c 1; dsimp only [k1]; omega
      · change k2 ≤ c 2; dsimp only [k0, k1, k2]; omega
    have hk_le_x : (k i : ℝ) ≤ x i :=
      le_trans (Nat.cast_le.mpr hk_le_c) (Nat.floor_le (hx_nonneg i))
    have hmul := mul_le_mul_of_nonneg_left hk_le_x (le_of_lt hnm1_pos)
    dsimp only [x] at hmul
    rw [mul_div_cancel₀ _ (ne_of_gt hnm1_pos)] at hmul
    exact hmul

/-- Proposition 9 (`prop:all`): for every `n ≥ 2`, a certificate exists for every `p`
in the 2-simplex. -/
theorem exists_certificate (n : ℕ) (hn : 2 ≤ n) (p : Fin 3 → ℝ) (hp : IsSimplex3 p) :
    Nonempty (Certificate n p) := by
  obtain ⟨k, hk, hbound⟩ := exists_triangle_counts n hn p hp
  exact ⟨triangleCertificate n hn p hp k hk hbound⟩

end PlanarDataSelection
