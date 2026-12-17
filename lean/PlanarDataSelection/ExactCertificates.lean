import PlanarDataSelection.Certificates
import Mathlib.Tactic.NormNum

/-!
# Exact certificates for `n ∈ {2, 3}` (Section 3: Lemmas 4–5 and Proposition 6)

This module constructs:
- Lemma 4 (`lem:corner`): the exact corner certificate for any `n ≥ 2` when
  `p_0 ≥ ((n - 1) / n)²`.
- Lemma 5 (`lem:central`): the exact central certificate for `n = 3` when
  `p_0 ≥ p_1 ≥ p_2` and `p_1 ≥ 1 / 6`.
- Proposition 6 (`prop:cover`): existence of an exact certificate for every `p` in the
  2-simplex when `n = 2` or `n = 3`.
-/

namespace PlanarDataSelection

/-- Lemma 4 (`lem:corner`, Corner certificate, any `n ≥ 2`): if `p_0 ≥ ((n - 1) / n)²`,
then the three-atom distribution on `e_0 + (1/n)(e_1 - e_0)`, `e_0 + (1/n)(e_2 - e_0)`,
and `e_0` with weights `κ p_1`, `κ p_2`, and `1 - κ (p_1 + p_2)` (`κ = n² / (2n - 1)`)
is an exact certificate for `(n, p)`. -/
noncomputable def cornerCertificate (n : ℕ) (hn : 2 ≤ n) (p : Fin 3 → ℝ)
    (hp : IsSimplex3 p) (hp0 : (((n : ℝ) - 1) / (n : ℝ)) ^ 2 ≤ p 0) :
    ExactCertificate n p := by
  let κ : ℝ := (n : ℝ) ^ 2 / (2 * (n : ℝ) - 1)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hden : 2 * (n : ℝ) - 1 ≠ 0 := ne_of_gt hden_pos
  have hκ_nonneg : 0 ≤ κ := div_nonneg (sq_nonneg _) (le_of_lt hden_pos)
  have hp2 : p 2 = 1 - p 0 - p 1 := by linarith [hp.2]
  let g0 : GridPoint n :=
    { counts := fun i => match i.val with | 0 => n - 1 | 1 => 1 | _ => 0
      sum_counts := by change (n - 1) + 1 + 0 = n; omega }
  let g1 : GridPoint n :=
    { counts := fun i => match i.val with | 0 => n - 1 | 1 => 0 | _ => 1
      sum_counts := by change (n - 1) + 0 + 1 = n; omega }
  let g2 : GridPoint n :=
    { counts := fun i => match i.val with | 0 => n | _ => 0
      sum_counts := by change n + 0 + 0 = n; omega }
  let dist : GridDistribution n :=
    { atoms := 3
      point := fun a => match a.val with | 0 => g0 | 1 => g1 | _ => g2
      prob := fun a => match a.val with
        | 0 => κ * p 1
        | 1 => κ * p 2
        | _ => 1 - κ * (p 1 + p 2)
      prob_nonneg := by
        intro a
        fin_cases a
        · exact mul_nonneg hκ_nonneg (hp.1 1)
        · exact mul_nonneg hκ_nonneg (hp.1 2)
        · change 0 ≤ 1 - κ * (p 1 + p 2)
          have hsq : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 * p 0 := by
            have hmul := mul_le_mul_of_nonneg_left hp0 (sq_nonneg (n : ℝ))
            have hlhs : (n : ℝ) ^ 2 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 = ((n : ℝ) - 1) ^ 2 := by
              field_simp
            linarith
          have hrew : 1 - κ * (p 1 + p 2) =
              ((n : ℝ) ^ 2 * p 0 - ((n : ℝ) - 1) ^ 2) / (2 * (n : ℝ) - 1) := by
            dsimp only [κ]
            rw [hp2]
            generalize hd_eq : 2 * (n : ℝ) - 1 = d
            have hd : d ≠ 0 := by rw [← hd_eq]; exact hden
            field_simp
            rw [← hd_eq]
            ring
          rw [hrew]
          exact div_nonneg (by linarith) (le_of_lt hden_pos)
      sum_prob := by
        rw [Fin.sum_univ_three]
        change κ * p 1 + κ * p 2 + (1 - κ * (p 1 + p 2)) = 1
        ring }
  refine
    { dist := dist
      padding := ?_
      exact_eq := ?_ }
  · intro a i hpi hcnt
    fin_cases i
    · have hpi0 : p 0 = 0 := hpi
      have hpos : (0 : ℝ) < (((n : ℝ) - 1) / (n : ℝ)) ^ 2 :=
        sq_pos_of_pos (div_pos (by linarith) (by linarith))
      linarith
    · have hpi1 : p 1 = 0 := hpi
      fin_cases a
      · change κ * p 1 = 0
        rw [hpi1, mul_zero]
      · change 0 < 0 at hcnt
        omega
      · change 0 < 0 at hcnt
        omega
    · have hpi2 : p 2 = 0 := hpi
      fin_cases a
      · change 0 < 0 at hcnt
        omega
      · change κ * p 2 = 0
        rw [hpi2, mul_zero]
      · change 0 < 0 at hcnt
        omega
  · let c : Fin 3 → ℝ := fun i => if i = 0 then ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) else 0
    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := nat_cast_sub_one (by omega)
    refine exact_of_moments dist p c ?_ ?_
    · intro i
      fin_cases i
      · simp [firstMoment, dist, g0, g1, g2, GridPoint.coord, rConst, c, κ,
          Fin.sum_univ_three]
        rw [hnm1, hp2]
        generalize hd_eq : 2 * (n : ℝ) - 1 = d
        have hd : d ≠ 0 := by rw [← hd_eq]; exact hden
        field_simp
        rw [← hd_eq]
        ring
      · simp [firstMoment, dist, g0, g1, g2, GridPoint.coord, rConst, c, κ,
          Fin.sum_univ_three]
        generalize hd_eq : 2 * (n : ℝ) - 1 = d
        have hd : d ≠ 0 := by rw [← hd_eq]; exact hden
        field_simp
        rw [← hd_eq]
        ring
      · simp [firstMoment, dist, g0, g1, g2, GridPoint.coord, rConst, c, κ,
          Fin.sum_univ_three]
        generalize hd_eq : 2 * (n : ℝ) - 1 = d
        have hd : d ≠ 0 := by rw [← hd_eq]; exact hden
        field_simp
        rw [← hd_eq]
        ring
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [rawSecondMoment, dist, g0, g1, g2, GridPoint.coord, rConst, c, κ,
          Fin.sum_univ_three] <;>
        (try rw [hnm1]
         try rw [hp2]
         generalize hd_eq : 2 * (n : ℝ) - 1 = d
         have hd : d ≠ 0 := by rw [← hd_eq]; exact hden
         field_simp
         all_goals (rw [← hd_eq]; ring))

/-- Lemma 5 (`lem:central`, Central certificate, `n = 3`): if `p_0 ≥ p_1 ≥ p_2` and
`p_1 ≥ 1 / 6`, then the four-atom distribution on `(1,1,1)/3`, `(1,2,0)/3`, `(2,1,0)/3`,
`(3,0,0)/3` with weights `(9/5)p_2`, `(9/5)p_1 - 3/10`, `(9/5)p_0 - 3/5`, `1/10`
is an exact certificate for `(3, p)`. -/
noncomputable def centralCertificate (p : Fin 3 → ℝ) (hp : IsSimplex3 p)
    (hord1 : p 2 ≤ p 1) (hord2 : p 1 ≤ p 0) (hp1 : (1 / 6 : ℝ) ≤ p 1) :
    ExactCertificate 3 p := by
  have hp0_ge : (1 / 3 : ℝ) ≤ p 0 := by linarith [hp.2, hord1, hord2]
  let g111 : GridPoint 3 :=
    { counts := fun i => match i.val with | 0 => 1 | 1 => 1 | _ => 1
      sum_counts := by decide }
  let g120 : GridPoint 3 :=
    { counts := fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 0
      sum_counts := by decide }
  let g210 : GridPoint 3 :=
    { counts := fun i => match i.val with | 0 => 2 | 1 => 1 | _ => 0
      sum_counts := by decide }
  let g300 : GridPoint 3 :=
    { counts := fun i => match i.val with | 0 => 3 | _ => 0
      sum_counts := by decide }
  let dist : GridDistribution 3 :=
    { atoms := 4
      point := fun a => match a.val with
        | 0 => g111
        | 1 => g120
        | 2 => g210
        | _ => g300
      prob := fun a => match a.val with
        | 0 => (9 / 5 : ℝ) * p 2
        | 1 => (9 / 5 : ℝ) * p 1 - 3 / 10
        | 2 => (9 / 5 : ℝ) * p 0 - 3 / 5
        | _ => 1 / 10
      prob_nonneg := by
        intro a
        fin_cases a
        · change 0 ≤ (9 / 5 : ℝ) * p 2; linarith [hp.1 2]
        · change 0 ≤ (9 / 5 : ℝ) * p 1 - 3 / 10; linarith
        · change 0 ≤ (9 / 5 : ℝ) * p 0 - 3 / 5; linarith
        · change 0 ≤ (1 / 10 : ℝ); norm_num
      sum_prob := by
        rw [Fin.sum_univ_four]
        change (9 / 5 : ℝ) * p 2 + ((9 / 5 : ℝ) * p 1 - 3 / 10) +
          ((9 / 5 : ℝ) * p 0 - 3 / 5) + 1 / 10 = 1
        linarith [hp.2] }
  refine
    { dist := dist
      padding := ?_
      exact_eq := ?_ }
  · intro a i hpi hcnt
    fin_cases i
    · have hpi0 : p 0 = 0 := hpi
      linarith
    · have hpi1 : p 1 = 0 := hpi
      linarith
    · have hpi2 : p 2 = 0 := hpi
      fin_cases a
      · change (9 / 5 : ℝ) * p 2 = 0
        rw [hpi2, mul_zero]
      · change 0 < 0 at hcnt; omega
      · change 0 < 0 at hcnt; omega
      · change 0 < 0 at hcnt; omega
  · let c : Fin 3 → ℝ := fun i => if i = 2 then 0 else 1 / 5
    have hr3 : rConst 3 = 1 / 5 := by unfold rConst; norm_num
    have hp2 : p 2 = 1 - p 0 - p 1 := by linarith [hp.2]
    refine exact_of_moments dist p c ?_ ?_
    · intro i
      fin_cases i <;>
        simp [firstMoment, dist, g111, g120, g210, g300, GridPoint.coord, hr3, c,
          Fin.sum_univ_four, hp2] <;>
        ring
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [rawSecondMoment, dist, g111, g120, g210, g300, GridPoint.coord, hr3, c,
          Fin.sum_univ_four, hp2] <;>
        ring

/-- Exact certificate for `n = 2` on the entire 2-simplex (case `n = 2` of Proposition 6). -/
theorem exists_exact_certificate_two (p : Fin 3 → ℝ) (hp : IsSimplex3 p) :
    Nonempty (ExactCertificate 2 p) := by
  obtain ⟨σ, h21, h10⟩ := exists_perm_antitone p
  let q : Fin 3 → ℝ := fun i => p (σ i)
  have hq : IsSimplex3 q := hp.comp_perm σ
  have hq0 : ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ)) ^ 2 ≤ q 0 := by
    have hval : ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ)) ^ 2 = 1 / 4 := by norm_num
    have hsum : p (σ 0) + p (σ 1) + p (σ 2) = 1 := hq.2
    have hthird : (1 / 3 : ℝ) ≤ q 0 := by
      change (1 / 3 : ℝ) ≤ p (σ 0)
      linarith
    linarith
  exact ⟨(cornerCertificate 2 (by omega) q hq hq0).permute σ⟩

/-- Exact certificate for `n = 3` on the entire 2-simplex (case `n = 3` of Proposition 6). -/
theorem exists_exact_certificate_three (p : Fin 3 → ℝ) (hp : IsSimplex3 p) :
    Nonempty (ExactCertificate 3 p) := by
  obtain ⟨σ, h21, h10⟩ := exists_perm_antitone p
  let q : Fin 3 → ℝ := fun i => p (σ i)
  have hq : IsSimplex3 q := hp.comp_perm σ
  by_cases hq1 : (1 / 6 : ℝ) ≤ q 1
  · exact ⟨(centralCertificate q hq h21 h10 hq1).permute σ⟩
  · have hq0 : ((((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ)) ^ 2 ≤ q 0 := by
      have hval : ((((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ)) ^ 2 = 4 / 9 := by norm_num
      have hsum : p (σ 0) + p (σ 1) + p (σ 2) = 1 := hq.2
      have hlt : p (σ 1) < 1 / 6 := by
        change ¬ ((1 / 6 : ℝ) ≤ p (σ 1)) at hq1
        linarith
      have hgt : (2 / 3 : ℝ) < q 0 := by
        change (2 / 3 : ℝ) < p (σ 0)
        linarith
      linarith
    exact ⟨(cornerCertificate 3 (by omega) q hq hq0).permute σ⟩

/-- Proposition 6 (`prop:cover`): for `n ∈ {2, 3}`, an exact certificate exists for every `p`
in the 2-simplex. -/
theorem prop_cover {n : ℕ} (hn : n = 2 ∨ n = 3) (p : Fin 3 → ℝ) (hp : IsSimplex3 p) :
    Nonempty (ExactCertificate n p) := by
  rcases hn with rfl | rfl
  · exact exists_exact_certificate_two p hp
  · exact exists_exact_certificate_three p hp

end PlanarDataSelection
