import PlanarDataSelection.SupportReduction
import PlanarDataSelection.ExactCertificates
import PlanarDataSelection.TriangleCertificate
import PlanarDataSelection.Extremal

/-!
# Main Theorems (Theorems 1, 2, and 3)

This module proves the main theorems of Hexagon `2611.00511v1`:
- Theorem 1 (`thm:all`): For every `n ≥ 2` and every nonempty finite multiset `D ⊂ ℝ²`,
  `L_D^*(n) ≤ (2n / (2n - 1)) L_D^*`, with equality for `2n - 1` copies of `(0, 0)` and
  one copy of `(1, 0)`; hence `F(2, n) = 2n / (2n - 1)` and the supremum is attained.
- Theorem 2 (`thm:main`): For `n = 3`, `L_D^*(3) ≤ (6 / 5) L_D^*` with equality for five
  copies of `(0, 0)` and one copy of `(1, 0)`, hence `F(2, 3) = 6 / 5` (attained).
- Theorem 3 (`thm:two`): For `n = 2`, `L_D^*(2) ≤ (4 / 3) L_D^*` with equality for three
  copies of `(0, 0)` and one copy of `(1, 0)`, hence `F(2, 2) = 4 / 3` (attained).

We also record the independent exact-certificate proof of the upper bound for `n ∈ {2, 3}`
using Proposition 6 (`prop:cover`).
-/

namespace PlanarDataSelection

/-- Upper bound `q_n(P) ≤ r_n V(P)` for every finitely supported planar probability law `P`
and every `n ≥ 2`, via support reduction (Lemma 1) and triangle certificates (Proposition 9). -/
theorem qn_le_rConst_mul_variance (n : ℕ) (hn : 2 ≤ n) (P : ProbLaw) :
    P.qn n ≤ rConst n * P.variance := by
  refine qn_le_of_three_point_bound hn ?_ P
  intro P' hcard
  obtain ⟨v, p, hp_nonneg, hp_sum, hv_mem, hmean1, hmean2, hvar⟩ :=
    exists_three_point_rep P' hcard
  have hp : IsSimplex3 p := ⟨hp_nonneg, hp_sum⟩
  obtain ⟨cert⟩ := exists_certificate n hn p hp
  exact extract_selection (by omega) hp hv_mem hmean1 hmean2 hvar cert

/-- Upper bound `L_D^*(n) ≤ (2n / (2n - 1)) L_D^*` for every `n ≥ 2` and every nonempty
finite planar multiset `D ⊂ ℝ²`. -/
theorem upper_bound_all (n : ℕ) (hn : 2 ≤ n) (D : Multiset Point) (hD : D ≠ 0) :
    optSelectionLoss D n ≤ (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * optLoss D := by
  rw [optSelectionLoss_eq_var_add_qn D hD n, optLoss_eq_multisetVar D hD,
    ← ProbLaw.ofMultiset_variance D hD, ← one_add_rConst hn, add_mul, one_mul]
  have hq := qn_le_rConst_mul_variance n hn (ProbLaw.ofMultiset D hD)
  linarith

/-- Independent proof of the upper bound for `n ∈ {2, 3}` via exact certificates
(Proposition 6, `prop:cover`). -/
theorem upper_bound_via_exact_certificate {n : ℕ} (hn : n = 2 ∨ n = 3)
    (D : Multiset Point) (hD : D ≠ 0) :
    optSelectionLoss D n ≤ (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * optLoss D := by
  have hn2 : 2 ≤ n := by omega
  rw [optSelectionLoss_eq_var_add_qn D hD n, optLoss_eq_multisetVar D hD,
    ← ProbLaw.ofMultiset_variance D hD, ← one_add_rConst hn2, add_mul, one_mul]
  have hq : (ProbLaw.ofMultiset D hD).qn n ≤ rConst n * (ProbLaw.ofMultiset D hD).variance := by
    refine qn_le_of_three_point_bound hn2 ?_ (ProbLaw.ofMultiset D hD)
    intro P' hcard
    obtain ⟨v, p, hp_nonneg, hp_sum, hv_mem, hmean1, hmean2, hvar⟩ :=
      exists_three_point_rep P' hcard
    have hp : IsSimplex3 p := ⟨hp_nonneg, hp_sum⟩
    obtain ⟨cert⟩ := prop_cover hn p hp
    exact extract_selection (by omega) hp hv_mem hmean1 hmean2 hvar cert.toCertificate
  linarith

/-- Ratio upper bound `lossRatio D n ≤ 2n / (2n - 1)` for every nonempty finite multiset
`D ⊂ ℝ²` and `n ≥ 2` (with the `0 / 0 = 1` convention when `L_D^* = 0`). -/
theorem lossRatio_le_all (n : ℕ) (hn : 2 ≤ n) (D : Multiset Point) (hD : D ≠ 0) :
    lossRatio D n ≤ (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) := by
  unfold lossRatio
  by_cases hV0 : optLoss D = 0
  · rw [if_pos hV0, ← one_add_rConst hn]
    linarith [rConst_pos hn]
  · rw [if_neg hV0]
    have hVpos : 0 < optLoss D := lt_of_le_of_ne (optLoss_nonneg D hD) (Ne.symm hV0)
    rw [div_le_iff₀ hVpos]
    exact upper_bound_all n hn D hD

/-- The supremum defining `F(2, n)` is attained as a maximum equal to `2n / (2n - 1)`. -/
theorem isGreatest_lossRatio (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest { r : ℝ | ∃ D : Multiset Point, D ≠ 0 ∧ r = lossRatio D n }
      ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) := by
  refine ⟨⟨extremalMultiset n, extremalMultiset_ne_zero n, (prop_lower hn).2.2.symm⟩, ?_⟩
  rintro r ⟨D, hD, rfl⟩
  exact lossRatio_le_all n hn D hD

/-- Exact formula `F(2, n) = 2n / (2n - 1)` for every `n ≥ 2`. -/
theorem F2_eq (n : ℕ) (hn : 2 ≤ n) :
    F2 n = (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) := by
  have h := isGreatest_lossRatio n hn
  exact IsLUB.csSup_eq h.isLUB ⟨_, h.1⟩

/-- Theorem 1 (`thm:all`): For every `n ≥ 2`, every nonempty finite multiset `D ⊂ ℝ²`
satisfies `L_D^*(n) ≤ (2n / (2n - 1)) L_D^*`, with equality for `2n - 1` copies of `(0, 0)`
and one copy of `(1, 0)`; hence `F(2, n) = 2n / (2n - 1)`, and the supremum is attained. -/
theorem theorem_all (n : ℕ) (hn : 2 ≤ n) :
    (∀ D : Multiset Point, D ≠ 0 →
      optSelectionLoss D n ≤ (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * optLoss D) ∧
    optSelectionLoss (extremalMultiset n) n =
      (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * optLoss (extremalMultiset n) ∧
    IsGreatest { r : ℝ | ∃ D : Multiset Point, D ≠ 0 ∧ r = lossRatio D n }
      ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) ∧
    F2 n = (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) :=
  ⟨upper_bound_all n hn, (prop_lower hn).1, isGreatest_lossRatio n hn, F2_eq n hn⟩

/-- Theorem 2 (`thm:main`): Every nonempty finite multiset `D ⊂ ℝ²` satisfies
`L_D^*(3) ≤ (6 / 5) L_D^*`, with equality for five copies of `(0, 0)` and one copy of `(1, 0)`.
Hence `F(2, 3) = 6 / 5`, and the supremum is attained. -/
theorem theorem_main :
    (∀ D : Multiset Point, D ≠ 0 → optSelectionLoss D 3 ≤ (6 / 5 : ℝ) * optLoss D) ∧
    optSelectionLoss (extremalMultiset 3) 3 = (6 / 5 : ℝ) * optLoss (extremalMultiset 3) ∧
    IsGreatest { r : ℝ | ∃ D : Multiset Point, D ≠ 0 ∧ r = lossRatio D 3 } (6 / 5 : ℝ) ∧
    F2 3 = 6 / 5 := by
  have h := theorem_all 3 (by omega)
  have hconst : (2 * ((3 : ℕ) : ℝ)) / (2 * ((3 : ℕ) : ℝ) - 1) = (6 / 5 : ℝ) := by norm_num
  rw [hconst] at h
  exact h

/-- Theorem 3 (`thm:two`): Every nonempty finite multiset `D ⊂ ℝ²` satisfies
`L_D^*(2) ≤ (4 / 3) L_D^*`, with equality for three copies of `(0, 0)` and one copy of `(1, 0)`.
Hence `F(2, 2) = 4 / 3`, and the supremum is attained. -/
theorem theorem_two :
    (∀ D : Multiset Point, D ≠ 0 → optSelectionLoss D 2 ≤ (4 / 3 : ℝ) * optLoss D) ∧
    optSelectionLoss (extremalMultiset 2) 2 = (4 / 3 : ℝ) * optLoss (extremalMultiset 2) ∧
    IsGreatest { r : ℝ | ∃ D : Multiset Point, D ≠ 0 ∧ r = lossRatio D 2 } (4 / 3 : ℝ) ∧
    F2 2 = 4 / 3 := by
  have h := theorem_all 2 (by omega)
  have hconst : (2 * ((2 : ℕ) : ℝ)) / (2 * ((2 : ℕ) : ℝ) - 1) = (4 / 3 : ℝ) := by norm_num
  rw [hconst] at h
  exact h

end PlanarDataSelection
