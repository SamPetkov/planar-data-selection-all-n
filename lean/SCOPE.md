# Scope of the Lean proofs

This guide connects the statements in the repository to the declarations in the Lean library. The final section identifies the arguments and inputs that still need separate justification.

## Theorem-by-theorem correspondence

| Paper reference (`paper/main.tex`) | Mathematical statement | Lean module | Lean declaration(s) | Scope |
|---|---|---|---|---|
| §1–§2 definitions | `L_D(h)`, `L_D^*`, `L_D^*(n)`, `F(2, n)`, `r_n`, `ProbLaw`, `μ(P)`, `V(P)`, `q_n(P)` | `PlanarDataSelection/Basic.lean` | `Point`, `sqNorm`, `sqDist`, `innerProd`, `rConst`, `multisetLoss`, `optLoss`, `optSelectionLoss`, `lossRatio`, `F2`, `ProbLaw` | Checked |
| Eq. `(1)` (`eq:pyth`) | `L_D(h) = V(P) + ‖h - μ(P)‖²` and unique minimizer `h = μ(P)` | `PlanarDataSelection/Basic.lean` | `ProbLaw.lawLoss_eq_variance_add_sqDist`, `multisetLoss_eq_var_add_sqDist`, `optLoss_eq_multisetVar`, `multisetLoss_eq_optLoss_iff` | Checked |
| Eq. `(2)` (`eq:target`) | For `V(P) > 0`, `L_D^*(n)/L_D^* ≤ 2n/(2n-1) ↔ q_n(P) ≤ r_n V(P)` | `PlanarDataSelection/Basic.lean` | `optSelectionLoss_eq_var_add_qn`, `ratio_le_iff_qn_le` | Checked |
| Lemma 1 (`lem:cara`) | Mean-preserving support reduction to `\|supp P'\| ≤ 3` with `V(P') ≤ V(P)` and `q_n(P) ≤ q_n(P')` | `PlanarDataSelection/SupportReduction.lean` | `support_reduction`, `qn_le_of_supp_subset_mean_eq`, `exists_three_point_rep` | Checked (elementary algebraic step-by-step reduction by strong induction on `\|supp P\|`, avoiding compactness) |
| Eq. `(3)` (`eq:chain`) | Reduction chain `q_n(P) ≤ q_n(P') ≤ r_n V(P') ≤ r_n V(P)` | `PlanarDataSelection/SupportReduction.lean` | `qn_le_of_three_point_bound` | Checked |
| §3 Definition, Eqs. `(4)`–`(5)` | Grid `G_n`, `C_p`, `M_λ`, general certificates (`M_λ ⪯ r_n C_p`), exact certificates (`M_λ = r_n C_p`) | `PlanarDataSelection/Certificates.lean` | `GridPoint`, `GridDistribution`, `catCov`, `secondMomentMat`, `IsPSD3`, `Certificate`, `ExactCertificate` | Checked |
| Lemma 2 (`lem:extract`) | Existence of a certificate for `(n, p)` implies `q_n(P) ≤ r_n V(P)` | `PlanarDataSelection/Certificates.lean` | `extract_selection` | Checked |
| Lemma 3 (`lem:moments`) | First- and second-moment criterion for `M_λ = r_n C_p` | `PlanarDataSelection/Certificates.lean` | `exact_of_moments` | Checked |
| Lemma 4 (`lem:corner`) | Exact corner certificate for any `n ≥ 2` when `p_0 ≥ ((n - 1)/n)²` | `PlanarDataSelection/ExactCertificates.lean` | `cornerCertificate` | Checked |
| Lemma 5 (`lem:central`) | Exact central certificate for `n = 3` when `p_0 ≥ p_1 ≥ p_2` and `p_1 ≥ 1/6` | `PlanarDataSelection/ExactCertificates.lean` | `centralCertificate` | Checked |
| Proposition 6 (`prop:cover`) | Exact certificate exists for every `p` in the simplex for `n ∈ {2, 3}` | `PlanarDataSelection/ExactCertificates.lean` | `exists_exact_certificate_two`, `exists_exact_certificate_three`, `prop_cover` | Checked |
| Lemma 7 (`lem:triangle`), Eq. `(6)` | Small-triangle certificate for any `n ≥ 2`: `M_λ = r_n C_p - (r_n / n²) R_k`, `R_k ≽ 0`, corner recovery `R_k = 0` | `PlanarDataSelection/TriangleCertificate.lean` | `triangleRemainder`, `triangleRemainder_psd`, `triangleRemainder_corner_eq_zero`, `triangle_secondMoment_eq`, `triangleCertificate` | Checked |
| Lemma 8 (`lem:count`) | For every `n ≥ 2` and `p` in the simplex, `∃ k ∈ ℤ_{≥ 0}^3` with `∑ k_i = n - 1` and `(n - 1) k_i ≤ n² p_i` | `PlanarDataSelection/TriangleCertificate.lean` | `exists_triangle_counts` | Checked |
| Proposition 9 (`prop:all`) | Certificate exists for every `n ≥ 2` and every `p` in the simplex | `PlanarDataSelection/TriangleCertificate.lean` | `exists_certificate` | Checked |
| Proposition 10 (`prop:lower`) | Extremal multiset `D_n` (`2n - 1` copies of `(0, 0)` and one `(1, 0)`) attains ratio `2n/(2n-1)` for all `n ≥ 2`; explicit `n = 2, 3` values | `PlanarDataSelection/Extremal.lean` | `extremalMultiset`, `prop_lower`, `extremal_three_values`, `extremal_two_values` | Checked |
| Remark 1 (noncollinear `n = 3`) | Four copies of `(1, -1)` and one each of `(1, 5)` and `(-5, -1)` give `L_D^* = 10`, `L_D^*(3) = 12`, ratio `6/5` | `PlanarDataSelection/Extremal.lean` | `noncollinearSix`, `noncollinearSix_ratio` | Checked |
| Remark 2 (higher dimensions) | General `m`-label identity `M_λ = r_n C_p - (r_n / n²) R_k`, `R_k ≽ 0`, and `(d + 1)`-label floor sum `> n - d + 1/(n - 1)` | `PlanarDataSelection/Extremal.lean` | `triangle_identity_general`, `triangleRemainderGen_psd`, `floor_sum_lower_bound_general` | Checked |
| Theorem 1 (`thm:all`) | `L_D^*(n) ≤ (2n/(2n-1)) L_D^*`, equality at `D_n`, and `F(2, n) = 2n/(2n-1)` attained for all `n ≥ 2` | `PlanarDataSelection/Main.lean` | `upper_bound_all`, `isGreatest_lossRatio`, `F2_eq`, `theorem_all` | Checked |
| Theorem 2 (`thm:main`) | `L_D^*(3) ≤ (6/5) L_D^*`, equality at `D_3`, `F(2, 3) = 6/5` attained (plus independent exact-certificate proof route) | `PlanarDataSelection/Main.lean` | `theorem_main`, `upper_bound_via_exact_certificate` | Checked |
| Theorem 3 (`thm:two`) | `L_D^*(2) ≤ (4/3) L_D^*`, equality at `D_2`, `F(2, 2) = 4/3` attained (plus independent exact-certificate proof route) | `PlanarDataSelection/Main.lean` | `theorem_two`, `upper_bound_via_exact_certificate` | Checked |

## Scope boundaries (items intentionally outside Lean scope)

1. **Prior-work table in Section 1:** Known values from Hanneke, Moran, Shlimovich, and Yehudayoff (`F(1, n) = 2n/(2n-1)`, `F(d, 1) = 2`, the `d → ∞` row `(n+1)/n`, the `n → ∞` limit `1`, and the general dimension-free bounds `2n/(2n-1) ≤ F(d, n) ≤ (n+1)/n`) are background context cited from the literature and are not re-formalized here.
2. **Proof technique for Lemma 1 (`lem:cara`):** The paper obtains `P'` by minimizing `J(a)` over the compact polytope `𝒫` and picking a minimum-support minimizer. The Lean proof proves the exact same statement (`support_reduction`) constructively via strong induction on `|supp P|`, choosing an affine-dependence direction `u` with `J(u) ≤ 0` and stepping to the boundary to eliminate a positive coordinate without invoking compactness.
3. **Companion scripts and visualization:** `check_triangle.py` (finite integer sanity checker over 8,385 triples) and `docs/intuition/make_motion.py` (animation generator) remain standalone Python scripts. Their mathematical claims (every triangle certificate for `n ≥ 2`, every extremal ratio `2n/(2n-1)`, and the noncollinear six-point `n = 3` equality example) are proved universally in Lean.
