# Formalization of Beltrán, Marzo and Ortega-Cerdà, *Energy and discrepancy of rotationally invariant determinantal point processes in high dimensional spheres* (2016)

A Lean 4 / Mathlib formalization of

> C. Beltrán, J. Marzo, J. Ortega-Cerdà, *Energy and discrepancy of rotationally invariant determinantal point processes in high dimensional spheres*, J. Complexity **37** (2016), 76–109. [doi:10.1016/j.jco.2016.08.001](https://doi.org/10.1016/j.jco.2016.08.001). MR3550366.

The numbers of the results are those of the journal. The formalization was directed by one of the authors.

The harmonic ensemble is the determinantal point process in the sphere `𝕊^d` with kernel the reproducing kernel of the polynomials of degree at most `L`; it has `n = π_L` points. The paper computes its expected Riesz and logarithmic energies, and obtains upper bounds for the minimal energies of `n` points. It also studies the variance of the linear statistics, the spherical cap discrepancy and the separation of the points, and shows that, for `d ≥ 3`, the harmonic ensemble has the smallest expected 2-energy among the isotropic determinantal processes with the same number of points.

## What is proved

All the numbered results of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no result of the literature as a hypothesis**. The results that the paper quotes and uses are proved too: the existence of the process and its joint intensities, the reproducing kernels, the integral transforms of the tables, the formulas of Mehler–Heine, the bounds of Szegő, and the argument of Beck for the discrepancy. The constant of Theorem 4 and the hypotheses of Proposition 4 are corrected, see below.

| Paper | Lean (namespace `HarmonicEnsemble`) |
|---|---|
| (1), Section 1.3: dimensions, reproducing kernels of `Π_L` and `ℋ_ℓ`, `P_L(1)`; (30) | `dimPoly_eq`, `tendsto_dimPoly_div_pow`, `finrank_harmonicSpace_eq`, `tendsto_finrank_harmonicSpace`, `isReproducingKernel_polySpace_iff`, `isReproducingKernel_harmonicSpace_iff`, `eval_one_jacobiPoly_eq`, `sum_gegenbauerPoly_eq` |
| Section 1.2: existence and joint intensities of the process of a projection kernel | `IsProjectionKernel.exists_orthonormal`, `isProbabilityMeasure_dppMeasure`, `ae_injective_dppMeasure`, `lintegral_prod_card_dppMeasure` |
| Definition 2: the harmonic ensemble | `isProjectionKernel_harmonicKernel`, `hasTrace_harmonicKernel` |
| Mehler–Heine, (3) | `tendstoLocallyUniformly_jacobi`, `tendstoLocallyUniformly_jacobi_neg`, `besselJ_eq` |
| Proposition 1, Corollary 1 | `lintegral_sum_pairs_dppMeasure`, `integral_rieszEnergy_dppMeasure`, `integral_logEnergy_dppMeasure`, `hasDerivAt_integral_rieszEnergy` |
| (5), (6), (11): the continuous energies | `contEnergy_eq`, `contEnergy_eq_beta`, `contLogEnergy_eq`, `contLogEnergy_one`, `hasDerivAt_contEnergy` |
| Lemma 1, (7) | `lintegral_sphInner`, `integral_sphInner`, `surface_real_univ` |
| Lemma 2 | `lemma2` |
| Theorem 1 | `lintegral_rieszEnergy_lt_top_iff`, `integral_rieszEnergy_harmonicEnsemble`, `tendsto_constL_div` |
| Remark 2, Proposition 5, Corollary 7, Proposition 7 | `hypF_eq_sum`, `hypF_zero`, `hypF_self`; `hypRatio_mem_Ioc`, `hypRatio_succ_lt`, `hypF_mem_Icc`; `tendsto_hypF`; `tendsto_deriv_hypF_self`, `hasDerivAt_genHypergeometric_self`, `hasSum_deriv_genHypergeometric_self` |
| Proposition 6 | `tendsto_integral_jacobiPoly_sq_besselJ`, `integral_besselJ_sq_div`, `genHypergeometric_besselJ_eq`, `tendsto_integral_jacobiPoly_sq` |
| Theorem 2, Corollary 2 | `isLittleO_integral_rieszEnergy`, `minRieszEnergy_le_asymptotic` |
| Theorem 3, Corollary 3 | `integral_logEnergy_harmonicEnsemble`, `isLittleO_integral_logEnergy`, `constLog_one`, `constLog_two` |
| Theorem 4, Corollary 4 (constant corrected) | `isLittleO_integral_rieszEnergy_self`, `minRieszEnergy_self_le_asymptotic`, `constSingular_two`; `not_isLittleO_printed_two` |
| (13)–(15): isotropic kernels | `IsIsotropicCoeff.isProjectionKernel`, `IsProjectionKernel.exists_isIsotropicCoeff`, `map_dppMeasure_isometry` |
| Theorem 5, Remark 3, Lemma 3, Remark 4 | `integral_rieszEnergy_isotropic`, `integral_gegenbauerPoly_mul_div`, `integralQ_eq`, `contEnergy_two` |
| Theorem 6, Corollary 8, Remark 5 | `integral_rieszEnergy_two`, `integral_rieszEnergy_two_harmonicEnsemble`, `isLittleO_integral_rieszEnergy_two` |
| Theorem 7 | `integral_rieszEnergy_two_le`, `integral_rieszEnergy_two_harmonicEnsemble_lt` |
| (34) | `covariance_linStat_dppMeasure`, `variance_countIn_dppMeasure` |
| Proposition 2, Corollary 5 | `variance_countIn_cap_le`, `variance_countIn_cap_asymptotic`; `measure_capDiscrepancy_gt_le`, `measure_capDiscrepancy_gt_le_dimPoly` |
| Proposition 3 | `variance_linStat_le`, `variance_linStat_coord`, `sum_variance_coord` |
| Lemma 4 | `le_eval_one_sub_jacobiPoly`, `eval_one_sub_jacobiPoly_le`, `one_sub_sq_jacobiPoly_le`, `le_one_sub_sq_jacobiPoly` |
| Proposition 4, Corollary 6 (hypotheses corrected) | `integral_closePairs_le`, `integral_closePairs_le_one`, `not_integral_closePairs_le_one`, `tendsto_constSep`; `measure_sepDist_le`, `integral_closePairs_asymptotic` |

## Statements

- The definitions are in [`HarmonicEnsemble/Defs.lean`](HarmonicEnsemble/Defs.lean). The Jacobi and Gegenbauer polynomials and the digamma function are those of Tau Ceti.
- `dppMeasure K n` is the law of the random vector `(x₁, …, x_n)` with density `det(K(x_i, x_j))/n!` with respect to the normalized surface measure. `harmonicEnsemble d L` is this law for the kernel `K_L`.
- **Theorem 4.** The constant `C_{d,d}` printed in (12) is not correct: the factor `ω_{d-1}/ω_d` multiplies all the terms (NOTEBOOK 1).
- **Proposition 4 and Corollary 6.** The condition on `t` of the paper is replaced: the inequality holds for all `t` if `d ≥ 2`, and with one more factor if `d = 1` (NOTEBOOK 3).
- **Corollary 2** is proved for `0 < s < d`; the paper has `d - 1 < s < d`.
- In (34) and Proposition 3 the functions are real, as in the proofs of the paper. Formula (24) is stated for each pair `k ≤ j`; the double sum follows by expanding `|K|²`.
- **Not formalized:** the asymptotic formula (2) with its phase (only what the paper uses of it), the bounds (9), (10) and the other results quoted for context, Table 1, the figures, and Conjecture 1, which is open.

## Repository

| Path | Content |
|---|---|
| `HarmonicEnsemble/` | the formalization; `HarmonicEnsemble/Sphere/` comes from the formalization of MR2726443 ([`VENDORED.md`](VENDORED.md)) |
| `HarmonicEnsembleChallenge.lean`, `HarmonicEnsembleSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | proof documents, one for each group of files, and the report of the quality pass (`QUALITY_PASS.md`) |
| `reviews/` | independent reviews |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build HarmonicEnsemble`: no `sorry`, no warning with the Mathlib standard linter set. `#lint`: 0 errors in 757 declarations.
- The 88 main theorems use only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the 88 theorems ([`comparator/last_run.log`](comparator/last_run.log)): their statements are those of [`HarmonicEnsembleChallenge.lean`](HarmonicEnsembleChallenge.lean), which imports only Mathlib, and the kernel accepts the proofs.
- The definitions, the statements and the proof documents were reviewed by three independent agents before the implementation, and the final statements and texts by a fourth one ([`reviews/`](reviews)).

## Building

Lean `v4.37.0-rc2`; Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) come through AnalysisToolkit `v0.3.0`, a private library of the same author: without access to it the project cannot be built as it is, but `HarmonicEnsembleChallenge.lean` needs only Mathlib.

```sh
lake exe cache get
lake build HarmonicEnsemble
```
