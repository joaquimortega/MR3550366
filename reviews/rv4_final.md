# Referee rv4: final review (statements, texts, corrected paper, privacy)

State reviewed: commit `ae56f6f` plus the untracked `formalization.yaml` and `comparator/last_run.log`. Paper: the printed PDF, all pages read. I formed my opinion before reading rv1–rv3.

## Verdict
**The statements can be published: no false, vacuous or silently weaker statement among the 84.** The errors attributed to the paper are all in the printed PDF, and the corrections are right.
There is no blocker. One major finding: the README points to the wrong theorems for formula (1), and the comparator does not cover it (R1). The rest is minor.
Section D has two decisions for the author; they are cheap now, because the repository has no remote yet.

## A. Findings on the statements and the correspondence table

**R1 (major; README, row "(1), Section 1.3"; `comparator/config.json`).** Formula (1), `π_L = (2L+d)/d · binom(d+L-1, L) = 2/Γ(d+1) L^d + o(L^d)`, is a numbered formula, and the row "(1)" names no theorem that states it
(`finrank_harmonicSpace_eq` and `tendsto_finrank_harmonicSpace` are about `h_ℓ`). In the challenge file `dimPoly` is only a `finrank`, and `P_L(1)` stays as `(jacobiPoly d L).eval 1` where the paper has `binom(L+d/2, L)`; a reader of that file cannot see that these are the numbers of the paper.
The theorems exist and are proved: `dimPoly_eq`, `tendsto_dimPoly_div_pow` (`Sphere/Dimension.lean`), `eval_one_jacobiPoly_eq` (`Kernel/Reproducing.lean`).
*Fix.* Add the three names to `config.json` and `challenge.json` and regenerate the challenge file (then "84" becomes "87" in README, yaml and log). README, the row becomes:
> | (1), Section 1.3: dimensions, reproducing kernels of `Π_L` and `ℋ_ℓ`, `P_L(1)`; (30) | `dimPoly_eq`, `tendsto_dimPoly_div_pow`, `finrank_harmonicSpace_eq`, `tendsto_finrank_harmonicSpace`, `isReproducingKernel_polySpace_iff`, `isReproducingKernel_harmonicSpace_iff`, `eval_one_jacobiPoly_eq`, `sum_gegenbauerPoly_eq` |

If the challenge file is not regenerated, correct at least the README row.

**R2 (minor; README, row "Mehler–Heine, (3)").** The limit is the project's `besselEntire`, a series; its relation with `J_ν` is the theorem `besselJ_eq` (`Special/MehlerHeine.lean`), which is neither in the table nor in the challenge file. *Fix*: add `besselJ_eq` to the row, and to the config if R1 is done.

**R3 (minor; README, row "(5), (6), (11)").** `contLogEnergy_one` is the only one of the 84 theorems that the README does not mention. *Fix*: add `contLogEnergy_one` (`V_log(𝕊¹) = 0`, p. 85) to that row.

**R4 (minor; README, "Statements").** Two small differences are not declared: `φ` is real in (34) and Proposition 3 (the paper defines linear statistics for `φ : 𝕊^d → ℂ`, p. 80, but its proof also takes `φ` real, p. 106); and (24) is stated for each pair `k ≤ j`, not as the double sum. *Fix*: add the item
> - In (34) and Proposition 3 the functions are real, as in the proofs of the paper. Formula (24) is stated for each pair `k ≤ j`; the double sum follows by expanding `|K|²`.

## B. Findings on README, NOTEBOOK and yaml

**R5 (minor; README, second paragraph).** The optimality is for `d ≥ 3` only. *Fix*: "… and shows that, for `d ≥ 3`, the harmonic ensemble has the smallest expected 2-energy among the isotropic determinantal processes with the same number of points." In `yaml_head.txt`: "and the optimality of the harmonic ensemble for the 2-energy if d >= 3 (Theorems 5-7)".

**R6 (minor, before the push; README).** Not true yet: `blueprint/QUALITY_PASS.md` does not exist; `comparator/last_run.log` is linked but not tracked; `@@LINT@@` (README) and `@@WALL@@` (yaml) are not filled. The log is from before the quality merges: repeat the comparator run after them.

**R7 (minor; NOTEBOOK, "Not formalized").** "Table 1 (except the column of the harmonic ensemble, which is Propositions 2 and 3)" says too much: that column also has the expectation `L^d`, which is in neither proposition, and Proposition 2 is only an upper bound. *Fix*:
> Table 1 (for the harmonic ensemble the two rows of the variance correspond to Propositions 2 and 3, the first one only as an upper bound; the expectation is `integral_linStat_dppMeasure`)

**R8 (minor; NOTEBOOK 2 and corrected paper p. 34).** One more gap in the same proof (p. 105): `A_{d,L} = … L^{d/2} + o(L^{d/2})` is multiplied by `log α_L`, so it does not give the remainder `O(α_L^{d-1})`; one needs `O(L^{d/2-1})`, which is true. rv3 noted it, but it did not reach the NOTEBOOK. *Fix*, add to entry 2:
> The error in `A_{d,L}` must be `O(L^{d/2-1})` and not only `o(L^{d/2})`, because it is multiplied by `log α_L`.

In the corrected paper replace `L^{d/2}+o(L^{d/2})` by `L^{d/2}+O(L^{d/2-1})`.

**R9 (minor; NOTEBOOK 8).** Two misprints are missing. Proof of Proposition 2 (p. 105): `x cot x ≤ 1` is used for `x = η/(2L)` up to `θ_L/2 < π/2`, so "`[0, π/4]`" should be "`[0, π/2]`". Proof of Proposition 3 (p. 106): "`i ∈ {1, …, d}`" should be "`{1, …, d+1}`". *Fix*: add both to entry 8 and to the corrected paper.

**R10 (minor; NOTEBOOK, wording).**
- Entry 1: "for `d = 3, 4, 5` it is smaller" is true; it is also smaller for `d = 6` and larger again for `d = 7`. Say "for `d = 3, 4, 5, 6`".
- Entry 3: "has no sense when `L → ∞`" → "makes no sense when `L → ∞`, because the interval shrinks to a point". "For `L = 1` also the proposition is false: for `L = 1`, `t = 2` (…)" → "For `L = 1` the proposition itself is false: for `t = 2` (…)". "we do not know a counterexample" → "we know of no counterexample".
- Entry 8: "`min sep_dist` is `max sep_dist`, two times" → "`min sep_dist` should be `max sep_dist`, twice". "in Claim 4 the factor `Q_{0,0}` does not multiply `R`" → "in Claim 4 the factor `Q_{0,0}` should not multiply `R`". In the list, "A is B" is ambiguous; begin the entry with "In each case the printed text comes first and the correct one second."
- Page numbers would help the reader; they are in section E.

**R11 (minor; `yaml_tail.txt`, divergences).** "with a counterexample to the printed statement for d = 1" → "with a counterexample to the printed statement for d = 1, L = 1, t = 2".

## C. Findings on the corrected paper
Every change is mathematically right and agrees with the NOTEBOOK, except for the detail in R12. No error of the NOTEBOOK is left uncorrected. The optional extensions (Theorem 1 for `-2 < s`, Corollary 2 for `0 < s < d`, Theorem 5 for all `s < d`) are not in the corrected paper; this is acceptable, they are not errors.

**R12 (minor; p. 35, red text after the display).** The bound for the inner integral is not exactly right. Near `θ = π` the error term of (2) is `O(1)/(L sin θ)`, and its integral up to `π - c/L` is of order `L^{-2} log L`, which is not `O(L^{-2} max{…}^{-2})`. The conclusion `O(α_L^{d-1})` is still true, since `L^{-2} log L · α_L^d = O(α_L^{d-1})`. *Fix* in `make_fixed.py`:
> `contribute $O(L^{-2}\max\{\frac{\alpha_L-\eta}{L},\frac{c}{L}\}^{-2}+L^{-2}\log L)$ to the inner integral`

**R13 (minor; p. 21, not marked).** The printed text has "(2)" twice where the Mehler–Heine formulas (3) are meant (p. 93). The corrected paper has "(3)", but not in red and not in `CHANGES.md`, because the TeX already had the right reference. So `base.tex` is not exactly the printed text. *Fix*: mark both in red and add a row "8 | Proof of Proposition 6: reference | (2) | (3)", twice.

**R14 (minor; `CHANGES.md`, last sentence; local file).** It is false in two points: the running head does not say that this is a corrected version (the "Date" line of page 1 does), and the misprints are entry 8, not 9. *Fix*: "The date line on the first page also says that this is a corrected version. The misprints are entry 8 of the notebook."

**The note at the beginning** is true, but it does not say who made the corrections (see D2), and its link works only after the repository is public.

## D. Privacy and local material
Good: the original PDF, its TeX, the red version, `CHANGES.md`, `scratch/` and `STATE.md` are not tracked and never were (`git log --all --name-only`). No tracked text file has a private e-mail address, a user name or a home directory; `noreply@anthropic.com` appears in the guides and in `merge_impl.sh`. `last_run.log` has no local paths.

**D1 (decision of the author).** (a) All 26 commits have the personal address (address removed) as author and committer. The local clones of MR2726443, MR2418285 and MR4348905 have the same address, so it may be intended. If not, rewrite the history before the first push. (b) `fixed/harmonic_ensemble_fixed.pdf` ends with the institutional e-mail addresses of the three authors. They are also on the first page of the journal version. To remove them, delete the three `\email{…}` in `base.tex`; the older versions of the PDF stay in the history.

**D2 (decision of the author; fairness).** The corrected paper carries the names of the three authors, while README and yaml say that one of them directed the work. I found nothing that says whether C. Beltrán and J. Marzo have seen or approved it. If they have not, the note should say so:
> This corrected version (2026) was prepared by J. Ortega-Cerdà. It incorporates the corrections found while formalizing the paper in Lean, which are explained in `NOTEBOOK.md` of `github.com/joaquimortega/MR3550366`. The published version is J. Complexity 37 (2016), 76–109.

**D3 (minor, optional).** Absolute local paths (`/data/lean/…`) are in `blueprint/GUIDE_impl.md`, `GUIDE_quality.md`, `GUIDE_review.md` and `scripts/setup_packages.sh`. They reveal nothing personal, but they are of no use to a reader.

## E. What was checked
**Statements.** All 84, with their definitions, against the page images: Definitions 1, 2; Theorems 1–7; Propositions 1–7; Corollaries 1–8; Lemmas 1–4; Remarks 2–5; (1), (3), (5)–(8), (11)–(15), (19), (20), (24), (26), (30), (34). Remark 1 and Conjecture 1 have no theorem, which is right.
Junk values looked at: divergent integrals (Corollary 1, both sides 0, with the `lintegral` version beside it), coincident points, `n = 0, 1`, `L = 0`, `d = 1` (`0^0`, `d - 1 = 0`), infimum and supremum in `minRieszEnergy`, `sepDist`, `capDiscrepancy`, zero denominators in `hypF` and (24), non-measurable events (outer measure, so the bound is stronger). None makes a statement trivial.
Declared differences, all correct: `C_{d,d}`, Proposition 4 and Corollary 6, Corollary 2 for `0 < s < d`, Theorem 5 for all `s < d`, `L ≥ 1` in Theorem 1, the hypothesis in Corollary 1.

**Errors attributed to the paper**, each found on the printed page:
| Entry | Page | | Entry | Page |
|---|---|---|---|---|
| 1, constant (12); `γ - 3/8`; the lost factor | 85; 86; 98 | | 8, Prop. 6: "(2)" twice, exponent in `A(c,L)`, `t = -cos θ` | 93 |
| 2, equality; primitive without the 2 | 105 | | 8, Theorem 3: `B(0)`, "For `k ≥`" | 95 |
| 3, Prop. 4, Cor. 6; Lemma 4 | 89; 107 | | 8, Prop. 7: `k^d`, `k^{d+1}`, `-1/2` | 97 |
| 4, Theorem 1 | 82 | | 8, (27); `Q_{1,1}`, Claim 2; Claims 3, 4 | 99; 100; 101 |
| 5, Corollary 1 | 78 | | 8, `F(a) ≥ F(b)` | 102 |
| 6, second formula of (3) | 80 | | 8, region III | 105 |
| 7, sign in Theorem 2 | 94 | | 8, signs of the traces | 106, 107 |
| 8, `min sep_dist`, twice | 81 | | 9, (24) | 98 |

Entry 5, "not for all projection kernels", is true: take two orthonormal functions with `|φ|² ~ r^{-d} log^{-2}(1/r)` in two disjoint cones at the same point.

**Numerics** (`scratch/rv4/n1.py`, `n2.py`, own quadrature):
- `C_{d,d}`, corrected / printed: `d = 1`: 0.14754 / 0.33184; `2`: 0.16361 / 0.20222; `3`: 0.17371 / 0.17239; `4`: 0.18008 / 0.16719; `5`: 0.18436 / 0.17162; `6`: 0.18741 / 0.18063; `7`: 0.18969 / 0.19206. Quadrature of `𝔼E_d` at `L = 24`: 0.16334 (`d = 2`), 0.17325 (`d = 3`), which supports the corrected values.
- Theorem 2 with (8) (`L` up to 40), Theorem 3, Remark 5 against (8) for `s = 2`, (24), Lemma 3, the identity for `R` in Claim 4, `sum_variance_coord`, the sign in (3): all agree.
- Proposition 4, `d = 1`: the quotient is `1.178 = 3π/8` at `L = 1`, `t = 2`; below 1 on the grid `t ∈ (0, 2]` for `L = 2, 3, 4, 8, 10, 50`. For `d = 2`, `L = 1, 2, 5, 12`: below 1.
- Proposition 2, `d = 1`: the variance grows like `π^{-2} log L`, half of the bound, as the NOTEBOOK says.

**Corrected paper.** All pages with changes were looked at in the red version, and `CHANGES.md` was read row by row.
**README and NOTEBOOK.** Every Lean name exists in the sources; the table was compared with the config.

**Not checked.** The proofs. No Lean was run: "no warning", `#lint` and the line and file counts are not confirmed; the comparator log was read, not repeated. The claims about how the work was done (models, agents, time). Results that the paper quotes from other papers: (9), (10), the values of [2], [7], [10], Table 1 for the other processes. Proposition 4 for `d ≥ 3` numerically (my script failed at `d = 3`; rv3 reports it for `d ≤ 6`). `blueprint/` was only searched for private data.

## After the review (coordinator)
R1–R14 are applied; the list of main theorems has 88 names, and the comparator was run again after the last change of the Lean files. D1: the commits have the no-reply address of GitHub; the institutional addresses in the PDF, which are also in the journal, stay. D2: the note says that the corrections come from the formalization directed by J. Ortega-Cerdà and cites the published version; whether the coauthors have seen the corrected text is a question for the author. D3: the guides have relative paths.
