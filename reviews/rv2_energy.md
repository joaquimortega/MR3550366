# Referee rv2: Defs (part), Special/{Gamma, JacobiIntegral, ContinuousEnergy, HypergeometricLimit, MehlerHeine, BesselLimit}, Energy/*
Checked against the PDF (Theorem 4 and (12) read on the page image, p. 85) and the TeX. Numerics: `scratch/rv2/{a,b,c}.py` (mpmath, own quadrature of the
defining integrals). Lean: `scratch/rv2/{t,u}.lean` (elaborated signatures with all coercions and numeral types; library names).

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| Defs (definitions used here) | OK | - |
| Special/Gamma | true; F3 (hypothesis too strong) | OK, simpler with F5 |
| Special/JacobiIntegral | true | F1 (major), F4 |
| Special/ContinuousEnergy | OK | OK |
| Special/HypergeometricLimit | true; F6 (unused hypotheses) | F3 (major) |
| Special/MehlerHeine | true | F2 (major), F7 |
| Special/BesselLimit | true; F6 | OK |
| Energy/Harmonic | OK | OK |
| Energy/Asymptotic | true; F6 | F8 |
| Energy/Logarithmic | OK | OK |
| Energy/Singular | OK, correction of (12) confirmed | F8 |

**No false or vacuous statement. No blocker.** Three majors, all about the written proofs (F1, F2, F3); only F3 changes a statement.

## The claims of the coordinator
**(12), Theorem 4, Corollary 4: the printed constant is wrong, the corrected one is right.** By hand: `E_s = n² V_s (1-U)`, `U = d/(2L+d) F_L G_L`, `U(d) = 1`, `V_s (s-d) → -κ`, `κ = ω_{d-1}/ω_d`; so
`E_d = κ n² U'(d) = κ n² (F_L'(d) + ψ(d/2+L) - ψ(d/2) + 1/(d+2L) - 1/d)`: `κ` multiplies everything. With `log L = (1/d) log n - (1/d) log(2/d!) + o(1)` and Proposition 7:
`C_dd = κ (½(ψ(d+1)-ψ(d/2+1)) - ψ(d/2) - 1/d - (1/d) log(2/d!))`. The paper has the right formula `(ω_{d-1}/ω_d) π_L² U'(d)` and loses `κ` in the last display of the proof.
Numerically (`E_d/n² - (κ/d) log n`; the exact formula at `L=800`; it was compared with direct quadrature of `∬ρ₂|x-y|^{-d}` for `d=1,2,3,5`, `L=0,1,2,4`, and the row `L=12` is direct quadrature):

| d | quadrature L=12 | L=800 | corrected | printed |
|---|---|---|---|---|
| 1 | 0.146901 | 0.147540 | 0.147540 | 0.331844 |
| 2 | 0.162622 | 0.163608 | 0.163608 = γ/2-1/8 | 0.202216 = γ-3/8 |
| 3 | 0.172062 | 0.173708 | 0.173709 | 0.172394 |
| 4 | 0.177514 | 0.180081 | 0.180082 | 0.167192 |
| 5 | 0.180647 | 0.184358 | 0.184359 | 0.171617 |

For the NOTEBOOK: for `d = 1, 2` the printed constant is larger, so the printed Corollary 4 is a true but weaker bound there; for `d = 3, 4, 5` it is smaller than the correct one, so the printed Corollary 4 does not follow from this proof.
The remark of the paper "a larger energy than in [2]" stays true (0.1636 > γ/4 = 0.1443).

**Corollary 2 for all `0<s<d`: correct.** `ℰ(n)/(n(n-1))` is nondecreasing (average over the removed point), `(1-1/n)/(1-1/m) ≤ 1` for `n ≤ m` and `m/n → 1`; no condition `s>d-1` is used. Consistent with known minima: `d=1` (roots of unity,
constant `2ζ(s)/(2π)^s`): -1.0036, -1.1652, -3.6073 ≤ `-C_{s,1}` = -0.9675, -1.0639, -3.4982 at `s=.1,.5,.9`; `d=2` (conjectured constant) at `s=.2,.5,1,1.5` too.

**Theorem 1 for `-2<s<d`: correct**, and `-2` is sharp for the Lean statement: at `s=-2`, `Γ(1+s/2)=Γ(0)=0` in Lean, the second term becomes 0, and the formula is false (`d=2,L=2`: the missing term is `0.074 n²`). In the proof, `s>-2` is what makes
`(-s/2-L)_k ≠ 0` for `k ≤ L`. Verified at `s=-1.9,-1,-.5,0,.4,d/2,…`, `d=1,2,3,5`, `L=0,1,2,4`.

Other claimed errors, confirmed: `(-1)^L` missing in (3); minus sign missing in the proof of Theorem 2; `B(0)` for `E_L(0)`; `πk^{d+1}` for `πk^d` and `-1/2` missing in the proof of Proposition 7; `L ≥ 1` needed in "finite iff `s<d+2`"; exponent `2λ+1-s` in `A(c,L)`.

## Findings
**F1 (major, D_integrals, `eval_jacobi_eq_sum`).** The document says that Tau Ceti `Jacobi/Basic` has an expansion in powers of `(X-1)/2`. It has not: `jacobi_def` and `eval_one_add_two_mul_jacobi` are sums of `u^i (1+u)^{n-i}`. Lemma 2 and (3) depend on this expansion.
Fix: replace the sentence by: Taylor at `1` as in `Polynomial.eval_one_add_gegenbauer`, with `Polynomial.iterate_derivative_jacobi` (in `Jacobi/Derivative`, compiled; add the import) and `eval_one_jacobi`:
`P_n^{(k)}(1)/k! = 2^{-k} (n+α+β+1)_k (α+k+1)_{n-k} / (k!(n-k)!)`, and `(α+1)_n = (α+1)_k (α+k+1)_{n-k}`, `(-n)_k = (-1)^k n!/(n-k)!`. The first form holds for all `α`.

**F2 (major, E_limits, `tendstoLocallyUniformly_jacobi`).** The proof uses the expansion at `cos(z/n)` with complex `z` (`aeval`), but `eval_jacobi_eq_sum` is only for real `t`. Fix: add to `JacobiIntegral` the polynomial identity (same right side with `C _ * (C (1/2) * (1 - X))^k`),
and get `eval_jacobi_eq_sum` from it by `eval`; `MehlerHeine` uses it by `aeval`. (Or write in the document: `Polynomial.funext` from the real version, then `aeval`.)

**F3 (major, `Gamma_add_natCast`; E_limits, summability).** `|A_k| ≤ C k^{-2-s}` and `|u_k| ≤ C k^{-d-2}` "by `tendsto_Gamma_div`" need `(x)_k = Γ(x+k)/Γ(x)` at `x = -s/2` and `x = -d/2`, but the lemma has `0 < x`. Fix: change the hypothesis `(hx : 0 < x)` to `(hx : ∀ m : ℕ, x ≠ -(m : ℝ))`
(same induction; true, and false at the poles), and say in the document that for `s/2 ∈ ℕ` (`d` even) the series is finite. Another way without this: `Complex.hasSum_coeff_regularizedGaussHGFunSeries_one`, or `|(-s/2)_k| ≤ C (k-1)!` and `((d-s)/2)_k/(d/2+1)_k ≤ C k^{-1-s/2}` (positive arguments).

**F4 (minor, `integral_one_sub_rpow_mul_jacobi`).** True for all real `α` (checked at `α=-1.5,-2,-3`), but the third way of the document (Rodrigues) does not give it: `exists_continuousOn_iteratedDeriv_jacobiWeight` needs `-1<α`. The uses (Lemma 2, Remark 3) have `α = d/2` or `d/2-1`.
Fix: add `(hα : -1 < α)` to this theorem and to `integral_one_sub_rpow_mul_jacobi_mul_jacobi`; or keep the generality and leave only the argument "both sides are polynomials in `α`", with the first form of F1.

**F5 (minor, `psi`).** `TauCeti.Analysis.SpecialFunctions.Gamma.Real` (compiled) has `Real.digamma := logDeriv Real.Gamma`, and `psi x = Real.digamma x` is `rfl` after `Real.digamma_def` (checked). It proves `digamma_one`, `digamma_one_half`, `digamma_apply_add_one`, `digamma_apply_add_nat`,
`abs_digamma_sub_log_le` (`|ψ(x)-log x| ≤ 1/x`), `tendsto_digamma_sub_log_atTop`. Fix: use `Real.digamma` in place of `psi`, or import this file in `Gamma.lean` and add `psi_eq_digamma`; delete the detour by `Complex.digamma` in D. `psi_eq_re_digamma` is then not needed.

**F6 (minor, unused hypotheses).** `hs : 0 < s` in `minRieszEnergy_le_integral`, `minRieszEnergy_mono`, `minRieszEnergy_mul_le` (the energy is `≥ 0` for every `s`): remove. `hL : 1 ≤ L` in `hypRatio_mem_Ioc` and `hypF_mem_Icc` (true for `L=0`): remove.
`hd : 1 ≤ d` follows from `0<s` and `s≤d` or `s<d` in `hypRatio_mem_Ioc`, `hypRatio_succ_lt`, `hypF_mem_Icc`, `tendsto_hypF`, all of `BesselLimit`, `isLittleO_integral_rieszEnergy`, `minRieszEnergy_le_asymptotic`: remove. In
`hasDerivAt_hypF_self`, `hasDerivAt_hypF_zero`, `hasDerivAt_genHypergeometric_self`, `hasSum_deriv_…`, `tendsto_deriv_hypF_self` the statement is also true for `d=0` (both sides 0); `hd` can stay if it makes the proof shorter.

**F7 (minor, E_limits, uniform convergence).** `tendstoUniformlyOn_tsum_of_…` is about partial sums of one fixed series; here the terms depend on `n`. Fix: `tendsto_tsum_of_dominated_convergence` with values in `C(closedBall 0 R, ℂ)`, or pointwise convergence and local boundedness with Tau Ceti `HolomorphicFunctions/Montel` (compiled).

**F8 (minor, G_energy, Corollaries 2 and 4).** "`r n := max(0, …)` or the difference itself": the difference `ℰ(n) - (V n² - C n^{1+s/d})` is **not** `o(n^{1+s/d})` (`d=1, s=.5`: it is `∼ -0.101 n^{1.5}`). Fix: write only `r n := max 0 (ℰ(n) - …)`; this also covers `n = 0, 1`, where `m(m-1)` can be 0. `m/n → 1`: use `tendsto_dimPoly_div` with `t = 1`.

**F9 (minor, names in the documents).** `jacobi_eval_neg` does not exist: `Polynomial.jacobi_comp_neg_X`. `ascPochhammer_eval_neg_coe_nat_of_lt` is deprecated: `ascPochhammer_eval_neg_natCast_of_lt`. `hasSum_besselJ` is `Complex.hasSum_besselJ`. The `INDEX.md` of AnalysisToolkit has nothing on `Γ`: delete that reference
("Stirling, `Gamma_div`").

**F10 (minor, place of `tendsto_constL_div`).** It is in `Energy/Harmonic`, but `BesselLimit` needs it and cannot import it; the document proves it twice. Fix: move it to `Special/Gamma.lean` (`constL` is in `Defs`).

**F11 (minor, G_energy, Theorem 4).** The identity for `U` does not need `dimPoly_eq`: `n²` is a common factor, and the rest is (5), `P_L(1) = Γ(L+d/2+1)/(L! Γ(d/2+1))` and `Γ(d/2+1)Γ(L+d/2)/(Γ(d/2)Γ(L+d/2+1)) = d/(2L+d)`. Remove "verify … with `dimPoly_eq`".

**F12 (optional, coverage).** The paper states the case `d=1` after Corollary 3: `constLog 1 = 1 - γ` and `contLogEnergy 1 = 0`. Both are one line from the present statements.

## Library lemmas
All exist and are compiled, except the names of F9. `List.terminatingSum_saalschutz n a b c d (c+d = a+b+1-n) ((c)_n ≠ 0) ((d)_n ≠ 0) : terminatingSum [-n,a,b] [c,d] n = (c-a)_n (c-b)_n/((c)_n (c-a-b)_n)`: with `a=n+α+β+1`, `b=ρ+1`, `c=α+1`, `d=ρ+β+2` it is the formula of the document.
`Complex.ordinaryHypergeometric_one` (`c ≠ -k`, `0 < Re(c-a-b)`): enough, by `ofReal`. `Polynomial.integral_jacobiWeight` (`-1<a`, `-1<b`, set `Ioo (-1) 1`, `ProbabilityTheory.beta`): as used. `Complex.besselJ` is in Mathlib, `besselJEntire`, `differentiable_besselJEntire` in Tau Ceti `Bessel/J/Basic`;
`besselEntire ν z = 2^ν besselJEntire ν (z²)` ✓. `Real.Gamma_mul_Gamma_add_half` has no hypothesis, so (22) for all real `x` ✓. `Complex.digamma_{one,one_half,apply_add_nat,nat_add_one}`, `Real.one_half_lt_eulerMascheroniConstant`, `HasDerivAt.real_of_complex` ✓. `GautschiKershaw` is not compiled ✓.

## What was verified
641 comparisons without a failure (`a.py`, 50 s): the expansion at `t=1`; the two integrals with non-integer and `≤-1` parameters; Lemma 2, Theorem 1, (5), (6), (11), `V_log`, Theorem 3, `E_d`, `F_L'(0)`, `F_L'(d)`, for `d=1,2,3,5`, `L=0,1,2,4`. `b.py`: Theorem 2 with (8), Theorem 4, Corollary 3 (with `d=1`: `1-γ`, `d=2`), Proposition 5, Corollary 7, Gauss,
Proposition 6 (the three equalities), Proposition 7, Mehler–Heine at both ends (complex `z`, `α=-1/2`, `β=-2.3`).
By hand: the residue at `s=d`, the algebra of Lemma 2, the ratio in Proposition 5, the logarithmic derivative in Theorem 3, the constant `n` at `s=0`, the domination in Propositions 6 and 7, the exponent `(d-s)/2 > -1` in Theorem 1.
Lean conventions: all divisions, exponents and logarithms are real (`1/d`, `2/d!`, `1/4`, `3/8`); the only natural subtractions are `sphereArea (d - 1)` and `harmonic (L + d - 1)`, correct for `d ≥ 1`; `0^s` on the diagonal is on a null set; for `s ≥ d` both sides of `integral_inv_dist_rpow` and of
`integral_jacobiPoly_sq_div_dist` are 0; `minRieszEnergy` at `n=0,1` is 0; `d=1` (weight `(1-t²)^{-1/2}`) and `L=0` are correct everywhere.
