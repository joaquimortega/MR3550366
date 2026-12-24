# Notebook: corrections, clarifications and simplifications

Paper: C. Beltrán, J. Marzo, J. Ortega-Cerdà, *Energy and discrepancy of rotationally invariant determinantal point processes in high dimensional spheres*, J. Complexity 37 (2016) 76–109.
The numbers of the results are those of the journal. The main results are correct, with two exceptions: the constant of Theorem 4 (entry 1), and Proposition 4 and Corollary 6, whose hypotheses must be changed (entry 3).

## Corrections

**1. The constant `C_{d,d}` of Theorem 4 and Corollary 4, formula (12).** The factor `ω_{d-1}/ω_d` multiplies all the terms, and not only the first one:

`C_{d,d} = (ω_{d-1}/ω_d) ( ½(ψ₀(d+1) - ψ₀(d/2+1)) - ψ₀(d/2) - 1/d - (1/d) log(2/d!) )`.

In the proof, `lim_{s→d} 𝔼 E_s = (ω_{d-1}/ω_d) π_L² U'(d)`, and the factor is lost in the last display. For `d = 2` the constant is `γ/2 - 1/8 = 0.1636…`, and not `γ - 3/8 = 0.2022…`; it is still larger than `γ/4 = 0.1443…`, so the comparison with the spherical ensemble after the theorem does not change. For `d = 1, 2` the printed constant is larger than the correct one, and the printed Corollary 4 is true but weaker; for `d = 3, 4, 5, 6` it is smaller, and the printed Corollary 4 does not follow from this proof. Formalized: `isLittleO_integral_rieszEnergy_self`, `constSingular_two`; `not_isLittleO_printed_two` says that the printed constant is not correct for `d = 2`.

**2. The constant of Proposition 2.** The statement is correct, but the proof loses a factor 2. By (2), `P_L(cos θ)² sin^{d-1}θ` is `2^{d-1} cos²(…)/(πL sin²(θ/2))` plus an error. The paper bounds `cos²` by 1, and `∫ dθ/sin²(θ/2) = -2 cot(θ/2)`, so this gives twice the constant that is printed. It is not sharp: for `d = 1` the variance is about one half of the bound, in numerical tests. The constant is recovered with the mean value `1/2` of `cos²`. The error in `A_{d,L}` must be `O(L^{d/2-1})` and not only `o(L^{d/2})`, because it is multiplied by `log α_L`. Also: the equality after "By rotation invariance" is an inequality, because a point `x` of the cap at distance `η` from the pole is at distance at least `θ_L - η` from the complement, and not all the points at that distance are outside the cap. Formalized, uniformly in the radius: `variance_countIn_cap_le`; the mean value is `integral_jacobiU_sq_div_sin_sq_le`.

**3. The hypotheses of Proposition 4, Corollary 6 and Lemma 4.** Proposition 4 assumes `t ≤ (d+6)/((2L+d)L)`, which is of order `L^{-2}`. Corollary 6 uses it with `t` of order `n^{-(2d+2)/(d²+2d)}`, that is `L^{-2+2/(d+2)}`, which is outside this range. The proof applies Lemma 4 with `s = t²/2`, so the condition that it needs is `t²/2 ≤ (d+6)/((2L+d)L)`, and this is enough for Corollary 6. The condition `α ∈ (0, (d+6)/((2L+d)L))` in Corollary 6 makes no sense when `L → ∞`, because the interval shrinks to a point. In fact Lemma 4 holds for `0 ≤ s ≤ 2`, because `|P_L'| ≤ P_L'(1)` on `[-1, 1]`. So Proposition 4 holds for all `t ≥ 0` if `d ≥ 2`, and Corollary 6 for all `α > 0`.
For `d = 1` the inequality `(2s - s²)^{d/2-1} ≤ (2s)^{d/2-1}`, used in the proof, is false, and the proof fails. For `L = 1` the proposition itself is false: for `t = 2` (allowed by the condition, `2 ≤ 7/3`) all the pairs are counted, `G = 3`, and the bound is `8/π = 2.54…`. For `L ≥ 2` we know of no counterexample: in the numerical tests (`L = 2, 3, 4, 8, 10, 50`) the inequality holds. It holds for all `L` with the factor `(1 - t²/4)^{-1/2}`, which is enough for Corollary 6. Formalized: `integral_closePairs_le`, `integral_closePairs_le_one`, `not_integral_closePairs_le_one`, `integral_closePairs_asymptotic`, `le_eval_one_sub_jacobiPoly`.

**4. Theorem 1, finiteness.** "Finite if and only if `s < d + 2`" needs `L ≥ 1`. For `L = 0` there is only one point and the energy is `0`.

**5. Corollary 1, `𝔼 E₀ = g'(0)`.** One needs `g(s) < ∞` for some `s > 0`. This holds if `K` is bounded, but not for all projection kernels. Formalized: `hasDerivAt_integral_rieszEnergy`.

**6. Formula (3).** The factor `(-1)^L` is missing in the second formula of Mehler–Heine. Only the square is used. Formalized: `tendstoLocallyUniformly_jacobi_neg`.

**7. Proof of Theorem 2.** A sign is missing in the display of `𝔼 E_s - π_L² V_s`: the right-hand side is negative.

**8. Misprints.** In each case the printed text comes first and the correct one second. Section 1.5: `min sep_dist` should be `max sep_dist`, twice. Proof of Proposition 6: "(2)" is "(3)", twice; in `A(c, L)` the exponent of `x` is `2λ+1-s`; the change of variables is `t = cos θ`. Proof of Theorem 3: `B(0)` is `E_L(0)`; "For `k ≥`" is "For `k ≥ 1`". Proof of Proposition 7: the product of the Gamma functions is of order `k^{d+1}` and the series is `∑ k^{-d-2}`; the factor `-1/2` is missing in the last limit. Formula (27) holds for `a, b > -1` and not only for `a, b > 0`; it is used with `a = d/2 - 2`, which is `-1/2` for `d = 3`. Proof of Lemma 3: in `Q_{1,1}` the Beta function is `B(d/2, d/2+1)`; in Claims 2 and 3 `Q_{k-1,j}`, `Q_{k-2,j}` and `Q_{k,1}` are `Q_{k-1,1}`, `Q_{k-2,1}` and `Q_{k,j}`; in Claim 4 the factor `Q_{0,0}` should not multiply `R`. Proof of Theorem 7: `𝔼_a < 𝔼_b` is equivalent to `F(a) > F(b)`, not `≥`. Proof of Proposition 2: the region III should be `θ < c/L`, and the interval `[0, π/4]` should be `[0, π/2]`. Proof of Proposition 3: `i ∈ {1, …, d}` should be `i ∈ {1, …, d+1}`; the variance is `tr T_{ψ²} - tr T_ψ²`; the signs are reversed.

**9. Remark 3, formula (24).** For even `s` and `k ≥ j + s/2` the hypergeometric function is of the form `0/0`. The formula holds for `k ≤ j`, and this is enough because the integral is symmetric in `k`, `j`. Formalized: `integral_gegenbauerPoly_mul_div`.

## Clarifications

- **The process.** In Lean the process with `n` points is the law `dppMeasure K n` of the random vector `(x₁, …, x_n)`, with the density `det(K(x_i, x_j))/n!`. The formula for the joint intensities (Section 1.2) is a theorem, `lintegral_prod_card_dppMeasure`, and so is the existence, which the paper takes from the theorem of Macchi and Soshnikov.
- **Projection kernels (Definition 1).** The kernel is a function and not a class of functions, because the values on the diagonal are used. Hermitian, square integrable and `∫K(x,z)K(z,y)dμ(z) = K(x,y)` for all `x`, `y`. Then a kernel with finite trace `n` is `∑ φ_i(x) conj φ_i(y)` for an orthonormal system, at every point: `IsProjectionKernel.exists_orthonormal`.
- **Theorem 1** holds for `-2 < s < d`, with the same proof. So the derivative at `s = 0` in the proof of Theorem 3 is two-sided.
- **Theorem 5** holds for all `s < d`, and not only for `0 < s < d`. Formalized: `integral_rieszEnergy_isotropic`.
- **Corollary 2** has the hypothesis `d - 1 < s < d`, because the paper compares `ℰ(s,n)` with `ℰ(s, π_{L+1})`. With the monotonicity of `ℰ(s,n)/(n(n-1))` (the average over the subsets with one point less) the same inequality follows for `0 < s < d`: `minRieszEnergy_mul_le`, `minRieszEnergy_le_asymptotic`.
- **Proposition 2.** If `θ_L` tends to its limit slowly, the difference with the constant is `o(L^{d-1} log L)` and not `O(L^{d-1})`. The uniform statement has `(Lθ_L)^{d-1} log(Lθ_L)` and the error `O((Lθ_L)^{d-1})`.
- **Isotropic kernels.** The paper obtains (13), (14), (15) from the theorem of Schoenberg. For projection kernels there is an elementary proof: an isotropic kernel commutes with the zonal harmonics `Z_ℓ`, and the zonal functions in `ℋ_ℓ` are the multiples of `Z_ℓ`; so `K Z_ℓ = c_ℓ Z_ℓ` with `c_ℓ² = c_ℓ`. Formalized: `IsProjectionKernel.exists_isIsotropicCoeff`.

## Proofs of quoted results, simplifications

- **Lemma 2** (tables of integral transforms). One of the factors is expanded at `t = 1` and the other one is integrated with the formula of Saalschütz. The same computation gives (24).
- **Proposition 6 and Corollary 7.** The second equality of Proposition 6 (the integral of `J_{1+λ}(x)² x^{-1-s}`) is quoted from the tables, and Corollary 7 is deduced from it. One can do it in the other direction: Corollary 7 follows from Proposition 5 and dominated convergence, as in the proof of Proposition 7; with the theorem of Gauss it gives the value of the limit in Proposition 6; and the first equality of Proposition 6, proved as in the paper with Mehler–Heine and the estimates of Szegő, then gives the integral of the tables.
- **The asymptotic formula (2)** is used in the paper only for bounds of `P_L²` and for its mean value. Both follow from the differential equation: `u = sin^{(d+1)/2}(θ/2) cos^{(d-1)/2}(θ/2) P_L(cos θ)` satisfies `u'' + (N² + q)u = 0`, `N = L + d/2`, so that `u² + u'²/N²` is almost constant, and the constant is given by the norm of `P_L`.
- **Proposition 3.** The paper uses Toeplitz operators for the upper bound. There is an exact formula: `∑_i Var 𝒳(x_i) = ½∬|K_L|²|x-y|² = π_L d/(2L+d)`, by the norm of the Jacobi polynomials. It gives both bounds. Formalized: `sum_variance_coord`.
- **Theorem 7.** The paper goes from `b` to `a` in finitely many steps, each one along a vector `w_{ij}`. All the steps can be done at once: `a - b = ∑ λ_{ij} w_{ij}` with `λ_{ij} ≥ 0`, `i < j`, and `F(a) - F(b) = (a+b)ᵀM(a-b)`.
- **Corollary 5** is quoted from Beck. The proof has three parts: the inequality of Chernoff for sums of independent Bernoulli variables, a net of polynomially many caps, and Proposition 2.

## Not formalized

The asymptotic formula (2) with its phase; the bounds (9), (10) and the other results quoted for context; Table 1 (for the harmonic ensemble the two rows of the variance correspond to Propositions 2 and 3, the first one only as an upper bound; the expectation is `integral_linStat_dppMeasure`) and the figures; Conjecture 1, which is open.
