# E. Limits of `F_L(s)` and Proposition 6
## `HypergeometricLimit.lean`
`hypF_eq_sum`: `genHypergeometric_neg_natCast`. At `s=0`: `(0)_k=0` for `k≥1`; at `s=d` the same with `((d-s)/2)_k`. Careful at `s=0`: `(-s/2-L)_k=(-L)_k≠0` for `k≤L`, fine.
**Proposition 5.** Quotient of consecutive terms: `r_k = (L-k)(d+L+k)/((L+s/2-k)(d+L+k-s/2))` (both signs change). Denominator − numerator `= (s/2)(d+L+k) - (s/2)(L-k) - s²/4 = (s/2)(d+2k-s/2) > 0`
for `0<s≤d`. So `0<r_k<1` for `k<L`, induction ("by induction it is not difficult").
`tendsto_hypRatio`: `k` fixed, each factor quotient `→ 1`; for all real `s` (for large `L` the denominators are not `0`).
**Gauss**: Tau Ceti `ordinaryHypergeometric_one` (complex). Real series: `Complex.ofReal_tsum`; `ordinaryHypergeometric` as `tsum` (`ordinaryHypergeometric_eq_tsum`/`…_sum`).
`c-a-b` for `a=(d-s)/2,b=-s/2,c=d/2+1`: `1+s`. `c-a=1+s/2`, `c-b=1+(d+s)/2`.
**Summability** (needed several times): `A_k=((d-s)/2)_k(-s/2)_k/((d/2+1)_kk!)`; `|A_k| ≤ Ck^{-2-s}`: by `Gamma_add_natCast` and `tendsto_Gamma_div` if `s/2 ∉ ℕ`; if `s/2 ∈ ℕ` the series is finite. The same for `(-d/2)_k`: finite for even `d`. (Or `Complex.hasSum_coeff_regularizedGaussHGFunSeries_one`.)
**`hypF_mem_Icc`**: `0<s<2`: `(-s/2)_k<0` for `k≥1`, the other factors `≥0`, `0<hypRatio≤1`. **Corollary 7**: `F_L(s)=∑_kA_k·1_{k≤L}hypRatio`, `|·|≤|A_k|`, termwise limit
(`tendsto_tsum_of_dominated_convergence`). SIMPLIFICATION: the paper deduces it from Proposition 6; the argument here is the one of the paper for Proposition 7 and it is used in both places.
**Derivatives.** At `s=d`: `d/ds((d-s)/2)_k = -(k-1)!/2` (product rule: only the derivative of the first factor stays), the other factors at `s=d`. Term `k=0` is constant. At `s=0`: `d/ds(-s/2)_k=-(k-1)!/2`,
`hypRatio d L 0 k=1`, `(d/2)_k/(d/2+1)_k = d/(d+2k)`.
`hasDerivAt_genHypergeometric_self`: the function is `Γ(1+d/2)Γ(1+s)/(Γ(1+s/2)Γ(1+(d+s)/2))` for `s>-1` (`genHypergeometric_limit_eq`); value at `s=d` is `1`, logarithmic derivative `ψ(1+d)-½ψ(1+d/2)-½ψ(1+d)`.
`hasSum_deriv…`: let `u_k=(-d/2)_k/((d/2+1)_kk)`. `|u_k|≤Ck^{-d-2}` (paper: `k^{-d-1}`, misprint: the product of the Γ's is `∼πk^{d+1}`). The sum: derivative of the series term by term at `s=d`: for `s∈[d-1/2,d]`,
`|((d-s)/2)_k| ≤ ((d-s)/2)(k-1)!∏(1+1/(4j)) ≤ C(d-s)(k-1)!k^{1/4}`, so `(F(d)-F(s))/(d-s)` is dominated by `Ck^{1/4}·|(-s/2)_k|/((d/2+1)_kk) ≤ C'k^{-5/4}`, uniformly in `s`; dominated convergence and
comparison with the derivative by Gauss (left derivative). `|(-s/2)_k| ≤ C (k-1)!` uniformly for `s∈[d-1/2,d]`.
`tendsto_deriv_hypF_self`: `hasDerivAt_hypF_self`, `|hypRatio|≤1`, dominated convergence, `hasSum_deriv`.
## `MehlerHeine.lean`
`besselJ_eq`: `Complex.hasSum_besselJ` / the definition with `regularizedHGFun`. `differentiable_besselEntire`: Tau Ceti `besselJEntire (y)`, `besselEntire ν z = 2^ν besselJEntire ν (z²)`.
**(3).** Szegő, Theorem 8.1.1. `n^{-α}P_n(cos(z/n)) = ∑_{k≤n} c_{n,k}(z)`, with `(1-cos(z/n))/2=sin²(z/2n)`:
`c_{n,k}=n^{-α}((α+1)_n/n!)·(-n)_k(n+α+β+1)_k/((α+1)_kk!)·sin^{2k}(z/2n)`. For fixed `k`: `→ (-1)^k(z/2)^{2k}/(k!Γ(α+k+1))` locally uniformly. Bound for `|z|≤R`, `n≥R`: `|sin(z/2n)|≤ C|z|/n`,
`|(-n)_k|≤n^k`, `|(n+α+β+1)_k| ≤ (C'n+k)^k ≤ (C''n)^k` for `k≤n`, so `|c_{n,k}| ≤ C(C'''R²)^k/(k!(α+1)_k)`: summable. `(α+1)_n/n!·n^{-α}→1/Γ(α+1)`.
Locally uniform: the terms depend on `n`, so `tendsto_tsum_of_dominated_convergence` with values in `C(closedBall 0 R, ℂ)`; or pointwise convergence + local boundedness of holomorphic functions (Tau Ceti `HolomorphicFunctions/Montel`). The expansion at `cos(z/n)`: `jacobi_eq_sum` and `aeval`.
Second: `Polynomial.jacobi_comp_neg_X`: `P_n^{(α,β)}(-t)=(-1)^nP_n^{(β,α)}(t)`. NOTEBOOK: `(-1)^L` missing in the paper.
`tendsto_jacobiPoly_cos`: `z=x` real; `besselEntire` real there; `(x/2)^{-ν}J_ν(x)`.
## `BesselLimit.lean` (Proposition 6)
Proof of the paper. `t=cosθ`, `dt=-sinθdθ`; `I_L=L^{-s}∫_0^πP(cosθ)²(1-cosθ)^{b-s/2}(1+cosθ)^b sinθdθ`; `θ=x/L`. Better in one step: `I_L=∫_0^∞g_L(x)dx`,
`g_L(x)=1_{x<πL}L^{-s-1}P(cos(x/L))²(1-cos(x/L))^{b-s/2}(1+cos(x/L))^bsin(x/L)`. With `jacobiU`: integrand in `θ` is `2^{d-1-s/2}·u(θ)²/sin^{2+s}(θ/2)`.
* Pointwise limit (C(c,L) of the paper): `2^{s/2+d}·(J_a(x)²)/x^{1+s}` by (3).
* Bounds: `x≤1`: `|P|≤CL^{d/2}`: `g_L≤Cx^{d-1-s}`, integrable at 0. `1≤x≤πL/2`: Szegő `u²≤C/L`: `g_L≤CL^{-s-2}(x/L)^{-2-s} = Cx^{-2-s}`, the bound of `B(c,L)`. `x≥πL/2`: `u²≤C/L`, `sin(θ/2)≥1/√2`: `g_L≤CL^{-s-2}≤C'x^{-2-s}`.
So one dominated convergence replaces the three limits `A, B, C` and `c→∞`; it is the same splitting. The part `A(c,L)` is included in the last bound. Integrability of the limit follows (Fatou) or from `integrableOn…`.
* **Value of the limit** (SIMPLIFICATION): by `integral_jacobiPoly_sq`, `constL∼L^s` and Corollary 7 + Gauss: limit `= 2^{d-1-s/2}Γ((d-s)/2)/(Γ(1+d/2)Γ(1+s/2))·Γ(1+d/2)Γ(1+s)/(Γ(1+s/2)Γ(1+(d+s)/2))`,
  and `Γ(1+s)=2^sΓ((1+s)/2)Γ(1+s/2)/√π` (22). So the integral of the tables (second equality) is proved by uniqueness of limits. `tendsto_constL_div`: `Special/Gamma`.
* `genHypergeometric_besselJ_eq`: Gauss with `a=(d-s)/2,b=(d+1)/2,c=d+1`: `Γ(d+1)Γ((1+s)/2)/(Γ(1+(d+s)/2)Γ((d+1)/2))`, and `Γ(d+1)=2^dΓ((d+1)/2)Γ(d/2+1)/√π`.
