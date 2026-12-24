# D. Gamma function and integrals
## `Special/Gamma.lean`
`isBigO_Gamma_div_sub`: from the digamma function: `log Γ(x+a)-log Γ(x+b)-(a-b)log x = ∫_b^a(ψ(x+u)-log x)du`, `|ψ(y)-log y| ≤ 1/y` (`Real.abs_digamma_sub_log_le`), `|log(x+u)-log x| ≤ C/x`.
(`GautschiKershaw` in Tau Ceti is **not** compiled; the toolkit has nothing on `Γ`.) `tendsto_Gamma_div` from it. `Gamma_add_natCast`: induction, `Real.Gamma_add_one`, `ascPochhammer_succ_eval`; `x` is not a pole.
`Real.digamma` is in Tau Ceti `Gamma/Real.lean`, with `digamma_def`, `hasDerivAt_log_Gamma`, `digamma_one`, `digamma_one_half`, `digamma_apply_add_one`, `digamma_apply_add_nat`, `tendsto_digamma_sub_log_atTop`, `tendsto_digamma_add_sub_log_atTop`.
`tendsto_constL_div`: `tendsto_Gamma_div`, exponents: `Γ(L+d/2)Γ(L+d/2+1)Γ(L+s/2+1)/(Γ(L+1)²Γ(L-s/2+d))`, the sum of the shifts is `s`.
(22): `Real.Gamma_mul_Gamma_add_half (x/2)`; at `x ≤ 0` the formula of Mathlib has no hypothesis, so this one neither.
## `Special/JacobiIntegral.lean` (Lemma 2 and (24); the paper quotes the tables [14, p. 288])
`genHypergeometric_neg_natCast`: `(-n)_k = 0` for `k > n` (`ascPochhammer_eval_neg_natCast_of_lt`), `tsum_eq_sum`, `1^k`.
`jacobi_eq_sum` (identity of polynomials; `MehlerHeine` uses it at a complex argument by `aeval`): Tau Ceti has no expansion in powers of `(X-1)/2`. Taylor at `1`, as in `Polynomial.eval_one_add_gegenbauer`, with `Polynomial.iterate_derivative_jacobi` (`Jacobi/Derivative`)
and `eval_one_jacobi`: `P_n^{(k)}(1)/k! = 2^{-k}(n+α+β+1)_k(α+k+1)_{n-k}/(k!(n-k)!)`, `(α+1)_n=(α+1)_k(α+k+1)_{n-k}`, `(-n)_k=(-1)^kn!/(n-k)!`. `eval_jacobi_eq_sum` by `eval`. `(jacobi α β n).eval 1 = (α+1)_n/n! ≠ 0`; `(α+1)_k ≠ 0` as `α > -1`.
**`integral_one_sub_rpow_mul_jacobi`.** Expand the polynomial at `t = 1`, with `∫(1-t)^{ρ+k}(1+t)^β = 2^{ρ+k+β+1}B(ρ+k+1,β+1)` (`integral_jacobiWeight`):
`= P_n(1)2^{ρ+β+1}B(ρ+1,β+1) ∑_k (-n)_k(n+α+β+1)_k(ρ+1)_k/((α+1)_k(ρ+β+2)_k k!)`. This is a balanced `₃F₂(1)`:
`1+(-n)+(n+α+β+1)+(ρ+1) = (α+1)+(ρ+β+2)` ✓.; Saalschütz (`terminatingSum_saalschutz` in Tau Ceti, read its form):
`∑ = (α-ρ)_n (-n-β)_n / ((α+1)_n (-ρ-β-1-n)_n) = (α-ρ)_n (β+1)_n/((α+1)_n(ρ+β+2)_n)`. Then Γ's: `Γ(β+n+1)=(β+1)_nΓ(β+1)`, etc.
**`integral_…_mul_jacobi`**: expand `P_m^{(γ,δ)}` at `t = 1` and apply the previous one with `ρ+k`.
**`integral_jacobiPoly_sq`.** `m = n = L`, `γ=α=d/2`, `β=δ=d/2-1`, `ρ=(d-s)/2-1`; `ρ > -1 ⟺ s < d`. `m+γ+δ+1 = L+d`. `α-ρ-k = 1+s/2-k`. Write
`(1+s/2-k)_L = Γ(L+1+s/2-k)/Γ(1+s/2-k)`; as pure algebra: `(1+s/2-k)_L = (1+s/2)_L · (-s/2)_k/(-s/2-L)_k` for `s > -2` (the denominators are not `0` because `s/2+L-i > 0` for
`i < k ≤ L`: `s/2 + L - i ≥ s/2+1 > 0` ✓.). `Γ(ρ+k+1) = ((d-s)/2)_kΓ((d-s)/2)`, `Γ(β+ρ+k+L+2) = Γ(d-s/2+L)(d-s/2+L)_k`. The powers of 2: `2^{β+ρ+k+1}/2^k = 2^{d-1-s/2}`. Collect:
`P_L(1) = Γ(L+d/2+1)/(L!Γ(d/2+1))`, `Γ(β+L+1)=Γ(L+d/2)`, `(1+s/2)_L=Γ(L+s/2+1)/Γ(s/2+1)`, `n! = L!`: exactly `constL · Γ((d-s)/2)/(Γ(1+d/2)Γ(1+s/2)) · F_L(s)`.
**`integral_jacobiPoly_sq_div_dist`**: Lemma 1 with `g(t)=P(t)²(2-2t)^{-s/2}`, `inv_dist_rpow_eq`; a.e. on `(-1,1)`: `(1-t²)^b = (1-t)^b(1+t)^b`.
`lemma2`: both; `2^{-s/2}2^{d-1-s/2}=2^{d-1-s}`.
## `Special/ContinuousEnergy.lean`
`contEnergy = ∬` iterated; inner integral constant in `x` (A). `integrable…`: `(1-t)^{d/2-1-s/2}(1+t)^{d/2-1}` integrable iff `s < d`. (5): Lemma 1, `integral_jacobiWeight`:
`κ2^{-s/2}2^{d-1-s/2}B((d-s)/2,d/2)`, `κ=Γ((d+1)/2)/(√πΓ(d/2))`. (6) is the same with `κ` not expanded.
`contLogEnergy`: `∫log(1/|x-v|)dμ` = `-d/ds`…: (11) `hasDerivAt_contEnergy`: differentiate `∫(|x-v|^s)⁻¹` at `s=0` by dominated convergence (`|log r| ≤ C r^{-1/2}`, `d ≥ 1`), the derivative is
`∫log|x-v|⁻¹ = V_log`. Then (5) gives the value: logarithmic derivative of (5) at `0`: `-log2 -½ψ(d/2)+½ψ(d)`, and `V_0 = 1`. So prove (11) first.
Residue: `V_s(s-d) = -2·2^{d-s-1}Γ((d+1)/2)Γ((d-s)/2+1)/(√πΓ(d-s/2)) → -Γ((d+1)/2)/(√πΓ(d/2)) = -κ`.
## Implementation notes
`isBigO_Gamma_div_sub` uses the mean value inequality for `u ↦ log Γ(x+u) - u log x` on `[b,a]` instead of the integral of its derivative; the bounds are those above.
`integral_…_mul_jacobi_mul_jacobi` and `integral_…_mul_jacobi` share one private lemma (expansion of one factor against an arbitrary continuous function), so the second does not quote the first
with `ρ+k` but the first quotes the second. The domination in (11) is `|log r| r^{-s} ≤ 4 r^{-1/2} + 2` for `0 < r ≤ 2`, `|s| < 1/4`. `μ{v} = 0` is read off `map_sphInner_normSurface`.
No mistake of the paper was found in these statements.
