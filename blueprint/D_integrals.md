# D. Gamma function and integrals
## `Special/Gamma.lean`
`isBigO_Gamma_div_sub`: AnalysisToolkit and Tau Ceti first (`GautschiKershaw` in Tau Ceti is **not** compiled; `INDEX.md`: Stirling, `Gamma_div`). Proof: from the digamma function:
`log Γ(x+a)-log Γ(x+b)-(a-b)log x = ∫_b^a(ψ(x+u)-log x)du` and `|ψ(y)-log y| ≤ C/y` (`norm_digamma_sub_log_le_of_re_nonneg` in `SectorialDigamma`), `|log(x+u)-log x| ≤ C/x`.
`tendsto_Gamma_div` from it. `Gamma_add_natCast`: induction, `Real.Gamma_add_one`, `ascPochhammer_succ_eval`. `psi_eq_re_digamma`: `Complex.digamma = logDeriv Complex.Gamma`,
`Complex.Gamma_ofReal`, `HasDerivAt.real_of_complex`. Values: Mathlib `Complex.digamma_one`, `digamma_one_half`, `digamma_apply_add_nat`, `digamma_nat_add_one`.
(22): `Real.Gamma_mul_Gamma_add_half (x/2)`; at `x ≤ 0` the formula of Mathlib has no hypothesis, so this one neither.
## `Special/JacobiIntegral.lean` (Lemma 2 and (24); the paper quotes the tables [14, p. 288])
`genHypergeometric_neg_natCast`: `(-n)_k = 0` for `k > n` (`ascPochhammer_eval_neg_coe_nat_of_lt` or similar), `tsum_eq_sum`, `1^k`.
`eval_jacobi_eq_sum`: Tau Ceti `RingTheory/Polynomial/Jacobi/Basic` has an expansion in powers of `(X-1)/2`; `(jacobi α β n).eval 1 = (α+1)_n/n! ≠ 0`; `(α+1)_k ≠ 0` as `α > -1`.
**`integral_one_sub_rpow_mul_jacobi`.** Expand the polynomial at `t = 1`, with `∫(1-t)^{ρ+k}(1+t)^β = 2^{ρ+k+β+1}B(ρ+k+1,β+1)` (`integral_jacobiWeight`):
`= P_n(1)2^{ρ+β+1}B(ρ+1,β+1) ∑_k (-n)_k(n+α+β+1)_k(ρ+1)_k/((α+1)_k(ρ+β+2)_k k!)`. This is a balanced `₃F₂(1)`:
`1+(-n)+(n+α+β+1)+(ρ+1) = (α+1)+(ρ+β+2)` ✓.; Saalschütz (`terminatingSum_saalschutz` in Tau Ceti, read its form):
`∑ = (α-ρ)_n (-n-β)_n / ((α+1)_n (-ρ-β-1-n)_n) = (α-ρ)_n (β+1)_n/((α+1)_n(ρ+β+2)_n)`. Then Γ's: `Γ(β+n+1)=(β+1)_nΓ(β+1)`, etc.
For general real `α` (the theorem has no condition on `α`) `P_n(1)/(α+1)_k` has to be read as `(α+k+1)_{n-k}/n!`: both sides are polynomials in `α`; or prove it for `α > -1` and extend
(equal polynomials in `α`), or use Rodrigues' formula with `n` integrations by parts (`exists_continuousOn_iteratedDeriv_jacobiWeight`). In the applications `α = β` or `(d/2, d/2-1)`: `α > -1`.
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
