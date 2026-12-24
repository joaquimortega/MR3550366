# G. The energy of the harmonic ensemble (Theorems 1–4)
**`Harmonic.lean`.** `ρ₂=π_L²(1-(P(t)/P(1))²)`, `P(1)=C(L+d/2,L)`. Finiteness: `lintegral_sum_pairs`, Lemma 1: `∫ofReal(ρ₂)(2-2t)^{-s/2}w dt`. For `s<d+2`: Lemma 4: `1-y²≤C(1-t)`: integrand `≤C(1-t)^{d/2-s/2}(1+t)^{d/2-1}`,
exponent `>-1` ⟺ `s<d+2`. For `s≥d+2`, `L≥1`: Lemma 4 lower bound: `1-y²≥c(1-t)` for `1-t≤δ`, and `∫_0^δ v^{d/2-s/2}dv=∞`. (The paper projects a cap to `ℝ^d`; Lemma 1 is the same in the variable `t`.) `ENNReal.ofReal` of the sum = sum of `ofReal` (terms `≥0`).
`…_eq_sub`: for `s<d` split the integral (both integrable), `contEnergy`, `integral_jacobiPoly_sq_div_dist`. Theorem 1: Lemma 2. `constL∼L^s`: exponents `d/2-1+d/2+… `: `Γ(L+d/2)Γ(L+d/2+1)Γ(L+s/2+1)/(Γ(L+1)²Γ(L-s/2+d))`, sum of the shifts `s`.
**`Asymptotic.lean`. Theorem 2.** From Theorem 1: `π_L²V_s-𝔼=π_L²κ2^{d-1-s}/P(1)²·Γ((d-s)/2)/(Γ(1+d/2)Γ(1+s/2))·C(L)F_L(s)`; `π_L/P(1)²→2Γ(1+d/2)²/d!`, `C(L)∼L^s∼(d!/2)^{s/d}π_L^{s/d}`, `F_L→` Corollary 7 with Gauss.
Check of the constant (8): `V_s` by (5), as at the end of the proof in the paper: `κ2^{d-1}Γ(d/2)Γ((d-s)/2)=2^sV_sΓ(d-s/2)`, `Γ(1+d/2)=(d/2)Γ(d/2)`. The paper uses Proposition 6 here; by E both are the same limit. A minus sign is missing in one display of the paper. NOTEBOOK.
**Corollary 2.** `minRieszEnergy_le_integral`: `ae_injective`, `ℰ≤E_s(x)` a.e. (`ciInf_le`, bounded below by 0), integrate, probability. `L=0`: `n=1`, both are 0.
`minRieszEnergy_mul_le`: from `n+1` points remove one: `∑_iE(x without i)=(n-1)E(x)`, `E(x without i)≥ℰ(n)`: `(n+1)ℰ(n)≤(n-1)ℰ(n+1)`; induction on `n`. `_mono`: from it, or remove a point. `Function.Injective` tuples exist (`d≥1`, the sphere is infinite).
Asymptotics: for `n≥1` let `m=π_L` be the least with `m≥n`: `m-n≤π_L-π_{L-1}=O(n^{1-1/d})`, `m/n→1`. `ℰ(n)≤n(n-1)/(m(m-1))𝔼_m`, `n(n-1)/(m(m-1))·V_sm²=V_sn²(1-1/n)/(1-1/m)≤V_sn²` (as `n≤m`) and
`n(n-1)/(m(m-1))·m^{1+s/d}=n^{1+s/d}(1+o(1))`. The paper compares `ℰ(n)≤ℰ(π_{L+1})` and needs `s>d-1`; the average gives all `0<s<d` (remark for the NOTEBOOK). `r n := max(0, …)` or the difference itself.
**`Logarithmic.lean`. Theorem 3.** The formula of Theorem 1 holds on `(-2,d)`, so it can be differentiated at `s=0` (two sides), and `hasDerivAt_integral_rieszEnergy` with `s₀=1/2<d` gives `𝔼E_0`. `F_L(0)=1`, `F_L'(0)` in E; the factor
`2^{-s}Γ((d-s)/2)Γ(L+s/2+1)/(Γ(1+s/2)Γ(L-s/2+d))` has logarithmic derivative at 0 `-log2-½ψ(d/2)+½ψ(L+1)-½ψ(1)+½ψ(L+d)`. `ψ(L+1)-ψ(1)=H_L`, `ψ(L+d)=H_{L+d-1}-γ`, `ψ(1/2)=-γ-2log2`.
`d∑1/(k(d+2k))=H_L-∑1/(d/2+k)`. At `s=0` the term is `𝔼E_0^{Riesz}=n²-n`: so the constant in front is `n` (this proves `C_LΓ(d/2)L!/Γ(d+L)=π_L` without the duplication formula: `E_0^{Riesz}=n(n-1)`, `V_0=1`). (`B(0)` in `E_L'(0)` should be `E_L(0)`.)
**Corollary 3.** `∑1/(d/2+k)=ψ(d/2+1+L)-ψ(d/2)-2/d`, `H_{L+d-1}=ψ(L+d)+γ`, `ψ(x)-log x→0`, `log L=(1/d)log π_L-(1/d)log(2/d!)+o(1)`.
**`Singular.lean`. Theorem 4.** `𝔼E_d=lim_{s→d⁻}𝔼E_s`: integrand `ρ₂r^{-s}≤ρ₂(r^{-d}+1)`, integrable for `d<d+2`. For `s<d`: `𝔼E_s=n²V_s(1-U(s))`, `U=(d/(2L+d))F_LG_L`, `G_L=(s/2+1)_L/(d-s/2)_L` (from Theorem 1 and (5); `n/P(1)²=…`: or note `U(d)=1`…: verify the identity with
`dimPoly_eq` and Γ's). `U(d)=1`: `F_L(d)=1`, `G_L(d)=(d/2+1)_L/(d/2)_L=(2L+d)/d`. So `𝔼E_d=lim V_s(s-d)·(1-U(s))/(s-d)n²=κU'(d)n²`, `U'(d)=F_L'(d)+G_L'(d)/G_L(d)`,
`G'/G=½(ψ(d/2+1+L)-ψ(d/2+1))+½(ψ(d/2+L)-ψ(d/2))=ψ(d/2+L)-ψ(d/2)+1/(d+2L)-1/d` ✓. Then Proposition 7 and `ψ(d/2+L)=(1/d)logπ_L-(1/d)log(2/d!)+o(1)`.
ERRATUM: so `ω_{d-1}/ω_d` multiplies all the terms of `C_{d,d}`; in (12) it only multiplies the first one. `d=2`: `κ=1/2`, `½(½(ψ(3)-ψ(2))-ψ(1)-½)=½(¼+γ-½)=γ/2-1/8`; printed: `¼·½+γ-½ = γ-3/8`. `not_isLittleO_printed_two`: difference of the two is
`(γ/2-1/4)n²`, `γ>1/2` (`Real.one_half_lt_eulerMascheroniConstant`). `ω_1/(2ω_2)=1/4`.
**Corollary 4** as Corollary 2 with `n(n-1)/(m(m-1))·m²log m ≤ n²log n+n²log(m/n)`. `d - 1 < s = d`: the condition of the paper holds.
