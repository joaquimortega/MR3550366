# I. Linear statistics
**`CapVariance.lean` (Proposition 2).** Rotation invariance: `variance_countIn_dppMeasure`: `Var=∫_A∫_{Aᶜ}|K|²`. For `x∈A`, `η=d(z,x)<θ`, `y∉A`: `d(x,y)≥θ-η`. So `Var≤∫_{A}Φ(θ-η)dμ(x)`, `Φ(ρ)=∫_{d(x,y)≥ρ}|K|²dμ(y)` (does not depend on `x`). By Lemma 1, `t=cosϑ`:
`Φ(ρ)=(π_L/P(1))²κ∫_ρ^πP(cosϑ)²sin^{d-1}ϑdϑ`, `sin^{d-1}ϑP²=2^{d-1}u(ϑ)²/sin²(ϑ/2)`; `∫_A f(d(z,x))dμ=κ∫_0^θf(η)sin^{d-1}ηdη`. ("=" in the paper after "By rotation invariance" should be "≤". NOTEBOOK.)
`κ²(π_L/P(1))²=A_{d,L}²≤(2^{2-2d}/Γ(d/2)²)L^d(1+C/L)` (exactly: `A²=…`, `isBigO_Gamma_div_sub`).
`Φ` for `ρ≥1/L`: I: F.; II `ϑ≥π-1/L`: `u²≤C/L`, length `1/L`. `Φ(ρ)κ≤A²2^{d-1}[(1/(πL))cot(ρ/2)+C(1/(Lρ)²+log L/(L²ρ))+C/L²]`; for `ρ<1/L`: add `∫_ρ^{1/L}`, `P²≤CL^d`, `sin^{d-1}≤L^{1-d}`: `C`; total `κΦ≤CL^d·(1/L)·L·…=CL^d` hmm: `A²·2^{d-1}·(1/(πL))·2L=O(L^d)` ✓.
Integrate in `η`, `ρ=θ-η`, `sin^{d-1}η≤θ^{d-1}`, `cot(ρ/2)≤2/ρ`: `∫_{1/L}^θ(2/(πLρ))dρ=(2/(πL))log(Lθ)`; `∫1/(Lρ)²≤1/L`; `∫log L/(L²ρ)=log L·log(Lθ)/L²≤C/L·…`: `log²L/L²≤C/L` ✓.; `θ/L²≤C/L`; the part `ρ<1/L`: `L^d·(1/L)θ^{d-1}`. Total
`A²2^{d-1}θ^{d-1}[(2/(πL))log(Lθ)+C/L]`, `A²2^{d-1}·2/(πL)=(2^{2-d}/(πΓ(d/2)²))L^{d-1}(1+C/L)` ✓. `=constVar`. `(1+C/L)log(Lθ)≤log(Lθ)+C'`. `L=1`: everything bounded by `n²`; the form `C(Lθ)^{d-1}`, `Lθ≥1` ✓. `d=1`: `θ^{0}=1` ✓.
Use the radii directly: the paper writes `θ=α_L/L`. `cap z θ` for `θ=π`: complement is a point.
`…_le_log`: `θ∈[1/L,π]`: from it, `log(Lθ)≤log(πL)≤C log L` for `L≥2`; `θ<1/L`: `Var(n_A)≤𝔼n_A=nμ(A)≤CL^dL^{-d}`; `θ>π`: `A` is everything, `Var=0`; `θ≤0`: empty.
`…_asymptotic`: `Lθ_L≥1` eventually; `log(Lθ_L)≤log L+log π`, `(Lθ_L)^{d-1}=L^{d-1}(θ₀^{d-1}+o(1))`, `C/log L→0`.
**`Discrepancy.lean` (Corollary 5).** The paper refers to Beck. (1) Chernoff (C) with `t=L^{-(d-1)/2}≤1`, `Var≤C₁L^{d-1}log L`, `u=C₂L^{(d-1)/2}log L`: probability `≤2exp(-(C₂-C₁)log L)=2L^{-(C₂-C₁)}`. (2) Net: a finite set `Z_L⊂𝕊^d` with `≤CL^{D}` points and radius `δ=L^{-(d+1)}`
(maximal separated set and `exists_normSurface_cap_bounds`), and radii `r_i=iδ`, `i≤⌈π/δ⌉+2`. For `cap z r`, `0<r≤π`: `z'∈Z_L`, `d(z,z')≤δ`: `cap z' (r-δ)⊂cap z r⊂cap z' (r+δ)` and the grid of radii: `A₋⊂A⊂A₊` in the family with `μ(A₊∖A₋)≤Cδ` (measure of annuli: `κ∫sin^{d-1}`,
Lemma 1). So `|n_A/n-μ(A)|≤max_±|n_{A±}/n-μ(A±)|+Cδ`, `δ≤L^{-(d+1)/2}`. (3) `𝔼n_A=nμ(A)`. (4) Union bound: `CL^{D'}·2L^{-(C₂-C₁)}≤n^{-M}` as `n≤C_dL^d`, `L≥2`, `C₂` large. (5) `sup`: `ciSup_le`; radii `r≤0`, `r>π` trivial. If `C<𝔻(x)`, some cap has it (`exists_lt_of_lt_ciSup`).
`…_dimPoly`: `L≍n^{1/d}`, `log L≤C log n`; `L=1`: `n=d+2`, take `C` so large that the bound is `≥1≥𝔻`.
**`Smooth.lean` (Proposition 3).** `sum_variance_coord`: (34) with `f=g=x_i`, sum over `i`: `½∬|K|²|x-y|²=∬|K|²(1-t)=(π_L/P(1))²κ∫P²(1-t)^{d/2}(1+t)^{d/2-1}dt=(π_L/P(1))²κh_L`, `h_L=jacobiNormSq`: exact value `π_Ld/(2L+d)`: check with
`1=…`: `P(1)=Γ(L+a+1)/(L!Γ(a+1))`, `h_L=2^d/(2L+d)·Γ(L+a+1)Γ(L+a)/(L!Γ(L+d))`, `π_L=(2L+d)Γ(L+d)/(d!L!)`, `κ=Γ((d+1)/2)/(√πΓ(d/2))`: `π_Lκh_L/P(1)²=2^dκΓ(a+1)²Γ(L+a)/(d!Γ(L+a+1))·…=d/(2L+d)` by the duplication formula ✓. (tested for `d=2`, `L=0,1`).
SIMPLIFICATION: the paper uses Toeplitz operators and `Π_{L-2}` for the upper bound, and the estimates (2) for the lower bound; the exact norm gives both. `Var(𝒳(φ))≤½M²∬|K|²|x-y|²=M²π_Ld/(2L+d)≤CM²L^{d-1}` for `L≥1`.
`variance_linStat_le`: `C¹` ⇒ Lipschitz: `x↦φ(x/|x|)` is `C¹` on `ℝ^{d+1}∖0` (`ContMDiff`, `contMDiff_coe_sphere`, `ContMDiff.codRestrict_sphere`), locally Lipschitz, the sphere is compact (`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` or similar).
`variance_linStat_coord`: all the coordinates have the same variance (rotations: `map_dppMeasure_isometry`, or invariance of (34)), so `Var=π_Ld/((d+1)(2L+d))∼L^{d-1}`.
