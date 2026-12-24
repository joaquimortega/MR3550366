# F. Estimates of Jacobi polynomials (`Special/JacobiBounds.lean`)
**Lemma 4.** Lower bound: `P_L' = ((L+d)/2)P_{L-1}^{(a+1,b+1)}` (`Jacobi/Derivative`), and `|P_{L-1}^{(a+1,b+1)}(t)| ≤` its value at `1` on `[-1,1]`: `max(a+1,b+1)=a+1≥-1/2` (Szegő 7.32; Sonin's function in
`Sphere/Jacobi/Sonin.lean` does it for `(d/2,d/2-1)`, and `(a+1,b+1)=((d+2)/2,(d+2)/2-1)`: it is `jacobiPoly (d+2) (L-1)`). So `P(1-s) ≥ P(1)-sP'(1)`, `P'(1)/P(1)=((L+d)/2)·L/(d/2+1) = L(L+d)/(d+2)`.
SIMPLIFICATION: the paper compares consecutive terms of the expansion, for `s ≤ (d+6)/((2L+d)L)`; this proof gives all `s∈[0,2]`, and Corollary 6 needs a larger range than the printed one. Upper bound: Taylor of
order 2 of a polynomial on `[0,2]`; `k₀` depends on `L`. Last part: with `y=P(1-s)/P(1)∈[-1,1]`, `m=(L²+Ld)/(d+2)`: `1-y² = (1-y)(1+y) ≤ 2(1-y) ≤ 2ms` ✓.; and `1-y²=2(1-y)-(1-y)² ≥ 2(ms-k₀s²)-(ms)²` (`0≤1-y≤ms`).
**Szegő bound**: `exists_abs_eval_cos_jacobiPoly_le` (`Sphere/Jacobi.lean`; read its form: weight in `θ` and in `π-θ`, `d ≥ 1`). `|u|≤C/√L` on `[0,π]`: in `[1/L,π-1/L]` it is this bound; near `0`: `|P|≤CL^{a}`,
`sin^{a+1/2}(θ/2)≤CL^{-a-1/2}`; near `π`: `|P|≤CL^{b}` (for `b≥-1/2`; for `d=1`, `|P|≤C`, `cos^{b+1/2}=1`: `u≤C`?). For `d=1`: `P_L^{(1/2,-1/2)}(cosθ)=c_L sin((L+1/2)θ)/sin(θ/2)`, `c_L∼(πL)^{-1/2}`, so
`u=c_L sin((L+1/2)θ)`, `|u|≤C/√L`, and `|P(-1)|=c_L`. In general `b=d/2-1`: `|P(-1)|∼L^b`, and `cos^{b+1/2}(θ/2)≤CL^{-b-1/2}` ✓. for all `d≥1`.
`abs_eval_jacobiPoly_le`: maximum at `1`, `P(1)∼L^{d/2}`. `…_of_nonpos`: Szegő bound for `t=cosθ∈(-1,0]`: `|P|≤C L^{-1/2}cos^{-b-1/2}(θ/2)`, and near `π` the value `L^b`.
**Norm** `integral_jacobiU_sq`: `t=cosθ`, `(1-t)^a(1+t)^bdt=2^{d}sin^{d+1}(θ/2)cos^{d-1}(θ/2)dθ`, `∫=2^{-d}h_L`, `h_L=jacobiNormSq a b L` (`integral_jacobi_mul_jacobi_jacobiMeasure`).
## The mean value of `u²` (`integral_jacobiU_sq_div_sin_sq_le`), instead of (2)
The paper bounds `P²sin^{d-1}θ` by `2^{d-1}/(πL sin²(θ/2))`, i.e. `cos²(…)≤1` in (2); this gives twice the printed constant. The printed constant needs the mean value `1/2` of `cos²`. NOTEBOOK.
`u''+(N²+q)u=0` on `(0,π)`, `N=L+d/2`, `q(θ)=(1/4-a²)/(4sin²(θ/2))+(1/4-b²)/(4cos²(θ/2))` (Szegő (4.24.2); check with the ODE in `Sphere/Jacobi/Basic.lean`). `|q|≤C/m²`, `|q'|≤C/m³`, `m=min(θ,π-θ)`.
`E=u²+u'²/N²`; `E'=-2quu'/N²`, so `|E'|≤|q|E/N` (`2|uu'|≤N E`). Gronwall for `log E` (`E>0`: uniqueness of the ODE; or Gronwall in the form `E(t)≤E(s)exp(∫|q|/N)`, which needs no `E>0`):
(1) for `s,t∈[1/L,π-1/L]`: `E(t)≤E(s)exp(C/(L m(s))+C/(L m(t)))`. So `E≤CE₀`, `E₀=E(π/2)`, and `|E(t)-E₀|≤CE₀/(L m(t))`.
(2) `(uu')'=u'²-(N²+q)u²` ⇒ `u²-u'²/N² = -((uu')'+qu²)/N²`, so `u²=½E-½((uu')'+qu²)/N²`.
(3) `E₀`: `∫_{1/L}^{π-1/L}u²=½∫E+O(E₀/L)` [`|uu'|/N²≤E/(2N)`, `∫|q|u²/N²≤CE₀L/L²`]; `∫E=E₀(π+O(log L/L))`; the left side is `1/(2L)+O(L^{-2})` by the norm (`Γ`-quotient `1+O(1/L)`,
`isBigO_Gamma_div_sub`) and `u²≤C/L` on the two ends. So `E₀=(1/(πL))(1+O(log L/L))`.
(4) `g=1/sin²(t/2)`: `∫_θ^{π-1/L}u²g=½∫Eg-½∫g((uu')'+qu²)/N²`. First: `½E₀∫g+CE₀∫g/(L m)`; `∫_θ^{π}g=2cot(θ/2)`; `∫_θ g/(Lm)≤C/(Lθ²)+C log L/L`. So `≤E₀cot(θ/2)+CE₀(1/(Lθ²)+log L/L)`. Second, by parts: boundary `g|uu'|/N²≤CE₀/(Lθ²)`,
`∫|g'||uu'|/N²≤CE₀/(Lθ²)`, `∫g|q|u²/N²≤CE₀/(L²θ³)≤CE₀/(Lθ²)`; near `π`: `g≤C`, `∫|q|≤CL`: `CE₀/L`. With `E₀≤C/L` and (3) in the main term: `(1/(πL))cot(θ/2)+C(log L/(L²θ)+1/(Lθ)²)` ✓. (`cot(θ/2)≤2/θ`, `log L/L²≤ C log L/(L²θ)`.)
