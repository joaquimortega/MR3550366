# F. Estimates of Jacobi polynomials (`Special/JacobiBounds.lean`)
**Lemma 4.** Lower bound: `P_L' = ((L+d)/2)P_{L-1}^{(a+1,b+1)}` (`Jacobi/Derivative`), and `|P_{L-1}^{(a+1,b+1)}(t)| ≤` its value at `1` on `[-1,1]`: `max(a+1,b+1)=a+1≥-1/2` (Szegő 7.32; Sonin's function in
`Sphere/Jacobi/Sonin.lean` does it for `(d/2,d/2-1)`, and `(a+1,b+1)=((d+2)/2,(d+2)/2-1)`: it is `jacobiPoly (d+2) (L-1)`). So `P(1-s) ≥ P(1)-sP'(1)`, `P'(1)/P(1)=((L+d)/2)·L/(d/2+1) = L(L+d)/(d+2)`.
SIMPLIFICATION: the paper compares consecutive terms of the expansion, for `s ≤ (d+6)/((2L+d)L)`; this proof gives all `s∈[0,2]`, and Corollary 6 needs a larger range than the printed one. Upper bound: Taylor of
order 2 of a polynomial on `[0,2]`; `k₀` depends on `L`. Last part: with `y=P(1-s)/P(1)∈[-1,1]`, `m=(L²+Ld)/(d+2)`: `1-y² = (1-y)(1+y) ≤ 2(1-y) ≤ 2ms` ✓.; and `1-y²=2(1-y)-(1-y)² ≥ 2(ms-k₀s²)-(ms)²` (`0≤1-y≤ms`).
**Szegő bound** `abs_jacobiU_le`. Everything needed is in the second theorem, valid for all `d ≥ 1` on `[0,π]`:
`|P(cos θ)|(1+Lθ) ≤ C P(1)` (`exists_abs_eval_cos_jacobiPoly_mul_le`). Replacement, with `c ≥ 1` (enlarge it), `C ≥ 0`, `P(1) ≤ C₁L^{d/2}` (`exists_eval_one_jacobiPoly_bounds`):
 (i) `θ ≤ c/L`: `|u| ≤ (θ/2)^{(d+1)/2}P(1) ≤ (c/2)^{(d+1)/2}C₁L^{-1/2}`.
 (ii) `c/L ≤ θ ≤ π-c/L`: `sin(θ/2), cos(θ/2) > 0`, the powers cancel: `|u| ≤ C L^{-1/2}`.
 (iii) `θ ≥ π-c/L`, `θ ≥ π/2`: `|P| ≤ C P(1)/(Lπ/2) ≤ (2CC₁/π)L^{d/2-1}`, `cos(θ/2) ≤ (π-θ)/2 ≤ c/(2L)`, so `|u| ≤ (2CC₁/π)(c/2)^{(d-1)/2}L^{-1/2}`.
 (iv) `π-c/L ≤ θ < π/2`: then `L ≤ 2c/π`, `|u| ≤ P(1) ≤ C₁(2c/π)^{d/2} ≤ C₁(2c/π)^{(d+1)/2}L^{-1/2}`.
`abs_eval_jacobiPoly_le`: maximum at `1` (Lemma 4), `P(1)≤C₁L^{d/2}`.
**Norm** `integral_jacobiU_sq`: `t=cosθ`, `(1-t)^a(1+t)^bdt=2^{d}sin^{d+1}(θ/2)cos^{d-1}(θ/2)dθ`, `∫=2^{-d}h_L`, `h_L=jacobiNormSq a b L` (defined by cases: for `L = 0` it is `2^d B(d/2+1, d/2)`, `Γ(d+1)=dΓ(d)`) (`integral_jacobi_mul_jacobi_jacobiMeasure`).
## The mean value of `u²` (`integral_jacobiU_sq_div_sin_sq_le`), instead of (2)
The paper bounds `P²sin^{d-1}θ` by `2^{d-1}/(πL sin²(θ/2))`, i.e. `cos²(…)≤1` in (2); this gives twice the printed constant. The printed constant needs the mean value `1/2` of `cos²`. NOTEBOOK.
`u''+(N²+q)u=0` on `(0,π)`, `N=L+d/2`, `q(θ)=(1/4-a²)/(4sin²(θ/2))+(1/4-b²)/(4cos²(θ/2))` (Szegő (4.24.2)). The reduction in `Sonin.lean` is private and only for `d ≥ 2`: write it again for all `d ≥ 1`. `E=u²+u'²/N²`, `E'=-2quu'/N²`.
To avoid derivatives of real powers use the variables of that file:
`G = sin^{d+1}(t/2)cos^{d-1}(t/2)` (natural powers; `u² = G v²`), `v = P(cos t)`, `W = ((d+1)/2·cot(t/2) - (d-1)/2·tan(t/2))/2`, `z = -sin t·P'(cos t) + W v`. Then on `(0,π)`: `G' = 2WG`, `v' = z-Wv`, `z' = -Wz-(N²+q)v`, `uu' = Gvz`, `E = G(v²+z²/N²)`.
`|q| ≤ Q/m²`: `sin(t/2) ≥ t/π`, `cos(t/2) ≥ (π-t)/π` (`div_pi_le_sin_half_and_cos_half`), `|1/4-a²|+|1/4-b²| ≤ d²/2`.

Notation: `L ≥ 2`, `N = L+d/2 ≥ L`, `m(t) = min(t,π-t)`, `I = [1/L,π-1/L]` (contains `π/2`), `Q = π²d²/8`, `M = e^Q`, `E₀ = E(π/2) ≥ 0`, `g(t) = sin^{-2}(t/2)`.
(0) `E' = -2q·Gvz/N²`, `(Gvz)' = G(z²-(N²+q)v²)`, `|Gvz| ≤ NE/2`, so `|E'| ≤ |q|E/N ≤ QE/(L m²)`.
(1) `t ↦ E(t)exp(±∫_{π/2}^t Q/(L m²))` is monotone, and `|∫_{π/2}^t m^{-2}| ≤ 1/m(t)`. So on `I` (where `Lm ≥ 1`): `E₀(1-Q/(Lm)) ≤ E ≤ E₀e^{Q/(Lm)} ≤ E₀(1+QM/(Lm))`, in particular `E ≤ ME₀`. (Checked numerically, `d ≤ 6`.) No `log E` and no `E > 0`.
(2) `u² = ½E - ½((Gvz)'+qu²)/N²`.
(3) Integrate (2) on `I`. `∫_I m^{-1} = 2log(πL/2) ≤ 4 log L`; `∫_I m^{-2} ≤ 2L`; the two boundary terms: `½|Gvz|/N² ≤ ME₀/(4L)` each; `½∫|q|u²/N² ≤ QME₀/L`. So
`1/(2L) ≥ ∫_I u² ≥ ½E₀(π-2/L-4Q log L/L) - ME₀/(2L) - QME₀/L`, i.e. `E₀(π-R log L/L) ≤ 1/L` with `R = 3+4Q+2M(1+2Q)` (`1/L ≤ 1.5 log L/L`).
If `R log L/L ≤ π/2`: `E₀ ≤ (1/(πL))(1+(2R/π)log L/L)`. The other `L ≥ 2` are finitely many: enlarge the constant. So there is `C₀`, for all `L ≥ 2`, `E₀ ≤ (1/(πL))(1+C₀ log L/L)`, hence `E₀ ≤ C₀'/L`.
(4) `θ ∈ I`, `J = [θ,π-1/L]`. Facts: `g ≤ π²/t²`; `g ≤ 2` for `t ≥ π/2`; `|g'| = cos(t/2)/sin³(t/2) ≤ π³/t³`; `∫_J g ≤ 2cot(θ/2)`; `θ ≤ π`, `Lθ ≥ 1`.
 (4a) `½∫_J gE ≤ E₀cot(θ/2) + ½QME₀∫_J g/(Lm)`, and `∫_J g/(Lm) ≤ π²/(2Lθ²) + 4 log L/L` (parts `t ≤ π/2`, `t ≥ π/2`; if `θ > π/2` only the second).
 (4b) with `H = g·Gvz`, `H' = g'·Gvz + g(Gvz)'`, FTC: `-½N^{-2}∫_J g(Gvz)' = -½N^{-2}[H]_J + ½N^{-2}∫_J g'Gvz`. Boundary at `θ`: `≤ π²ME₀/(4Lθ²)`; at `π-1/L`: `≤ ME₀/(2L) ≤ π²ME₀/(2Lθ²)`; the integral: `≤ (ME₀/(4L))∫_θ^∞π³t^{-3} = π³ME₀/(8Lθ²)`.
 (4c) `½N^{-2}∫_J g|q|u²`: on `t ≤ π/2`: `≤ (π²QME₀/(2L²))∫_θ^∞t^{-4} ≤ π²QME₀/(6Lθ²)` (as `1/(Lθ) ≤ 1`); on `t ≥ π/2`: `≤ (QME₀/L²)·L = QME₀/L ≤ π²QME₀/(Lθ²)`.
 Sum: `∫_J gu² ≤ E₀cot(θ/2) + C E₀(1/(Lθ²)+log L/L)`. Insert (3): `E₀ ≤ C₀'/L` in the second term, `log L/L² ≤ π log L/(L²θ)`; in the first `(C₀/π)(log L/L²)cot(θ/2) ≤ (2C₀/π)log L/(L²θ)`. This is the statement. ∎

Bound used in (3): `∫₀^π u² = ½Γ(L+d/2)²/(Γ(L+1)Γ(L+d)) ≤ ½Γ(L)/Γ(L+1) = 1/(2L)`, `L ≥ 1`, by log-convexity `Γ(L+d/2)² ≤ Γ(L)Γ(L+d)` (`Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma`).
