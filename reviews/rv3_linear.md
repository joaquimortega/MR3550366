# Referee rv3: Defs, F (Jacobi bounds), I (linear statistics), J (separation), C (Chernoff and variance only)
Checked against the PDF (pp. 88–90, 104–108) and the TeX. Numerics: `scratch/rv3/n1.py … n5.py`. No project build; one file elaborated with `lbuild --file` (`scratch/rv3/chk.lean`).

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| `Defs` (definitions used here) | OK | – |
| F `Special/JacobiBounds` | all true, faithful; one can be stronger (F5) | correct in substance; F1, F2 must be repaired before implementation |
| I `Linear/CapVariance` | true, faithful | correct; I1, I4–I6 (minor) |
| I `Linear/Discrepancy` | true, faithful | correct; I3 (details of the net) |
| I `Linear/Smooth` | true, faithful | I2: the step `C¹ ⇒ Lipschitz` does not work as written |
| J `Separation` | true; errata justified, one to be worded more exactly (J1) | OK |
| C: Chernoff, (34), `variance_countIn` | true | OK, with a simpler route (C1) |

**No blocker: no false or vacuous statement found.** The statements can be frozen. Majors (all in written proofs, none in a Lean statement): F1, F2, I2.

## Claims about the paper, checked independently
1. **Factor 2 in the proof of Proposition 2: confirmed.** The paper bounds `P² sin^{d-1}θ ≤ 2^{d-1}/(πL sin²(θ/2))` (`cos² ≤ 1` in (2)) and then writes `∫ dθ/sin²(θ/2) = cot - tan`; the primitive is `-2cot(θ/2)`.
   With the correct integral that argument gives `2^{3-d}/(πΓ(d/2)²)`, twice the printed constant. The printed constant `2^{2-d}/(πΓ(d/2)²) = 4/(2^dπΓ(d/2)²)` is nevertheless a valid upper bound, through the mean value `1/2` of `cos²`.
   It is not sharp: for `d = 1` the variance is `∼ π^{-2} log L`, half of the bound (numerics, slope between `L = 100` and `1000`), because `Aᶜ ⊂ {d(x,y) ≥ θ-η}` loses. No sharpness is claimed in Lean: correct.
2. **"By rotation invariance =" must be "≤": confirmed** (`Aᶜ` is only contained in `{y : d(x,y) ≥ θ_L-η}`). Also III should be `{θ < c/L}`. Also `A_{d,L} = … + o(L^{d/2})` is not enough for the remainder `O(α^{d-1})` (it is multiplied by `log α`); one needs `1+O(1/L)`, which the blueprint has.
3. **Range of `t` in Proposition 4: confirmed** for Corollary 6: `t_L = αn^{-(2d+2)/(d²+2d)} ∼ L^{-2+2/(d+2)} ≫ L^{-2}`; and the printed range of `α` depends on `L` and tends to `0`. Remark for NOTEBOOK: Lemma 4 is applied with `s = t²/2`, so the
   condition that the proof uses is `t²/2 ≤ (d+6)/((2L+d)L)`, that is `t ≲ 1/L`, and this *is* enough for Corollary 6 (`-2+2/(d+2) < -1`). The minimal correction of the text is `t²/2` instead of `t` (and all `α > 0`); all `t ≥ 0` is our improvement.
4. **Proposition 4 for `d = 1`: confirmed, but only for `L = 1` is it false.** `(2s-s²)^{-1/2} ≤ (2s)^{-1/2}` is false for every `s ∈ (0,2)`, so the *proof* fails for all `L`. The *statement*: `L = 1`: `𝔼G = (6τ-4sin τ-sin 2τ)/(2π)`, `t = 2sin(τ/2)`, against `t³/π`: false exactly
   for `t > 1.9144` (`t = 2`: `3 > 8/π`), allowed since `7/3 > 2`. The counterexample survives the correction `t²/2 ≤ 7/3`. For `d = 1`, `L = 2,3,4,8,10,50` the printed inequality holds numerically for all `t ∈ (0,2]`. See J1.
5. Lemma 4 for all `s ∈ [0,2]`: confirmed (`d ≤ 7`, `L ≤ 100`).

## F. `JacobiBounds`
Numerics, `d = 1..7`: the norm agrees to `1e-13` (also `L = 0`); `sup √L|u| ≤ 0.62`; in the mean value theorem `(LHS - main)/(1/(Lθ)²+log L/(L²θ)) ≤ 0.91` for `L = 2,…,1000` (it stabilises for `d ≤ 5`, for `d = 6, 7` it still grows slowly at `L = 1000`, as `Q` predicts); the ODE has residual `1e-6` (finite differences).
`d = 1`: `cos(π/2)^0 = 1` in Lean and `|u(π)| = |P(-1)|`, true. For `d = 1`, `q = 0` and `E` is constant.

**F1 (major, proof of `abs_jacobiU_le`).** "in `[1/L,π-1/L]` it is this bound" is not what `Sphere/Jacobi.lean` gives. `exists_abs_eval_cos_jacobiPoly_le` is `∃ c C, 0 < c`, for `c/n ≤ θ ≤ π-c/n`, with an *unspecified* `c` (in the proof `π(d+1)` for `d ≥ 2`), and `C` without sign.
Near `π` the Sonin bound `abs_eval_jacobiPoly_le_abs_eval_neg_one` covers only `x ≤ -1/d`, i.e. only the point `-1` when `d = 1`. Everything needed is in the second theorem, valid for all `d ≥ 1` on `[0,π]`:
`|P(cos θ)|(1+Lθ) ≤ C P(1)` (`exists_abs_eval_cos_jacobiPoly_mul_le`). Replacement, with `c ≥ 1` (enlarge it), `C ≥ 0`, `P(1) ≤ C₁L^{d/2}` (`exists_eval_one_jacobiPoly_bounds`):
 (i) `θ ≤ c/L`: `|u| ≤ (θ/2)^{(d+1)/2}P(1) ≤ (c/2)^{(d+1)/2}C₁L^{-1/2}`.
 (ii) `c/L ≤ θ ≤ π-c/L`: `sin(θ/2), cos(θ/2) > 0`, the powers cancel: `|u| ≤ C L^{-1/2}`.
 (iii) `θ ≥ π-c/L`, `θ ≥ π/2`: `|P| ≤ C P(1)/(Lπ/2) ≤ (2CC₁/π)L^{d/2-1}`, `cos(θ/2) ≤ (π-θ)/2 ≤ c/(2L)`, so `|u| ≤ (2CC₁/π)(c/2)^{(d-1)/2}L^{-1/2}`.
 (iv) `π-c/L ≤ θ < π/2`: then `L ≤ 2c/π`, `|u| ≤ P(1) ≤ C₁(2c/π)^{d/2} ≤ C₁(2c/π)^{(d+1)/2}L^{-1/2}`.

**F2 (major, step (3)).** As written it asks for a two-sided asymptotic formula for `E₀ = E(π/2)`, `(1+O(1/L))` for `Γ`-quotients and the ends of the interval, and gives `E₀ = (1/(πL))(1+O(log L/L))` only for large `L`; then "`E₀ ≤ C/L`" is used for all `L ≥ 2`. Only an **upper** bound of `E₀` is used, and it needs none of this:
`∫₀^π u² = ½Γ(L+d/2)²/(Γ(L+1)Γ(L+d)) ≤ ½Γ(L)/Γ(L+1) = 1/(2L)` for `L ≥ 1`, by `Γ(x+1) = xΓ(x)` and log-convexity `Γ(L+d/2)² ≤ Γ(L)Γ(L+d)` (`Real.convexOn_log_Gamma` or `Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma`, weights `1/2`).
Full text for steps (1)–(4) with constants below (F-text); it replaces the section.

**F3 (minor).** "check with the ODE in `Sphere/Jacobi/Basic.lean`": the reduction to `u'' + φu = 0` is in `Sonin.lean`, but there it is **private** and only for `d = m+2`. It must be written again for all `d ≥ 1`. To avoid derivatives of real powers use the variables of that file:
`G = sin^{d+1}(t/2)cos^{d-1}(t/2)` (natural powers; `u² = G v²`), `v = P(cos t)`, `W = ((d+1)/2·cot(t/2) - (d-1)/2·tan(t/2))/2`, `z = -sin t·P'(cos t) + W v`. Then on `(0,π)`: `G' = 2WG`, `v' = z-Wv`, `z' = -Wz-(N²+q)v`, `uu' = Gvz`, `E = G(v²+z²/N²)`.
**F4 (minor).** `|q'| ≤ C/m³` is not used: delete. Bound of `q`: `|q| ≤ Q/m²`, `Q = π²d²/8`, from `sin(t/2) ≥ t/π`, `cos(t/2) ≥ (π-t)/π` (`div_pi_le_sin_half_and_cos_half`) and `|1/4-a²|+|1/4-b²| = (d²-1)/4+|(d-1)(3-d)|/4 ≤ d²/2`.
**F5 (minor, statement).** `abs_eval_jacobiPoly_le_of_nonpos`: the exponent `max (d/2-1) 0` is not needed; `d/2-1` is true for all `d ≥ 1`, also `d = 1` (numerics: `sup |P|√L ≤ 0.80` on `[-1,0]`), and follows from (iii) above. Fix: `≤ C * (L : ℝ) ^ ((d : ℝ) / 2 - 1)`, docstring without the last clause.
No blueprint document cites this theorem: if nobody needs it, delete it.
**F6 (minor).** Docstring of `integral_jacobiU_sq_div_sin_sq_le`: "For `θ ∈ [1/L, π/2]`" and `log (L+1)`; the statement has `[1/L, π-1/L]`, `log L`, `L ≥ 2`. Correct the docstring.
**F7 (minor).** `integral_jacobiU_sq`: `jacobiNormSq` is defined by cases; for `L = 0` it is `2^d B(d/2+1, d/2)`. Say it: `Γ(d/2+1)Γ(d/2)/Γ(d+1)`, `Γ(d+1) = dΓ(d)`. For `L ≥ 1` the order of the factors in the denominator is `Γ(n+α+β+1)·n!`, `α+β+1 = d`.
**F8 (minor).** Lemma 4: `derivative_jacobi` is for the index `n+1`: `P_{n+1}' = ½(n+α+β+2)P_n^{(α+1,β+1)}`; with `L = n+1`, `α+β+2 = d+1` it is `(L+d)/2` ✓. `L = 0` separately (`P = 1`). `k₀`: `q(s)-q(0)-q'(0)s = s²r(s)`, `r` a polynomial, `k₀ = 1+max_{[0,2]}|r|`; for the last part `2k₀+m²`. All checked.

### F-text: the mean value, complete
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

## I. `CapVariance`
Checked line by line. Constants: `κΦ`, `A²`, `2^{d-1}`, `constVar` correct. Numerics of the quantity actually estimated, `B = A²∫₀^θ sin^{d-1}η∫_{θ-η}^π P² sin^{d-1}`: `sup_θ (B - constVar(Lθ)^{d-1}log(Lθ))/(Lθ)^{d-1} ≤ 0.84` for `d ≤ 6`, `L = 1,…,300`, not increasing with `L`, also at `θ = 1/L` and `θ = π`.
`d = 1`, `θ₀ = 0`: `0^0 = 1` in Lean and the statement is still true (`log(Lθ) ≤ log L+log π`). `θ = π`: `cap z π` = sphere without the antipodal point, variance `0`.

**I1 (minor, missing lemma).** Module I uses three times (`Φ(ρ)`, `∫_A f(d(z,x))dμ`, the annuli in Corollary 5) the polar form of Lemma 1, which is in no Lean file. Recommended addition to `Zonal.lean`, before freezing (it elaborates):
```lean
/-- **Lemma 1** in the variable `t = cos θ`. -/
theorem lintegral_geoDist (hd : 1 ≤ d) (z : Sph d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (geoDist z x) ∂normSurface d = ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
      ∫⁻ θ in Ioo 0 Real.pi, f θ * ENNReal.ofReal (Real.sin θ ^ (d - 1)) := by
  sorry
```
(true for all `d ≥ 1`; `d = 1`: `sin^0 = 1`) and the same for `ℝ`-valued `f` with `∫`.
**I4 (minor).** Exact value, simpler than the quotient of three terms: `A_{d,L} = κπ_L/P(1) = 2^{1-d}Γ(L+d)/(Γ(d/2)Γ(L+d/2))` (duplication formula; checked `d ≤ 8`, `L < 60`). Then `A² ≤ (2^{2-2d}/Γ(d/2)²)L^d(1+C/L)` for all `L ≥ 1` from one `Γ`-quotient (large `L` by `isBigO_Gamma_div_sub`, the rest a finite maximum).
**I5 (minor).** The line for `ρ < 1/L` contains "hmm" and a false start. Replace: for `0 ≤ ρ < 1/L`, `∫_ρ^π P²sin^{d-1} ≤ (1/L)·C L^d·L^{1-d} + 2^{d-1}[(1/(πL))·2L + C(1+log L/L) + C/L²] ≤ C`, so `κΦ ≤ A²C ≤ CL^d`.
Say also: if `ρ > π-1/L` the F-integral is absent and II alone gives `C/L²`; II uses `sin²(ϑ/2) ≥ 1/2` as `π-1/L ≥ π/2`; F needs `L ≥ 2`, and for `L = 1`: `Var ≤ n²`, `(Lθ)^{d-1} ≥ 1`, `log(Lθ) ≥ 0`.
**I6 (minor).** `Var(n_A) ≤ 𝔼n_A` (for `θ < 1/L`): give the reason: `∫_A∫_{Aᶜ}|K|² ≤ ∫_A∫|K|² = ∫_A K(x,x)dμ`.
**I7 (minor).** `variance_countIn_cap_asymptotic`: `θ₀ = π` is not excluded by the hypotheses and the statement is still true; docstring: "`θ_L → θ ∈ [0, π]`". Nothing to change in the statement.

## I. `Discrepancy`
True. `L ≥ 2` is necessary in the first form (`log 1 = 0`), and `L = 1` is right in the second (`log(d+2) > 0`, `𝔻 ≤ 1`, strict inequality). `capDiscrepancy` is a bounded supremum over a nonempty type, no junk value. `hM` is used (`n ≤ CL^d ⇒ n^{-M} ≥ …`).
**I3 (minor, details of the net).** Explicit version. `δ = L^{-(d+1)}`.
 Centres: `Metric.maximalSeparatedSet (δ/2) univ` for `dist` (Mathlib, `CoveringNumbers`): every `z` has `z'` with `dist ≤ δ/2` (`isCover_maximalSeparatedSet`; its hypothesis `packingNumber ≠ ⊤` follows from the count below, valid for every separated set), so `geoDist z z' ≤ δ` (`geoDist_le_two_mul_dist`). The caps `cap z' (δ/4)` are disjoint (`geoDist ≥ dist > δ/2`), so `#Z·c(δ/4)^d ≤ 1`, `#Z ≤ CL^{d(d+1)}`.
 Radii `iδ`, `0 ≤ i ≤ ⌈π/δ⌉+1`: `A₋ = cap z' (iδ)` with `i = ⌊r/δ⌋-1` in `ℕ` (if it is `0`, `A₋ = ∅`), `A₊ = cap z' (jδ)`, `j = ⌈r/δ⌉+1`. Then `(j-i)δ ≤ 4δ` and `μ(A₊)-μ(A₋) ≤ 4κδ` by `lintegral_geoDist`, `sin ≤ 1`.
 Number of caps `≤ C₃L^{(d+1)²}`. Choice: `C₂ ≥ C₁+(d+1)²+dM+k` with `2^k ≥ 2C₃C_d^M`; `C` with `n(C X-4κδ) ≥ C₂L^{(d-1)/2}log L`, `X = L^{-(d+1)/2}log L`: use `n ≥ cL^d`, `δ ≤ X/log 2`.
 The event is used only through monotonicity of the outer measure: no measurability of `𝔻` is needed. `isProbabilityMeasure_harmonicEnsemble` has `[NeZero d]`: from `hd`.

## I. `Smooth`
`sum_variance_coord` verified numerically to `1e-13` (`d = 1..7`, `L = 0..100`) and by hand: with I4, `A²h_L/κ = 2^{1-d}Γ(L+d)/(κΓ(d/2)²L!) = Γ(L+d)/(Γ(d)L!) = π_Ld/(2L+d)` by duplication. Put this line instead of the "1=…" line, which cannot be followed. The replacement of the Toeplitz argument is justified (reason given).
Paper: sign misprint confirmed, `½∬|K|²(ψ(x)-ψ(y))² = tr T_{ψ²} - tr T_ψ²` (printed with the opposite sign).
**I2 (major, proof of `variance_linStat_le`).** `x ↦ x/|x|` on `ℝ^{d+1}∖0` cannot be given to `ContMDiff.codRestrict_sphere` as written: the lemma wants `f : M → E` on a whole manifold `M`, with values in the sphere at *every* point, and at `0` it fails. Correct version: `U : TopologicalSpace.Opens E := {x ≠ 0}` as the manifold `M`,
`f : U → E`, `f x = ‖x‖⁻¹ • x`, `ContMDiff` by `contMDiffAt_subtype_iff` and `ContDiffAt` of `x ↦ ‖x‖⁻¹ • x` at `x ≠ 0`; `codRestrict_sphere` gives `r : U → Sph d`, `φ ∘ r` is `C¹` on `U`. Let `F : E → ℝ`, `F x = φ(r x)` if `x ≠ 0`, `0` otherwise; `contMDiffAt_subtype_iff` again and `contMDiffAt_iff_contDiffAt`: `ContDiffAt ℝ 1 F x` for `x ≠ 0`.
Then `ContDiffAt.exists_lipschitzOnWith` ⇒ `LocallyLipschitzOn (sphere 0 1) F`, `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` (exists, needs `isCompact_sphere`), and `F = φ` on the sphere. All these names exist.
`variance_linStat_coord`: `exists_sphMap_eq` gives a rotation `T` with `Te_i = e_j`, so `(Tx)_j = x_i`; the kernel is zonal, so (34) and `measurePreserving_sphMap` give equal variances; `Var = π_Ld/((d+1)(2L+d))`, bounds by `exists_dimPoly_bounds`. OK.

## J. `Separation`
Exact computation (`d = 1..6`, `L = 1,2,3,10`, `t ∈ (0,2]`): `𝔼G/bound ≤ 1` for `d ≥ 2`, tends to `1` as `t → 0` (the constant is right); `integral_closePairs_le_one` holds with quotient `≤ 0.99998`; `𝔼G(2) = n(n-1)/2`. `tendsto_constSep` and the asymptotic form agree to `1e-6` and `2e-4` at `L = 3000`, `1000`; `constSep 2 = 1/64` as in the paper.
Junk values: `t < 2` in `…_one` is necessary (`x/0 = 0`); `hL` in `measure_sepDist_le` is necessary (`L = 0`: empty infimum `= 0`); `t < 0` harmless there; `ht` in Prop. 4 necessary (odd `d+2`). `closePairs` is bounded and measurable, hence integrable: to be proved first, `measure_sepDist_le` depends on it.
**J1 (minor, wording).** File header, docstring of `not_integral_closePairs_le_one` and J: say "for `d = 1`, `L = 1`, `t = 2` the inequality is false (it fails for `t > 1.914…`); for `d = 1`, `L ≥ 2` we do not know a counterexample, only the proof fails". And in the ERRATA: the condition the proof needs is `t²/2 ≤ (d+6)/((2L+d)L)` (see 3. above). The header "the condition is too strong for Corollary 6" is right.
**J2 (minor).** In J add for `t ≥ 2`: the integral stops at `s = 2` and the integrand of the bound is `≥ 0`, so it is at most the integral to `t²/2`.

## C. Chernoff and variance
`measure_le_abs_countIn_sub_le`: true, also for `u ≤ 0` (`rhs ≥ 2`), `t = 0`, `n = 0`. `e^x ≤ 1+x+x²` for `|x| ≤ 1` (`Real.abs_exp_sub_one_sub_id_le`), `|Y| ≤ 1` ✓, `𝔼e^{tY} ≤ 1+t²p(1-p) ≤ exp(t²p(1-p))`; numerics: `log mgf ≤ 0.71 t²Var`. (34) and `variance_countIn`: true, bounded functions, `K` with `HasTrace` finite: integrable.
**C1 (minor).** `Count` (not compiled) is not needed: `TauCeti.integral_prod_one_add_determinantalEnsemble` is in the compiled `Ensemble` and with `g = (e^t-1)1_A` gives `𝔼e^{t n_A} = det(1+(e^t-1)G)`, `G_{ij} = ∫_A φ_i conj φ_j`. Then `Matrix.IsHermitian.spectral_theorem`: `det(1+zG) = ∏(1+zp_i)`.
`∑p_i(1-p_i) = Var n_A`: `tr G = ∫_A K(x,x)`, `tr G² = ∑|G_{ij}|² = ∫_A∫_A|K|²`, and `variance_sum_apply_determinantalEnsemble` (compiled) with `f = 1_A`. Give this and not "derivative, or (34)". `0 ≤ G ≤ 1`: `v*Gv = ∫_A|∑ v̄_iφ_i|² ≤ |v|²`.

## Defs
The definitions used here agree with the paper: `cap` is open, `closePairs` has `≤ t` and `i < j`, `capDiscrepancy` runs over all real radii (adds only `∅` and the sphere), `sepDist` over `i ≠ j`, `jacobiPoly` = `P^{(d/2,d/2-1)}`; `κ` for `d = 1` is `ω₀/ω₁ = 2/(2π) = 1/π` ✓. Nothing to change.
The Sphere theorems used by F have only the axioms `propext, Classical.choice, Quot.sound`.
