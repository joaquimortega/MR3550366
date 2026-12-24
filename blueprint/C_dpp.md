# C. The determinantal process (`Dpp.lean`)
Tau Ceti has the theory for a finite orthonormal system: `Probability/Determinantal/{Ensemble,Correlation,LinearStatistic,Count,SecondMoment}`,
`determinantalEnsemble`, kernel `finiteRankKernel` (`MeasureTheory/Integral/Kernel/FiniteRank`). All of them are compiled except `Count`, `SecondMoment` (check for the
`.olean`; do not import the missing ones: copy the proof if needed, with a provenance line). Read these files first.
**Bridge.** By `IsProjectionKernel.exists_orthonormal`, `K(x,y) = ∑_{i<n}φ_i(x)conj φ_i(y)` everywhere. Show `dppMeasure K n = determinantalEnsemble …` for these `φ` (same density
`det(K(x_i,x_j))/n!` with respect to `Measure.pi μ`; compare with the definition there: conjugation, transpose, `ofReal` of the real part, `Fin n`). Everything else is transported.
* `isProbabilityMeasure`, `ae_injective`: instances/lemmas there. `n = 0`: the space is a point, density 1.
* `lintegral_prod_card`: `∏_i #{j: x_j∈D_i} = ∑_{j:Fin k→Fin n}∏1_{D_i}(x_{j_i})`; the sets are disjoint, so only injective `j` count; `lintegral_sum_embedding_comp_determinantalEnsemble`
  with `F(y)=∏1_{D_i}(y_i)`; `K` is replaced by its determinant `det(K(y_i,y_j))`.
* `lintegral_sum_pairs`: the same formula with `k = 2`: embeddings `Fin 2 ↪ Fin n` ↔ pairs `i≠j`; `det` of a `2×2` matrix `K(x,x)K(y,y)-K(x,y)K(y,x)`, `K(y,x)=conj K(x,y)`, so it is
  real and `≥ 0` (`norm_sq_le`). `Measure.pi` over `Fin 2` ↔ product: `measurePreserving_finTwoArrow`/`piFinTwo`.
* `integral_sum_pairs`: `integral_sum_embedding_comp_determinantalEnsemble` (`f` is not assumed measurable).
**Corollary 1.** `integral_rieszEnergy`: `f(x,y) = (|x-y|^s)⁻¹ ≥ 0`; `integral_eq_lintegral_of_nonneg_ae` on both sides and the `lintegral` formula: true also if both are `∞` (`toReal ⊤ = 0`).
`integral_logEnergy`: `log|x-y|⁻¹ ≥ -log 2`; `ρ₂` is integrable (`∫ρ₂ = n(n-1)`); if `ρ₂·log` is integrable use `integral_sum_pairs`. If not, both integrals are `0`: the function
`f + log 2 ≥ 0` has `lintegral = ∞` on both sides, and the constant is integrable for `dppMeasure`, so `logEnergy` is not integrable.
`hasDerivAt_…`: `E_s = ∫ρ₂|x-y|^{-s}`; `hasDerivAt_integral_of_dominated_loc_of_deriv_le` in the ball `|s| < s₀/2`: derivative `ρ₂ r^{-s} log r⁻¹`, `r = |x-y| ∈ (0,2]`, bounded by
`C ρ₂ (1 + r^{-s₀})` (`|log r| ≤ C r^{-s₀/2}` for `r ≤ 1`, `r^{-s} ≤ 2^{s₀}` for `r ≥ 1`). The diagonal has measure `0` for `d ≥ 1`; for `d = 0` `ρ₂` is `0` on the diagonal
(`ρ₂(x,x) = K(x,x)² - |K(x,x)|² = 0`), so on the diagonal the integrand is `0` always: no hypothesis on `d`.
**Linear statistics.** `integral_linStat`: formula with `k = 1`. **(34)**: for bounded real `f,g`: `𝔼[𝒳(f)𝒳(g)] = ∫K(x,x)f g + ∬ρ₂ f(x)g(y)`, `𝔼𝒳(f) = ∫K(x,x)f`; so
`Cov = ∫K(x,x)fg - ∬|K(x,y)|²f(x)g(y)`, and `K(x,x)=∫|K(x,y)|²dμ(y)`; symmetrize. See `LinearStatistic`: `variance_sum_apply_…`, `covariance…`.
`variance_countIn`: `f=g=1_A`: `½(1_A(x)-1_A(y))² = ½(1_{A×Aᶜ}+1_{Aᶜ×A})`, symmetric.
**Chernoff** (`measure_le_abs_countIn_sub_le`; the paper refers to Beck and to [2, Theorem 1.1]). Let `G=(∫_Aφ_i conj φ_j)`, hermitian, `0≤G≤1`, eigenvalues `p_1..p_n∈[0,1]`.
`𝔼 z^{n_A} = det(1+(z-1)G) = ∏(1+(z-1)p_i)` (`integral_prod_one_add_determinantalEnsemble` in `Ensemble` with `g=(e^t-1)1_A`; or `𝔼∏h(x_j) = det(∫hφ_i conj φ_j)`, Andréief, `h=1+(z-1)1_A`). For real `|t| ≤ 1`:
`1+(e^t-1)p ≤ exp(p(e^t-1))` is not enough; use `log 𝔼e^{t(B-p)} ≤ t²p(1-p)` for a Bernoulli variable, `|t| ≤ 1`: `𝔼e^{tY} ≤ 1+𝔼(e^{tY}-1-tY) ≤ 1+t²𝔼Y²` as `|tY| ≤ 1`
(`Real.abs_exp_sub_one_sub_id_le`). So `𝔼e^{t(n_A-𝔼n_A)} ≤ exp(t²∑p_i(1-p_i))`, and `∑p_i(1-p_i) = tr G - tr G² = Var n_A` (derivative, or (34)).
Markov (`measure_ge_le_exp_mul_mgf`) for `±t`.

## Implementation notes
* Everything is in `Dpp.lean`; `Count` and `SecondMoment` of Tau Ceti are not used.
* `0 ≤ G ≤ 1` is proved by writing the matrices of `A` and of `Aᶜ` as Gram matrices (`Matrix.posSemidef_gram`), their sum being `1`.
* `∑p_i(1-p_i) = Var n_A` is obtained from `variance_sum_apply_determinantalEnsemble` (referee rv3, C1), not by differentiation.
* Corollary 1 for the Riesz energy is the particular case of a lemma for every measurable nonnegative function of two points.
* NOTEBOOK: the last part of Corollary 1 needs `g(s₀) < ∞` for some `s₀ > 0` (already in the statement `hasDerivAt_integral_rieszEnergy`); the paper does not say it.
