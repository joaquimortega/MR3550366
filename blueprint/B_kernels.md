# B. Kernels
## `Kernel/Projection.lean` (Definition 1)
**`exists_orthonormal`.** Let `K` be measurable, hermitian, reproducing, `K(x,·) ∈ L²`, `∫K(x,x)dμ = n`. Note `K(x,x) = ∫ K(x,z)K(z,x)dμ(z) = ∫|K(x,z)|²dμ(z) ≥ 0`.
Let `k_x ∈ L²` be the class of `z ↦ K(z,x)` (`∈ L²` by hermitian symmetry), so `⟪k_y, k_x⟫ = ∫ conj K(z,y) K(z,x) = ∫K(y,z)K(z,x) = K(y,x)`.
1. *Finite systems.* If `e_1..e_m ∈ L²` are orthonormal and in the closed span `V` of `{k_x}`, let `ẽ_i(x) := ⟪k_x, e_i⟫` (defined for all `x`). By Bessel,
   `∑|ẽ_i(x)|² ≤ ‖k_x‖² = K(x,x)`. For `f = k_y`: `f̃(x) = K(x,y) = f(x)` a.e.; the map `f ↦ f̃(x)` is continuous for every `x`, and if `f_j → f` in `L²` a subsequence
   converges a.e.; so `f̃ = f` a.e. for all `f ∈ V`. Then `m = ∑∫|e_i|² = ∫∑|ẽ_i|² ≤ ∫K(x,x) = n`. So `dim V ≤ n` and `V` is finite dimensional.
2. Take an orthonormal basis `e_1..e_m` of `V`. `K(y,x) = ⟪k_y,k_x⟫ = ∑⟪k_y,e_i⟫⟪e_i,k_x⟫ = ∑ ẽ_i(y) conj ẽ_i(x)` for all `x, y` (Parseval in `V`).
   The diagonal and the integral give `n = m`. `φ_i := ẽ_i`.
3. Measurability of `ẽ_i(x) = ∫ K(x,z) e_i(z)dμ(z)`: take a measurable representative of `e_i`; `StronglyMeasurable.integral_prod_right`.
   Formulation without closed spans: `finrank` of the span of each finite subset of `{k_x}` is `≤ n`, so the span of all of them has dimension `≤ n`
   (choose a finite subset with maximal rank). Then only finite linear combinations are needed and `f̃ = f` a.e. is linear algebra. **This is the version to implement.**

**`isProjectionKernel_of_orthonormal`**: direct computation. **`apply_self_nonneg`, `norm_sq_le`**: `K(x,x)=∫|K(x,z)|²`, Cauchy–Schwarz (`‖⟪k_x,k_y⟫‖ ≤ ‖k_x‖‖k_y‖`).

## `Kernel/Reproducing.lean` (§1.3)
**Dimension.** `finrank_harmonicSpace_eq`: `h_l = π_l - π_{l-1}` (`dimPoly_eq_sum`), `dimPoly_eq`. For `l = 0` it is `(d-1)/(d-1)·1 = 1`, `d ≥ 2`. For `l ≥ 1`:
`(d+2l)/d·C(d+l-1,l) - (d+2l-2)/d·C(d+l-2,l-1) = (2l+d-1)/(l+d-1)·C(l+d-1,l)`. Limit: `C(l+d-1,l) = C(l+d-1,d-1) ∼ l^{d-1}/(d-1)!`.
**Values at 1.** `eval_one_jacobi` in Tau Ceti: `P_L(1) = (a+1)_L/L!`. `eval_one_gegenbauer` in `Polynomial/Jacobi/Gegenbauer`: `(2λ)_k/k!`, `2λ = d-1`:
`(d-1)_k/k! = C(d+k-2,k)`.
**Gegenbauer** (not in Tau Ceti, where `gegenbauer` is the explicit sum). `gegenbauerPoly_eq_jacobi`: for real `λ > -1/2`, `C_k^λ = (2λ)_k/(λ+1/2)_k P_k^{(λ-1/2,λ-1/2)}` by induction on `k` for all `λ`: the derivatives agree
(`derivative_gegenbauer`: `2λC_k^{λ+1}`; the one of `P_{k+1}^{(a,a)}` is `(k+2a+2)/2·P_k^{(a+1,a+1)}`; `(2λ)_{k+1}(2λ+k+1)=2λ(2λ+1)(2λ+2)_k`, `(λ+1/2)_{k+1}=(λ+1/2)(λ+3/2)_k`) and the values at 1 agree. `gegenbauerPoly_succ_succ`: compare coefficients (`coeff_gegenbauer`).
**Swap** (`exists_isometry_swap`): the reflection in `(ℝ ∙ (x - y))ᗮ` (`Submodule.reflection_sub`), an involution, the identity if `x = y`; `⟨e,x-y⟩ = 0` ⇒ `Te = e`. This is what "depends only on `⟨x,y⟩` (rotations)" and "zonal" mean below: if `⟨x,e⟩ = ⟨x',e⟩`
there is `T` with `Tx = x'`, `Te = e`; and the swap of `x, y` gives the symmetry `S(x,y) = S(y,x)` in step (1).
`ℋ_l` is closed under conjugation (`star_mem_harmonicSpace`) and finite dimensional (`finiteDimensional_harmonicSpace`), public in `Sphere/Dimension`. In (iii) `g` has complex coefficients: use real and imaginary parts.

**Uniqueness.** The definition contains `conj K(x,y) = K(y,x)`; without it `K(x,·)` is only determined modulo the orthogonal of `V̄`. For kernels `K, K'` of `V`:
`K(x,y) = ∫K'(x,z)K(z,y)dz = conj ∫ K(y,z)K'(z,x)dz = conj K'(y,x) = K'(x,y)`.

**`isReproducingKernel_polySpace_iff`.** By uniqueness it is enough that `harmonicKernel d L` is a reproducing kernel of `Π_L`. (i) real and symmetric. (ii)
`x ↦ P_L(⟨x,y⟩) ∈ Π_L` (`exists_zonal_mem_polySpace`). (iii) Reproduction. The paper quotes it from the theory of Jacobi polynomials; proof:
let `k_x` be the abstract kernel (Riesz representation in the finite dimensional space `Π_L ⊂ L²(μ)`: orthonormal basis `f_i`, `k(x,y)=∑f_i(x)conj f_i(y)`).
It is invariant under rotations (`exists_mem_polySpace_sphMap` and uniqueness), so for fixed `y = e` it is invariant under the stabilizer of `e` and is
`g(⟨x,e⟩)` with `g` a polynomial of degree `≤ L` (a polynomial `q(x)` on the sphere that depends only on `⟨x,e⟩`: evaluate on the great circle
`x = t e + √(1-t²) f` and `x = t e - √(1-t²) f` and take the half sum: only even powers of the root remain, so it is a polynomial in `t` of degree `≤ L`).
Reproduction of `Q(x) = q(⟨x,e⟩)`, `deg q ≤ L`: `q(1) = ∫ g(⟨e,y⟩)q(⟨y,e⟩)dμ(y) = κ∫g q w dt`. For `q = (1-t)r`, `deg r ≤ L-1`: `∫ g r (1-t)w dt = 0`, and
`(1-t)w = (1-t)^{a}(1+t)^{b}`: so `g ⟂` polynomials of degree `<L` for the weight of `P_L^{(a,b)}` ⇒ `g = c P_L` (`integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt`,
`g - cP_L` of degree `< L` and orthogonal to itself). `c`: `k(e,e) = g(1)` is constant in `e` and `∫k(x,x)dμ = dim Π_L`, so `cP_L(1)=π_L`.
*Alternative (shorter)*: verify directly that `T Q(x) := ∫ harmonicKernel(x,y)Q(y)dμ(y)` satisfies `TQ(x)=Q(x)`: average `Q` over the stabilizer of `x`: replaced by
the average over the sphere at height `t`; needs the disintegration of `μ`, which we do not have. Use the first proof.
**`isReproducingKernel_harmonicSpace_iff`.** `k_l = K_l - K_{l-1}` is the kernel of `ℋ_l`: `Π_l = Π_{l-1} ⊕ ℋ_l` orthogonal (`polySpace_eq_iSup`, `integral_mul_eq_zero`). It is `g_l(⟨x,y⟩)`,
`deg g_l ≤ l`, orthogonal for `w` to degree `<l` (zonal polynomials of degree `<l` are in `Π_{l-1}`), so `g_l = c C_l^{(d-1)/2}` (`gegenbauerPoly_eq_jacobi`) and
`g_l(1) = h_l`. With `C_l(1) = C(d+l-2,l)`: `h_l/C_l(1) = (2l+d-1)/(d-1)`. For `l = 0`, `K_{-1} = 0`.
**`sum_gegenbauerPoly_eq`**: `∑_{l≤L}Z_l` is the kernel of `Π_L`; the values `⟨x,y⟩` fill `[-1,1]`, and two polynomials equal there are equal.
**`integral_gegenbauerPoly_mul`**: `∫Z_k(x,z)Z_l(z,x)dμ(z)`: `0` if `k≠l`, `Z_k(x,x)=h_k` if `k=l`; Lemma 1; divide by the factors.
**`isProjectionKernel_harmonicKernel`**, **`hasTrace_…`**: from the above; `d = 0` in `hasTrace` and `harmonicKernel_self` is trivial algebra (`P_L(1) ≠ 0`, `μ` probability).

## `Isotropic/Kernel.lean` ((13)–(15); instead of the theorem of Schoenberg)
**`isProjectionKernel`**: `isotropicKernel d a = ∑_{k∈S}Z_k`, `S = supp a`; `∫Z_k(x,z)Z_l(z,y)dz = δ_{kl}Z_k(x,y)` (`Z_l(·,y)∈ℋ_l`, reproduction and orthogonality).
Trace: `∑_{k∈S}h_k = n` by (15).
**`exists_isIsotropicCoeff`.** `K = g(⟨x,y⟩)`, `K = ∑_{i<n}φ_i conj φ_i`. (1) `K` and `Z_l` commute: `∫K(x,z)Z_l(z,y)dz` depends only on `⟨x,y⟩` (rotations) and `⟨x,y⟩=⟨y,x⟩`, so it is
symmetric in `x,y`, i.e. `= ∫K(y,z)Z_l(z,x)dz = ∫Z_l(x,z)K(z,y)dz` (both kernels symmetric in their arguments). (2) `x ↦ ∫Z_l(x,z)K(z,y)dz` is in `ℋ_l`, is zonal about `y`; a
zonal `f ∈ ℋ_l` is `cZ_l(·,y)`: `f(x)=q(⟨x,y⟩)`, `q` polynomial of degree `≤ l` (half sum on a great circle, as above) orthogonal to degree `< l`. So `KZ_l = c_lZ_l`.
(3) `K² = K` ⇒ `c_l² = c_l`, so `c_l ∈ {0,1}`. (4) `∑_{l∈F}c_lh_l ≤ n` for finite `F`: `∑_{l∈F}c_l Z_l(x,x) ≤ K(x,x)` (Bessel) `= n`. So `S={l: c_l=1}` is finite.
(5) `R := K - ∑_{l∈S}Z_l` satisfies `∫R(x,z)Q(z)dz = 0` for all `Q` in all `ℋ_l`, so for all polynomials; they are dense in `L²(μ)` (Stone–Weierstrass in `C(Sph d,ℂ)` and
density of continuous functions), so `R(x,·)=0` a.e. for each `x`. (6) Everywhere: `R` is also a projection kernel (`R² = K - 2K∑ + ∑ = R`), `R(x,y)=∫R(x,z)R(z,y)dz = 0`.
(15) from the trace.
**`map_dppMeasure_isometry`**: the density is invariant, `Measure.pi` of measure preserving maps (`measurePreserving_pi`).
**`harmonicCoeff`**: (15): `∑_{k≤L}h_k = π_L`; `isotropicKernel_harmonicCoeff` = `sum_gegenbauerPoly_eq`.

## Implementation notes (`Kernel/Projection`, `Kernel/Reproducing`)
* One lemma gives the reproducing kernel and the trace of any finite-dimensional `V ⊂ C(𝕊^d)` (orthonormal basis); it is used for `Π_L` and `ℋ_l`.
* `k(x,y)` is real by the swap of `x, y`, so the zonal function `g` is a real polynomial. The half sum on the great circle is done by writing
  a polynomial on the circle as `A(t) + s B(t)` (closed under sums and products).
* `ℋ_l`: instead of orthogonality of `K_l - K_{l-1}`, one shows that `k_{ℋ_l} + K_{l-1}` is a reproducing kernel of `Π_l`, hence equals `K_l`.
* `sum_gegenbauerPoly_eq` is the telescoping sum of the polynomial identity `Z_l = K_l - K_{l-1}`.
* `gegenbauerPoly_succ_succ`: by coefficients, for every real `λ`.
