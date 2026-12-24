# A. Zonal functions (`Zonal.lean`)
**Elementary facts.** `dist x y ^ 2 = ‖x‖² - 2⟨x,y⟩ + ‖y‖²`, `norm_sub_sq_real`, `‖x‖ = 1`. `inv_dist_rpow_eq`: `dist = (2-2t)^{1/2}` with `2-2t ≥ 0`
(`Real.sq_sqrt`, `Real.rpow_mul`, `Real.rpow_neg`). It holds at `t = 1` too: if `s ≠ 0`, `0^s = 0`, inverse `0`, and `0^{-s/2} = 0`; if `s = 0` both are `1`.

**Area (7).** `surface_real_univ`: `Measure.toSphere_apply_univ` (`toSphere univ = dim · volume (ball 0 1)`) and `EuclideanSpace.volume_ball`:
`(d+1) π^{(d+1)/2} / Γ((d+1)/2+1)`; with `Γ(x+1) = xΓ(x)`. Tau Ceti: `uniformSphereMeasure_apply` in `Probability/Distributions/Uniform/Sphere/Basic`
has the same computation. `sphereArea_div`: definition, `((d-1:ℕ):ℝ) + 1 = d`, `π^{d/2}/π^{(d+1)/2} = π^{-1/2}`.

**Lemma 1** (`map_sphInner_normSurface`). Tau Ceti, `Probability/Distributions/Uniform/Sphere/Coordinate.map_eval_uniformSphereMeasure` (compiled):
for the uniform law on the sphere of `EuclideanSpace ℝ ι`, `#ι = d+1 ≥ 2`, the law of a coordinate is the image of `betaMeasure (d/2) (d/2)` under `x ↦ -1+2x`.
`normSurface d` and `uniformSphereMeasure (EuclideanSpace ℝ (Fin (d+1)))` are the same expression (`rfl` or `uniformSphereMeasure_def`).
0. Shorter: `TauCeti.Probability.map_inner_uniformSphereMeasure` in the same file gives the law of `⟪v,u⟫` for every `v`; then step 1 is not needed.
1. By rotation invariance (`exists_sphMap_eq`, `measurePreserving_sphMap`; `sphInner (T u) (T v) = sphInner u v`) one can take `v = e_0`, `sphInner u v = u 0`.
2. Image of the beta measure: density `x^{d/2-1}(1-x)^{d/2-1}/B(d/2,d/2)` on `(0,1)`; with `t = 2x-1`: `(1-t²)^{d/2-1} 2^{-(d-2)} /(2 B(d/2,d/2))`.
   Change of variables: `MeasureTheory.Measure.map` of an affine map, or test with `lintegral` (`lintegral_image_eq_lintegral_abs_deriv_mul`). `jacobiMeasure` is the
   measure `(1-t)^b(1+t)^b dt` on `(-1,1)` and `(1-t)^b (1+t)^b = (1-t²)^b` there (`Real.mul_rpow`).
3. Constant: `2^{1-d}/B(d/2,d/2) = Γ((d+1)/2)/(√π Γ(d/2)) = κ` by the duplication formula `Real.Gamma_mul_Gamma_add_half`. (Or: both sides are probability measures.)

The paper says: a particular case of the formula of Funk–Hecke.

`lintegral_sphInner`: `lintegral_map`, `lintegral_withDensity_eq_lintegral_mul`. `integral_sphInner`: `integral_map` and `integral_jacobiMeasure`; no
integrability is needed. `integrable_sphInner_iff`: `integrable_map_measure`, `integrable_jacobiMeasure_iff`; the constant `ofReal κ ≠ 0, ⊤`.

**Products.** For fixed `y`, `∫ g(⟨x,y⟩)dμ(x)` does not depend on `y`: rotation `T y = v`. `lintegral_prod_symm`/`lintegral_prod`, `μ` is a probability.
Integrability: `integrable_prod_iff'` for the function `g(⟨x,y⟩)` (measurable, `continuous_sphInner`), the inner norm integral is constant; or apply the
`lintegral` version to `‖g‖ₑ` (`hasFiniteIntegral_iff_enorm`). The Bochner version: if integrable use Fubini, if not both sides are `0`.

## Implementation notes
Lemma 1 uses `TauCeti.Probability.map_inner_uniformSphereMeasure` (item 0); the two sides are compared with `Measure.ext_of_lintegral`.
