# Referee rv1: Defs, A (Zonal), B (Kernel/*, Isotropic/Kernel), C (Dpp), H (Isotropic/Energy, Optimal)

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| `Defs.lean` | accept | – |
| A, `Zonal.lean` | accept | accept |
| B, `Kernel/Projection.lean` | accept | accept |
| B, `Kernel/Reproducing.lean` | accept, two lemmas to add (M1) | revise: M1, M2 |
| B, `Isotropic/Kernel.lean` | accept | revise: M2 |
| C, `Dpp.lean` | accept | accept |
| H, `Isotropic/Energy.lean` | accept | revise: M1, M3 |
| H, `Isotropic/Optimal.lean` | accept | accept |

**No blocker: no false or vacuous statement found.** Three majors, all in the written proofs. No existing statement has to change.

## Majors
**M1. B and H: Gegenbauer versus Jacobi, and the recurrence of Gegenbauer, are not in Tau Ceti.** Used by `isReproducingKernel_harmonicSpace_iff`,
`integral_gegenbauerPoly_mul_div`, `integralQ_eq`. B says "Gegenbauer = multiple of `jacobi b b`; Tau Ceti", H says "definition of `gegenbauer` in Tau Ceti" and
"Recurrence of Gegenbauer (Tau Ceti)". But `Polynomial.gegenbauer` is defined by the explicit sum DLMF 18.5.10, and `Polynomial/Jacobi/Gegenbauer.lean` has only coefficients,
degree, derivative, value and Taylor expansion at 1. `Analysis/SpecialFunctions/Jacobi/Gegenbauer/Norm.lean` (not compiled) is about the constants only.
*Fix*: add to `Kernel/Reproducing.lean`, after `eval_one_gegenbauerPoly` (both elaborate; checked with exact arithmetic for `d ≤ 5`, `k ≤ 5`; the first is false at `d = 0`):
```lean
/-- `C_k^{(d-1)/2} = (d-1)_k / (d/2)_k · P_k^{(d/2-1, d/2-1)}`. -/
theorem gegenbauerPoly_eq_jacobi (hd : 1 ≤ d) (k : ℕ) : gegenbauerPoly d k =
    Polynomial.C ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2)) *
      Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) k
/-- The three-term recurrence of the Gegenbauer polynomials. -/
theorem gegenbauerPoly_succ_succ (d k : ℕ) :
    Polynomial.C ((k : ℝ) + 2) * gegenbauerPoly d (k + 2) =
      Polynomial.C (2 * (k : ℝ) + d + 1) * Polynomial.X * gegenbauerPoly d (k + 1) -
        Polynomial.C ((k : ℝ) + d - 1) * gegenbauerPoly d k
```
Proof of the first: for real `λ > -1/2`, `C_k^λ = (2λ)_k/(λ+1/2)_k P_k^{(λ-1/2,λ-1/2)}` by induction on `k` for all `λ`. The derivatives agree:
`derivative_gegenbauer` gives `2λ C_k^{λ+1}`, the derivative of `P_{k+1}^{(a,a)}` is `(k+2a+2)/2 · P_k^{(a+1,a+1)}` (`Polynomial/Jacobi/Derivative.lean`), and
`(2λ)_{k+1}(2λ+k+1) = 2λ(2λ+1)(2λ+2)_k`, `(λ+1/2)_{k+1} = (λ+1/2)(λ+3/2)_k`. The values at 1 agree: `eval_one_gegenbauer`, `eval_one_jacobi`.
Second: compare coefficients (`coeff_gegenbauer`), valid for all `d`; or, for `d ≥ 1`, `jacobi_succ_succ` with `α = β` (import `Polynomial.Jacobi.Recurrence`, compiled) and the first.

**M2. B: "depends only on `⟨x,y⟩` (rotations)" is not proved by the available lemma.** Used in the reproduction proof (iii) ("invariant under the stabilizer of `e` and is
`g(⟨x,e⟩)`") and in `exists_isIsotropicCoeff` (1), (2). `exists_sphMap_eq` moves one point only; here a second point has to be fixed, or two points exchanged.
*Fix*: write this helper in B (statement elaborates) and quote it at the three places:
```lean
theorem exists_isometry_swap (x y : Sph d) :
    ∃ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      sphMap T x = y ∧ sphMap T y = x ∧ ∀ e : Sph d, sphInner x e = sphInner y e → sphMap T e = e
```
`T` = reflection in `(ℝ ∙ (x - y))ᗮ` (`Submodule.reflection_sub`, exists), an involution, and the identity if `x = y`; `⟨e, x-y⟩ = 0` gives `T e = e`.
Zonal functions: `⟨x,e⟩ = ⟨x',e⟩` gives `T x = x'`, `T e = e`. Step (1): the swap of `x` and `y` is all that is needed for `S(x,y) = S(y,x)`.

**M3. H, Lemma 3: the induction has no base row.** "One induction on `k` for all `j`" needs `Q_{0,j} = Q_{0,0}` for all `j`; the text proves only `Q_{0,0}` and `Q_{1,0}`. `Q_{0,j}` is
by symmetry the case `(j, 0)` of the claim, so the single induction is circular.
*Fix*: first the paper's Claim 1: `j = 0`, induction on `k`: `Q_{1,0} = Q_{0,0}`, and for `k ≥ 2` `kQ_{k,0} = ((2k+d-3)-(k+d-3))Q_{0,0}`. By symmetry `Q_{0,j} = Q_{0,0}`. Then
the induction on `k ≥ 1` for all `j` as written.

## Minors
1. `Isotropic/Energy.lean`, order: the proof of `integralQ_eq` uses `κQ_{0,0} = (d-1)/(d-2)`, that is `contEnergy_two`, which is declared after it. *Fix*: move `contEnergy_two` before
   `integralQ_eq` (its own proof needs only `integralQ_zero_zero`-type facts, Lemma 1 and (5)).
2. `integral_rieszEnergy_isotropic` (Theorem 5): `hgm : Measurable g` is not in the paper and follows from the rest (only the values on `[-1,1]` matter, and there
   `g(t) = K(te+√(1-t²)f, e)` with `K` measurable). *Fix*: drop `hgm`; in the proof replace `g` by `t ↦ K(γ(t), e)`, `γ` continuous (`projIcc`).
3. `integral_gegenbauerPoly_mul_div`: `k ≤ j` is right. The formula was checked for `d ≤ 5`, `k, j ≤ 4`: exact for `k ≤ j`; for `k > j` it is also true if `s` is not even, and 0/0 for even
   `s`, `k ≥ j + s/2`, as the docstring says. The sum (24) itself (expansion of `∫|K|²…` for an isotropic kernel) is not stated; say so in H or add it.
4. `Sphere/Dimension.lean`: `star_mem_harmonicSpace` and `finiteDimensional_harmonicSpace` are `private`, and B needs both (`integral_mul_eq_zero` is bilinear, without conjugate; `ℋ_l` needs an
   orthonormal basis). *Fix*: make them public.
5. B, reproduction (iii): `g` has complex coefficients, `integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt` is for real polynomials. Add: apply it to real and imaginary parts.
6. B, half sum on a great circle: shorter with the vendored `isTrig_evalSph_rot`: an even trigonometric polynomial of degree `≤ L` is a polynomial of degree `≤ L` in `cos θ`. Optional.
7. A, Lemma 1: `TauCeti.Probability.map_inner_uniformSphereMeasure` (same compiled file) gives the law of `⟪v, u⟫` for every `v`; step 1 (rotation to `e_0`) is not needed. The names of this file are
   in the namespace `TauCeti.Probability`.
8. C, `integral_sum_pairs`: `f` is not assumed measurable (true all the same). "Positive and negative parts" would need measurability; use
   `integral_sum_embedding_comp_determinantalEnsemble`, which does not. Delete the first alternative.
9. C, Chernoff: cite `integral_prod_one_add_determinantalEnsemble` (in `Ensemble`, compiled) with `g = (e^t-1)1_A`; `Count` is not needed.
10. H, Remark 5: Stolz–Cesàro is not in Mathlib; use `Asymptotics.IsLittleO.sum_range`.
11. `hd : 1 ≤ d` in `isReproducingKernel_polySpace_iff` and `isProjectionKernel_harmonicKernel`: also true for `d = 0` (`K_L(x,x) = 2`, `K_L(x,-x) = 0`, `L ≥ 1`), but the proof needs `d ≥ 1`. Keep.
12. No docstring (GUIDE_impl asks for one): `sphInner_comm`, `sphInner_self`, `sphInner_mem_Icc`, `continuous_sphInner`, `sphereArea_pos`, `sphereArea_div`, `integrable_prod_sphInner_iff`,
    `continuous_harmonicKernel`, `isProjectionKernel_harmonicKernel`, `hasTrace_harmonicKernel`, `isIsotropicCoeff_harmonicCoeff`, `isotropicKernel_harmonicCoeff`, `integralQ_zero_zero`.

## NOTEBOOK (paper, checked in the PDF)
- Confirmed: Corollary 1 needs a finite energy for some `s₀ > 0`; (24) is 0/0 for even `s`, `k ≥ j+s/2`; `Q_{1,1}`: `B(d/2, d/2+1)`, not `B(d/2,(d+1)/2)`; Claim 4: `R` already contains `Q_{0,0}`.
- New: (27) is said to be valid for `a, b > 0`, but it is used with `a = d/2-2`, which is `-1/2` for `d = 3` and `0` for `d = 4`. It holds for `a, b > -1`.
- TeX and PDF are not the same everywhere (audit, item 18): §1.2, density `det(K(x_i,x_j))_{1≤i,j≤k}` in the TeX, `≤ n` in the PDF. The PDF is right.

## What was checked
- Elaboration (`scripts/lbuild --file`): all casts in the formulas are in `ℝ`, natural subtraction only in `choose` and `sphereArea (d-1)`; `dppMeasure = determinantalEnsemble` for
  `K = ∑φ_i conj φ_i` compiles in four lines, so the bridge of C is sound (same convention of conjugation in the orthonormality hypothesis).
- Exact arithmetic with the Tau Ceti definitions of `jacobi`, `gegenbauer`: `P_L(1)` (`d = 0..5`), `h_l`, `C_k(1)`, trace `= π_L`, `sum_gegenbauerPoly_eq`, `κ`, `integral_gegenbauerPoly_mul`, `integralQ_*`,
  `contEnergy_two` (`k, l ≤ 4` or `5`). Remark 5: ratio `1.0000001` to `1.0000004` at `L = 2000`, `d = 3, 4, 5`.
- `energySum_lt_energySum`: all pairs of subsets of `{0..10}` with equal trace and (16), `d = 3, 4, 6`: 636 pairs, no failure.
- C on finite spaces (including two atoms, as `𝕊⁰`; `n = 0..4`): total mass, Proposition 1, (34), variance, Chernoff on a grid of `t`, `u`.
- By hand: junk values at `x = y` (`s = 0`, `s < 0`, `log 0`), divergent integrals (both sides `0`), `n = 0`, `k = 0`, `k > n`, `l = 0`.
- Not checked: that the Lean proofs go through, and the statements of `Special/*` used by H (rv2), except the consequence (24).
Scripts: `scratch/rv1/{a,b,c}.py`, `t.lean`, `t2.lean`.
