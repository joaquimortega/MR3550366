/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Zonal
public import HarmonicEnsemble.Sphere.Dimension
public import HarmonicEnsemble.Sphere.Peak
public import TauCeti.Analysis.OrthogonalPolynomials.Jacobi

/-!
# The reproducing kernels of `ℋ_ℓ` and of `Π_L`

Section 1.3 of the paper: the dimension `h_ℓ` of `ℋ_ℓ`, the zonal harmonic
`Z_ℓ(x, y) = (2ℓ+d-1)/(d-1) C_ℓ^{(d-1)/2}(⟨x, y⟩)`, and the kernel `K_L` in terms of the Jacobi
polynomial `P_L^{(1+λ, λ)}`.
-/

public section

open MeasureTheory Set Filter Topology Module

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The dimension of the space of spherical harmonics of degree `ℓ`. For `d = 1`, `ℓ = 0` the
formula has no meaning. -/
theorem finrank_harmonicSpace_eq (hd : 1 ≤ d) (l : ℕ) (h : 2 ≤ d + l) :
    (finrank ℂ (harmonicSpace d l) : ℝ) =
      (2 * l + d - 1) / (l + d - 1) * ((l + d - 1).choose l : ℝ) := by
  sorry

/-- `h_ℓ = (2 / Γ(d)) ℓ^{d-1} + o(ℓ^{d-1})`. -/
theorem tendsto_finrank_harmonicSpace (hd : 1 ≤ d) :
    Tendsto (fun l : ℕ ↦ (finrank ℂ (harmonicSpace d l) : ℝ) / (l : ℝ) ^ (d - 1)) atTop
      (𝓝 (2 / Real.Gamma d)) := by
  sorry

/-- `P_L^{(1+λ, λ)}(1) = Γ(L + d/2 + 1) / (Γ(L + 1) Γ(d/2 + 1))`. -/
theorem eval_one_jacobiPoly_eq (d L : ℕ) : (jacobiPoly d L).eval 1 =
    Real.Gamma (L + (d : ℝ) / 2 + 1) / (Real.Gamma (L + 1) * Real.Gamma ((d : ℝ) / 2 + 1)) := by
  sorry

/-- `C_k^{(d-1)/2}(1) = binom(d+k-2, k)`. -/
theorem eval_one_gegenbauerPoly (hd : 2 ≤ d) (k : ℕ) :
    (gegenbauerPoly d k).eval 1 = ((d + k - 2).choose k : ℝ) := by
  sorry

/-- `C_k^{(d-1)/2} = (d-1)_k / (d/2)_k · P_k^{(d/2-1, d/2-1)}`. -/
theorem gegenbauerPoly_eq_jacobi (hd : 1 ≤ d) (k : ℕ) : gegenbauerPoly d k =
    Polynomial.C ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2)) *
      Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) k := by
  sorry

/-- The three-term recurrence of the Gegenbauer polynomials. -/
theorem gegenbauerPoly_succ_succ (d k : ℕ) :
    Polynomial.C ((k : ℝ) + 2) * gegenbauerPoly d (k + 2) =
      Polynomial.C (2 * (k : ℝ) + d + 1) * Polynomial.X * gegenbauerPoly d (k + 1) -
        Polynomial.C ((k : ℝ) + d - 1) * gegenbauerPoly d k := by
  sorry

/-- Two points of the sphere can be exchanged by an isometry that fixes all the points at the same
distance from both. -/
theorem exists_isometry_swap (x y : Sph d) :
    ∃ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      sphMap T x = y ∧ sphMap T y = x ∧
        ∀ e : Sph d, sphInner x e = sphInner y e → sphMap T e = e := by
  sorry

/-- The reproducing kernel of a space of functions on the sphere is unique. -/
theorem IsReproducingKernel.unique {V : Submodule ℂ C(Sph d, ℂ)} {K K' : Sph d → Sph d → ℂ}
    (h : IsReproducingKernel V K) (h' : IsReproducingKernel V K') : K = K' := by
  sorry

/-- The reproducing kernel of `Π_L` is `K_L(x, y) = π_L / binom(L+d/2, L) P_L^{(1+λ,λ)}(⟨x, y⟩)`. -/
theorem isReproducingKernel_polySpace_iff (hd : 1 ≤ d) (L : ℕ) {K : Sph d → Sph d → ℂ} :
    IsReproducingKernel (polySpace d L) K ↔ K = harmonicKernel d L := by
  sorry

/-- The reproducing kernel of `ℋ_ℓ` is `Z_ℓ(x, y) = (2ℓ+d-1)/(d-1) C_ℓ^{(d-1)/2}(⟨x, y⟩)`. -/
theorem isReproducingKernel_harmonicSpace_iff (hd : 2 ≤ d) (l : ℕ) {K : Sph d → Sph d → ℂ} :
    IsReproducingKernel (harmonicSpace d l) K ↔ K = fun x y ↦
      (((2 * l + d - 1) / (d - 1) * (gegenbauerPoly d l).eval (sphInner x y) : ℝ) : ℂ) := by
  sorry

/-- `K_L = ∑_{ℓ ≤ L} Z_ℓ`, as polynomials in `t = ⟨x, y⟩`. -/
theorem sum_gegenbauerPoly_eq (hd : 2 ≤ d) (L : ℕ) (t : ℝ) :
    ∑ l ∈ Finset.range (L + 1), (2 * l + d - 1) / (d - 1) * (gegenbauerPoly d l).eval t =
      dimPoly d L / (jacobiPoly d L).eval 1 * (jacobiPoly d L).eval t := by
  sorry

/-- `K_L(x, x) = π_L`. -/
theorem harmonicKernel_self (d L : ℕ) (x : Sph d) : harmonicKernel d L x x = dimPoly d L := by
  sorry

/-- The kernel `K_L` is continuous. -/
theorem continuous_harmonicKernel (d L : ℕ) :
    Continuous (Function.uncurry (harmonicKernel d L)) := by
  sorry

/-- `K_L` is a projection kernel. -/
theorem isProjectionKernel_harmonicKernel (hd : 1 ≤ d) (L : ℕ) :
    IsProjectionKernel (harmonicKernel d L) := by
  sorry

/-- The trace of `K_L` is `π_L`. -/
theorem hasTrace_harmonicKernel (d L : ℕ) : HasTrace (harmonicKernel d L) (dimPoly d L) := by
  sorry

/-- The Gegenbauer polynomials are orthogonal for `(1 - t²)^{d/2-1}`, with the norm of the zonal
harmonics: `(ω_{d-1}/ω_d) ∫ Z_k Z_l (1 - t²)^{d/2-1} dt = δ_{kl} Z_k(1)`. -/
theorem integral_gegenbauerPoly_mul (hd : 2 ≤ d) (k l : ℕ) :
    sphereArea (d - 1) / sphereArea d * ∫ t in Ioo (-1 : ℝ) 1,
      (gegenbauerPoly d k).eval t * (gegenbauerPoly d l).eval t *
        (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) =
      if k = l then (d - 1) / (2 * k + d - 1) * ((d + k - 2).choose k : ℝ) else 0 := by
  sorry

end HarmonicEnsemble
