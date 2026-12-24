/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.CapMeasure
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure

/-!
# Integrals of zonal functions

Lemma 1 of the paper: the image of the normalized surface measure under `u ↦ ⟨u, v⟩` has the density
`(ω_{d-1} / ω_d) (1 - t²)^{d/2-1}` on `(-1, 1)`; and the area (7) of the sphere.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HarmonicEnsemble

variable {d : ℕ}

/-- `‖x - y‖² = 2 - 2⟨x, y⟩`. -/
theorem dist_sq_eq (x y : Sph d) : dist x y ^ 2 = 2 - 2 * sphInner x y := by
  sorry

/-- The scalar product is symmetric. -/
theorem sphInner_comm (x y : Sph d) : sphInner x y = sphInner y x := by
  sorry

/-- `⟨x, x⟩ = 1` on the sphere. -/
theorem sphInner_self (x : Sph d) : sphInner x x = 1 := by
  sorry

/-- `-1 ≤ ⟨x, y⟩ ≤ 1` on the sphere. -/
theorem sphInner_mem_Icc (x y : Sph d) : sphInner x y ∈ Icc (-1 : ℝ) 1 := by
  sorry

/-- `‖x - y‖^{-s} = (2 - 2⟨x, y⟩)^{-s/2}`. -/
theorem inv_dist_rpow_eq (s : ℝ) (x y : Sph d) :
    (dist x y ^ s)⁻¹ = (2 - 2 * sphInner x y) ^ (-s / 2) := by
  sorry

/-- The scalar product is continuous. -/
theorem continuous_sphInner : Continuous fun p : Sph d × Sph d ↦ sphInner p.1 p.2 := by
  sorry

/-- The area `ω_d` is positive. -/
theorem sphereArea_pos (d : ℕ) : 0 < sphereArea d := by
  sorry

/-- Formula (7): `ω_d` is the area of the sphere `𝕊^d`. -/
theorem surface_real_univ (d : ℕ) : (surface d).real univ = sphereArea d := by
  sorry

/-- `ω_{d-1} / ω_d = Γ((d+1)/2) / (√π Γ(d/2))`. -/
theorem sphereArea_div (hd : 1 ≤ d) : sphereArea (d - 1) / sphereArea d =
    Real.Gamma (((d : ℝ) + 1) / 2) / (√Real.pi * Real.Gamma ((d : ℝ) / 2)) := by
  sorry

/-- The image of the normalized surface measure under `u ↦ ⟨u, v⟩`. -/
theorem map_sphInner_normSurface (hd : 1 ≤ d) (v : Sph d) :
    (normSurface d).map (fun u ↦ sphInner u v) =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) •
        Polynomial.jacobiMeasure ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) := by
  sorry

/-- **Lemma 1**, for functions with values in `[0, ∞]`. -/
theorem lintegral_sphInner (hd : 1 ≤ d) (v : Sph d) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g (sphInner u v) ∂normSurface d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ t in Ioo (-1 : ℝ) 1, g t * ENNReal.ofReal ((1 - t ^ 2) ^ ((d : ℝ) / 2 - 1)) := by
  sorry

/-- **Lemma 1.** `∫ g(⟨u, v⟩) dμ(u) = (ω_{d-1} / ω_d) ∫_{-1}^1 g(t) (1 - t²)^{d/2-1} dt`. -/
theorem integral_sphInner (hd : 1 ≤ d) (v : Sph d) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ u, g (sphInner u v) ∂normSurface d =
      sphereArea (d - 1) / sphereArea d *
        ∫ t in Ioo (-1 : ℝ) 1, g t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) := by
  sorry

/-- Integrability of a zonal function. -/
theorem integrable_sphInner_iff (hd : 1 ≤ d) (v : Sph d) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun u ↦ g (sphInner u v)) (normSurface d) ↔
      IntegrableOn (fun t ↦ g t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1)) (Ioo (-1) 1) := by
  sorry

/-- By rotation invariance, `∬ g(⟨x, y⟩) dμ dμ = ∫ g(⟨u, v⟩) dμ(u)` for each `v`. -/
theorem lintegral_prod_sphInner (v : Sph d) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g (sphInner p.1 p.2) ∂(normSurface d).prod (normSurface d) =
      ∫⁻ u, g (sphInner u v) ∂normSurface d := by
  sorry

/-- By rotation invariance, `∬ g(⟨x, y⟩) dμ dμ = ∫ g(⟨u, v⟩) dμ(u)` for each `v`. -/
theorem integral_prod_sphInner (v : Sph d) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ p, g (sphInner p.1 p.2) ∂(normSurface d).prod (normSurface d) =
      ∫ u, g (sphInner u v) ∂normSurface d := by
  sorry

/-- By rotation invariance, `g(⟨x, y⟩)` is integrable on the product if and only if `g(⟨u, v⟩)` is
integrable for one `v`. -/
theorem integrable_prod_sphInner_iff (v : Sph d) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun p : Sph d × Sph d ↦ g (sphInner p.1 p.2))
        ((normSurface d).prod (normSurface d)) ↔
      Integrable (fun u ↦ g (sphInner u v)) (normSurface d) := by
  sorry

/-- **Lemma 1** in the variable `θ`, with `cos θ = ⟨z, x⟩`. -/
theorem lintegral_geoDist (hd : 1 ≤ d) (z : Sph d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (geoDist z x) ∂normSurface d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ θ in Ioo 0 Real.pi, f θ * ENNReal.ofReal (Real.sin θ ^ (d - 1)) := by
  sorry

/-- **Lemma 1** in the variable `θ`, for real functions. -/
theorem integral_geoDist (hd : 1 ≤ d) (z : Sph d) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f (geoDist z x) ∂normSurface d = sphereArea (d - 1) / sphereArea d *
      ∫ θ in Ioo 0 Real.pi, f θ * Real.sin θ ^ (d - 1) := by
  sorry

end HarmonicEnsemble
