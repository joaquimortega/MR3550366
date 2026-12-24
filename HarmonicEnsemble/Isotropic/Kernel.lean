/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Kernel.Projection
public import HarmonicEnsemble.Kernel.Reproducing
public import HarmonicEnsemble.Sphere.CapMeasure
public import HarmonicEnsemble.Sphere.Harmonics

/-!
# Isotropic projection kernels

Section 1.4 of the paper: the projection kernels with `n` points that only depend on `⟨x, y⟩` are
the kernels `∑ a_k C_k^{(d-1)/2}(⟨x, y⟩)` with the conditions (14) and (15). The paper refers to the
theorem of Schoenberg.
-/

public section

open MeasureTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d n : ℕ}

/-- The coefficients of the harmonic kernel: `a_k = (2k+d-1)/(d-1)` for `k ≤ L`. -/
@[expose] noncomputable def harmonicCoeff (d L : ℕ) : ℕ →₀ ℝ :=
  Finsupp.indicator (Finset.range (L + 1)) fun k _ ↦ (2 * (k : ℝ) + d - 1) / (d - 1)

/-- The coefficients of the harmonic kernel satisfy (14) and (15) with `n = π_L`. -/
theorem isIsotropicCoeff_harmonicCoeff (hd : 2 ≤ d) (L : ℕ) :
    IsIsotropicCoeff d (dimPoly d L) (harmonicCoeff d L) := by
  sorry

/-- The kernel with the coefficients `harmonicCoeff d L` is `K_L`. -/
theorem isotropicKernel_harmonicCoeff (hd : 2 ≤ d) (L : ℕ) :
    isotropicKernel d (harmonicCoeff d L) = harmonicKernel d L := by
  sorry

/-- The conditions (14) and (15) give a projection kernel with trace `n`. -/
theorem IsIsotropicCoeff.isProjectionKernel (hd : 2 ≤ d) {a : ℕ →₀ ℝ}
    (ha : IsIsotropicCoeff d n a) :
    IsProjectionKernel (isotropicKernel d a) ∧ HasTrace (isotropicKernel d a) n := by
  sorry

/-- An isotropic projection kernel with trace `n` has the form (13), with (14) and (15). -/
theorem IsProjectionKernel.exists_isIsotropicCoeff (hd : 2 ≤ d) {K : Sph d → Sph d → ℂ}
    (hK : IsProjectionKernel K) (hn : HasTrace K n) {g : ℝ → ℂ}
    (hg : ∀ x y, K x y = g (sphInner x y)) :
    ∃ a : ℕ →₀ ℝ, IsIsotropicCoeff d n a ∧ K = isotropicKernel d a := by
  sorry

/-- The process of an isotropic kernel is invariant under the isometries of the sphere. -/
theorem map_dppMeasure_isometry {K : Sph d → Sph d → ℂ} {g : ℝ → ℂ}
    (hg : ∀ x y, K x y = g (sphInner x y)) (hK : Measurable (Function.uncurry K))
    (U : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (dppMeasure K n).map (fun x i ↦
      (sphMap U (x i))) = dppMeasure K n := by
  sorry

end HarmonicEnsemble
