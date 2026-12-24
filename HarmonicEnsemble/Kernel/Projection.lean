/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.CapMeasure

/-!
# Projection kernels with finite trace

A projection kernel `K` with trace `n` is `K(x, y) = ∑_{i < n} φ_i(x) conj φ_i(y)` for an
orthonormal system `φ_1, …, φ_n`; in particular the trace is an integer.
-/

public section

open MeasureTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d n : ℕ} {K : Sph d → Sph d → ℂ}

/-- A projection kernel with trace `n` is the kernel of an orthonormal system of `n` functions. The
identity holds at every point. -/
theorem IsProjectionKernel.exists_orthonormal (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    ∃ φ : Fin n → Sph d → ℂ, (∀ i, Measurable (φ i)) ∧ (∀ i, MemLp (φ i) 2 (normSurface d)) ∧
      (∀ i j, ∫ x, φ i x * star (φ j x) ∂normSurface d = if i = j then 1 else 0) ∧
      ∀ x y, K x y = ∑ i, φ i x * star (φ i y) := by
  sorry

/-- The kernel of a finite orthonormal system is a projection kernel. -/
theorem isProjectionKernel_of_orthonormal {φ : Fin n → Sph d → ℂ} (hm : ∀ i, Measurable (φ i))
    (hφ : ∀ i, MemLp (φ i) 2 (normSurface d))
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂normSurface d = if i = j then 1 else 0) :
    IsProjectionKernel (fun x y ↦ ∑ i, φ i x * star (φ i y)) ∧
      HasTrace (fun x y ↦ ∑ i, φ i x * star (φ i y)) n := by
  sorry

/-- The diagonal of a projection kernel is real and nonnegative. -/
theorem IsProjectionKernel.apply_self_nonneg (hK : IsProjectionKernel K) (x : Sph d) :
    0 ≤ (K x x).re ∧ (K x x).im = 0 := by
  sorry

/-- `|K(x, y)|² ≤ K(x, x) K(y, y)`. -/
theorem IsProjectionKernel.norm_sq_le (hK : IsProjectionKernel K) (x y : Sph d) :
    ‖K x y‖ ^ 2 ≤ (K x x).re * (K y y).re := by
  sorry

end HarmonicEnsemble
