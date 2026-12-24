/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Linear.CapVariance

/-!
# The spherical cap discrepancy of the harmonic ensemble

Corollary 5 of the paper.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- **Corollary 5.** For each `M > 0` there is `C` such that
`𝔻(x) ≤ C L^{-(d+1)/2} log L` with probability at least `1 - n^{-M}`, `n = π_L`. -/
theorem measure_capDiscrepancy_gt_le (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      harmonicEnsemble d L
          {x | C * ((L : ℝ) ^ (-(((d : ℝ) + 1) / 2)) * Real.log L) < capDiscrepancy x} ≤
        ENNReal.ofReal ((dimPoly d L : ℝ) ^ (-M)) := by
  sorry

/-- **Corollary 5** in terms of `n = π_L`: `𝔻(x) ≤ C n^{-(1 + 1/d)/2} log n`. -/
theorem measure_capDiscrepancy_gt_le_dimPoly (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      harmonicEnsemble d L
          {x | C * ((dimPoly d L : ℝ) ^ (-(1 / 2 * (1 + 1 / (d : ℝ)))) *
            Real.log (dimPoly d L)) < capDiscrepancy x} ≤
        ENNReal.ofReal ((dimPoly d L : ℝ) ^ (-M)) := by
  sorry

end HarmonicEnsemble
