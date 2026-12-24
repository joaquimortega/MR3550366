/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Dpp
public import HarmonicEnsemble.Energy.Harmonic

/-!
# The variance of the smooth linear statistics

Proposition 3 of the paper.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Manifold ContDiff

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The sum of the variances of the coordinate functions, exactly. -/
theorem sum_variance_coord (hd : 1 ≤ d) (L : ℕ) :
    ∑ i, variance (linStat fun u : Sph d ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i)
        (harmonicEnsemble d L) =
      dimPoly d L * (d : ℝ) / (2 * L + d) := by
  sorry

/-- **Proposition 3**, for the functions of Lipschitz. -/
theorem variance_linStat_le_of_lipschitz (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (M : NNReal) (φ : Sph d → ℝ), LipschitzWith M φ → ∀ L : ℕ, 1 ≤ L →
      variance (linStat φ) (harmonicEnsemble d L) ≤ C * M ^ 2 * (L : ℝ) ^ (d - 1) := by
  sorry

/-- **Proposition 3**, first part: `Var(𝒳(φ)) ≲ L^{d-1}` for `φ ∈ 𝒞¹(𝕊^d)`. -/
theorem variance_linStat_le (hd : 1 ≤ d) {φ : Sph d → ℝ}
    (hφ : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) 1 φ) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      variance (linStat φ) (harmonicEnsemble d L) ≤ C * (L : ℝ) ^ (d - 1) := by
  sorry

/-- **Proposition 3**, second part: `Var(𝒳(x_i)) ∼ L^{d-1}`. -/
theorem variance_linStat_coord (hd : 1 ≤ d) (i : Fin (d + 1)) : ∃ c C : ℝ, 0 < c ∧ ∀ L : ℕ,
    1 ≤ L → variance (linStat fun u : Sph d ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i)
      (harmonicEnsemble d L) ∈ Icc (c * (L : ℝ) ^ (d - 1)) (C * (L : ℝ) ^ (d - 1)) := by
  sorry

end HarmonicEnsemble
