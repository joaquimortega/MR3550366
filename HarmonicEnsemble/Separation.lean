/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Energy.Harmonic

/-!
# The separation distance of the harmonic ensemble

Proposition 4 and Corollary 6 of the paper. The paper has the condition `t ≤ (d+6)/((2L+d)L)`, which
is too strong for Corollary 6. For `d ≥ 2` the inequality holds for all `t`; for `d = 1` it needs
one more factor.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace HarmonicEnsemble

variable {d : ℕ}

/-- **Proposition 4** for `d ≥ 2`, for all `t ≥ 0`. -/
theorem integral_closePairs_le (hd : 2 ≤ d) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (closePairs t x : ℝ) ∂harmonicEnsemble d L ≤
      L * (L + d) * (dimPoly d L : ℝ) ^ 2 * sphereArea (d - 1) /
        (2 * ((d : ℝ) + 2) ^ 2 * sphereArea d) * t ^ (d + 2) := by
  sorry

/-- **Proposition 4** for `d = 1`, with the factor `(1 - t²/4)^{-1/2}`. -/
theorem integral_closePairs_le_one (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht2 : t < 2) :
    ∫ x, (closePairs t x : ℝ) ∂harmonicEnsemble 1 L ≤
      L * (L + 1) * (dimPoly 1 L : ℝ) ^ 2 * sphereArea 0 / (2 * 3 ^ 2 * sphereArea 1) * t ^ 3 /
        √(1 - t ^ 2 / 4) := by
  sorry

/-- For `d = 1`, `L = 1` and `t = 2`, a value that the paper allows, the inequality of
**Proposition 4** is not true. For `d = 1` and `L ≥ 2` only the proof fails: no counterexample is
known. -/
theorem not_integral_closePairs_le_one :
    (2 : ℝ) ≤ (1 + 6) / ((2 * 1 + 1) * 1) ∧
      (1 : ℝ) * (1 + 1) * (dimPoly 1 1 : ℝ) ^ 2 * sphereArea 0 / (2 * 3 ^ 2 * sphereArea 1) *
        2 ^ 3 < ∫ x, (closePairs 2 x : ℝ) ∂harmonicEnsemble 1 1 := by
  sorry

/-- The constant `C_d` of Proposition 4. -/
@[expose] noncomputable def constSep (d : ℕ) : ℝ :=
  Real.Gamma (d + 1) ^ (2 / (d : ℝ)) * sphereArea (d - 1) /
    (2 ^ (1 + 2 / (d : ℝ)) * ((d : ℝ) + 2) ^ 2 * sphereArea d)

/-- **Proposition 4**, the asymptotic form of the bound. -/
theorem tendsto_constSep (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ L * (L + d) * (dimPoly d L : ℝ) ^ 2 * sphereArea (d - 1) /
        (2 * ((d : ℝ) + 2) ^ 2 * sphereArea d) / (dimPoly d L : ℝ) ^ (2 + 2 / (d : ℝ))) atTop
      (𝓝 (constSep d)) := by
  sorry

/-- **Corollary 6**, first inequality. -/
theorem measure_sepDist_le (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) (t : ℝ) :
    (harmonicEnsemble d L).real {x | sepDist x ≤ t} ≤
      ∫ x, (closePairs t x : ℝ) ∂harmonicEnsemble d L := by
  sorry

/-- **Corollary 6**, second inequality, for all `α > 0`:
`𝔼 G(α n^{-(2d+2)/(d²+2d)}, x) ≤ C_d α^{d+2} + o(1)`. -/
theorem integral_closePairs_asymptotic (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∫ x, (closePairs
        (α * (dimPoly d L : ℝ) ^ (-((2 * d + 2) / ((d : ℝ) ^ 2 + 2 * d)))) x : ℝ)
          ∂harmonicEnsemble d L ≤ constSep d * α ^ (d + 2) + ε := by
  sorry

end HarmonicEnsemble
