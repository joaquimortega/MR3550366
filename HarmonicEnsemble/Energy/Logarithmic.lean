/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Energy.Harmonic
public import HarmonicEnsemble.Special.HypergeometricLimit

/-!
# The logarithmic energy of the harmonic ensemble

Theorem 3 and Corollary 3 of the paper.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace HarmonicEnsemble

variable {d : ℕ}

/-- **Theorem 3.** -/
theorem integral_logEnergy_harmonicEnsemble (hd : 1 ≤ d) (L : ℕ) :
    ∫ x, logEnergy x ∂harmonicEnsemble d L =
      (dimPoly d L : ℝ) ^ 2 * contLogEnergy d - dimPoly d L / 2 *
        (∑ k ∈ Finset.Icc 1 L, 1 / ((d : ℝ) / 2 + k) + harmonic (L + d - 1) + Real.digamma (1 / 2) -
          Real.digamma ((d : ℝ) / 2)) := by
  sorry

/-- The constant `C_d` of Corollary 3. -/
@[expose] noncomputable def constLog (d : ℕ) : ℝ :=
  1 / d * Real.log (2 / d.factorial) + Real.log 2 + Real.digamma ((d : ℝ) / 2) + 1 / d

/-- **Corollary 3.** `𝔼 E₀ = V_log n² - (1/d) n log n + C_d n + o(n)`, `n = π_L`. -/
theorem isLittleO_integral_logEnergy (hd : 1 ≤ d) :
    (fun L : ℕ ↦ ∫ x, logEnergy x ∂harmonicEnsemble d L -
      ((dimPoly d L : ℝ) ^ 2 * contLogEnergy d -
        1 / d * (dimPoly d L * Real.log (dimPoly d L)) + constLog d * dimPoly d L)) =o[atTop]
      fun L ↦ (dimPoly d L : ℝ) := by
  sorry

/-- **Corollary 3** for `d = 2`: `C_2 = 1/2 + log 2 - γ`. -/
theorem constLog_two : constLog 2 = 1 / 2 + Real.log 2 - Real.eulerMascheroniConstant := by
  sorry

/-- **Corollary 3** for `d = 1`: `C_1 = 1 - γ`. -/
theorem constLog_one : constLog 1 = 1 - Real.eulerMascheroniConstant := by
  sorry

end HarmonicEnsemble
