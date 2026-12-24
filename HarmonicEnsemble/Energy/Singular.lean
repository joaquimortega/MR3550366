/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Energy.Asymptotic

/-!
# The Riesz energy for `s = d`

Theorem 4 and Corollary 4 of the paper, with the correct constant: in formula (12) the factor
`ω_{d-1}/ω_d` multiplies all the terms.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The constant `C_{d,d}` of Theorem 4, formula (12) corrected. -/
@[expose] noncomputable def constSingular (d : ℕ) : ℝ :=
  sphereArea (d - 1) / sphereArea d *
    (1 / 2 * (Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1)) -
      Real.digamma ((d : ℝ) / 2) - 1 / d - 1 / d * Real.log (2 / d.factorial))

/-- The exact value of the expected energy for `s = d`, from the proof of Theorem 4. -/
theorem integral_rieszEnergy_self (hd : 1 ≤ d) (L : ℕ) :
    ∫ x, rieszEnergy d x ∂harmonicEnsemble d L =
      sphereArea (d - 1) / sphereArea d * (dimPoly d L : ℝ) ^ 2 *
        (deriv (hypF d L) d + (Real.digamma ((d : ℝ) / 2 + L) - Real.digamma ((d : ℝ) / 2) +
          1 / (d + 2 * L) - 1 / d)) := by
  sorry

/-- **Theorem 4**, corrected: `𝔼 E_d = ω_{d-1}/(d ω_d) n² log n + C_{d,d} n² + o(n²)`, `n = π_L`. -/
theorem isLittleO_integral_rieszEnergy_self (hd : 1 ≤ d) :
    (fun L : ℕ ↦ ∫ x, rieszEnergy d x ∂harmonicEnsemble d L -
      (sphereArea (d - 1) / (d * sphereArea d) *
          ((dimPoly d L : ℝ) ^ 2 * Real.log (dimPoly d L)) +
        constSingular d * (dimPoly d L : ℝ) ^ 2)) =o[atTop]
      fun L ↦ (dimPoly d L : ℝ) ^ 2 := by
  sorry

/-- The constant for `d = 2`. The paper has `γ - 3/8`. -/
theorem constSingular_two : constSingular 2 = Real.eulerMascheroniConstant / 2 - 1 / 8 := by
  sorry

/-- The printed constant (12) is not correct for `d = 2`: with it the difference is not `o(n²)`. -/
theorem not_isLittleO_printed_two :
    ¬ (fun L : ℕ ↦ ∫ x, rieszEnergy 2 x ∂harmonicEnsemble 2 L -
      (1 / 4 * ((dimPoly 2 L : ℝ) ^ 2 * Real.log (dimPoly 2 L)) +
        (Real.eulerMascheroniConstant - 3 / 8) * (dimPoly 2 L : ℝ) ^ 2)) =o[atTop]
      fun L ↦ (dimPoly 2 L : ℝ) ^ 2 := by
  sorry

/-- **Corollary 4**, with the correct constant. -/
theorem minRieszEnergy_self_le_asymptotic (hd : 1 ≤ d) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) ∧ ∀ n : ℕ, minRieszEnergy d d n ≤
      sphereArea (d - 1) / (d * sphereArea d) * ((n : ℝ) ^ 2 * Real.log n) +
        constSingular d * (n : ℝ) ^ 2 + r n := by
  sorry

end HarmonicEnsemble
