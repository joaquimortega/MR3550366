/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Special.HypergeometricLimit
public import HarmonicEnsemble.Special.JacobiBounds
public import HarmonicEnsemble.Special.MehlerHeine

/-!
# The limit of the integral as an integral of Bessel functions

Proposition 6 of the paper. The first equality is proved with the formulas of Mehler–Heine near the
end points and with the bound of Szegő in the middle. The value of the limit comes from Corollary 7,
and the comparison of the two limits gives the integral `∫ J_{1+λ}(x)² x^{-1-s} dx` that the paper
takes from the tables.
-/

public section

open MeasureTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The integral in the limit is finite. -/
theorem integrableOn_besselJ_sq_div (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    IntegrableOn (fun x : ℝ ↦ (Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re ^ 2 / x ^ (1 + s))
      (Ioi 0) := by
  sorry

/-- **Proposition 6**, first equality. -/
theorem tendsto_integral_jacobiPoly_sq_besselJ (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Tendsto (fun L : ℕ ↦ 1 / (L : ℝ) ^ s * ∫ t in Ioo (-1 : ℝ) 1,
        (jacobiPoly d L).eval t ^ 2 * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) *
          (1 + t) ^ ((d : ℝ) / 2 - 1)) atTop
      (𝓝 (2 ^ (s / 2 + d) *
        ∫ x in Ioi (0 : ℝ), (Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re ^ 2 / x ^ (1 + s))) := by
  sorry

/-- **Proposition 6**, the value of the limit. -/
theorem tendsto_integral_jacobiPoly_sq (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Tendsto (fun L : ℕ ↦ 1 / (L : ℝ) ^ s * ∫ t in Ioo (-1 : ℝ) 1,
        (jacobiPoly d L).eval t ^ 2 * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) *
          (1 + t) ^ ((d : ℝ) / 2 - 1)) atTop
      (𝓝 (2 ^ (d + s / 2 - 1) * (Real.Gamma ((d - s) / 2) * Real.Gamma ((1 + s) / 2)) /
        (√Real.pi * Real.Gamma (1 + s / 2) * Real.Gamma (1 + (s + d) / 2)))) := by
  sorry

/-- **Proposition 6**, second equality: the integral of the tables. -/
theorem integral_besselJ_sq_div (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    2 ^ (s / 2 + d) *
        ∫ x in Ioi (0 : ℝ), (Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re ^ 2 / x ^ (1 + s) =
      2 ^ (s / 2 - 1) * Real.Gamma ((d - s) / 2) /
        (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2)) *
          genHypergeometric [((d : ℝ) - s) / 2, ((d : ℝ) + 1) / 2] [(d : ℝ) + 1] 1 := by
  sorry

/-- **Proposition 6**, third equality. -/
theorem genHypergeometric_besselJ_eq (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    2 ^ (s / 2 - 1) * Real.Gamma ((d - s) / 2) /
        (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2)) *
          genHypergeometric [((d : ℝ) - s) / 2, ((d : ℝ) + 1) / 2] [(d : ℝ) + 1] 1 =
      2 ^ (d + s / 2 - 1) * (Real.Gamma ((d - s) / 2) * Real.Gamma ((1 + s) / 2)) /
        (√Real.pi * Real.Gamma (1 + s / 2) * Real.Gamma (1 + (s + d) / 2)) := by
  sorry

end HarmonicEnsemble
