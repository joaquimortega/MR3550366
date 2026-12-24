/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Zonal
public import HarmonicEnsemble.Special.Gamma

/-!
# The continuous energies of the sphere

Formulas (5), (6) and (11) of the paper, and the value of `V_log(𝕊^d)`.
-/

public section

open MeasureTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

theorem integrable_inv_dist_rpow (hd : 1 ≤ d) {s : ℝ} (hs : s < d) (v : Sph d) :
    Integrable (fun x ↦ (dist x v ^ s)⁻¹) (normSurface d) := by
  sorry

/-- By rotation invariance `V_s(𝕊^d) = ∫ ‖x - v‖^{-s} dμ(x)` for each `v`. -/
theorem integral_inv_dist_rpow (hd : 1 ≤ d) (s : ℝ) (v : Sph d) :
    ∫ x, (dist x v ^ s)⁻¹ ∂normSurface d = contEnergy d s := by
  sorry

/-- Formula (5). -/
theorem contEnergy_eq (hd : 1 ≤ d) {s : ℝ} (hs : s < d) : contEnergy d s =
    2 ^ (d - s - 1) * (Real.Gamma (((d : ℝ) + 1) / 2) * Real.Gamma ((d - s) / 2)) /
      (√Real.pi * Real.Gamma (d - s / 2)) := by
  sorry

/-- Formula (6), with `λ = (d - 2) / 2`. -/
theorem contEnergy_eq_beta (hd : 1 ≤ d) {s : ℝ} (hs : s < d) : contEnergy d s =
    sphereArea (d - 1) * 2 ^ (d - s - 1) / sphereArea d *
      ProbabilityTheory.beta (((d : ℝ) - 2) / 2 + 1) (((d : ℝ) - 2) / 2 + 1 - s / 2) := by
  sorry

/-- The continuous logarithmic energy. -/
theorem contLogEnergy_eq (hd : 1 ≤ d) :
    contLogEnergy d = 1 / 2 * (Real.digamma d - Real.digamma ((d : ℝ) / 2)) - Real.log 2 := by
  sorry

/-- The continuous logarithmic energy of the circle is `0`. -/
theorem contLogEnergy_one : contLogEnergy 1 = 0 := by
  sorry

/-- Formula (11): `V_log(𝕊^d)` is the derivative of `V_s(𝕊^d)` at `s = 0`. -/
theorem hasDerivAt_contEnergy (hd : 1 ≤ d) : HasDerivAt (contEnergy d) (contLogEnergy d) 0 := by
  sorry

/-- `V_s(𝕊^d)` has a simple pole at `s = d` with residue `-ω_{d-1}/ω_d`. -/
theorem tendsto_contEnergy_mul_sub (hd : 1 ≤ d) :
    Tendsto (fun s ↦ contEnergy d s * (s - d)) (𝓝[<] (d : ℝ))
      (𝓝 (-(sphereArea (d - 1) / sphereArea d))) := by
  sorry

end HarmonicEnsemble
