/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Dpp
public import HarmonicEnsemble.Kernel.Reproducing
public import HarmonicEnsemble.Special.ContinuousEnergy
public import HarmonicEnsemble.Special.JacobiBounds
public import HarmonicEnsemble.Special.JacobiIntegral

/-!
# The Riesz energy of the harmonic ensemble

Theorem 1 of the paper. The number of points is `n = π_L = dimPoly d L`.
-/

public section

open MeasureTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

instance isProbabilityMeasure_harmonicEnsemble (d L : ℕ) [NeZero d] :
    IsProbabilityMeasure (harmonicEnsemble d L) := by
  sorry

/-- `ρ₂(x, y) = π_L² (1 - P_L(⟨x, y⟩)² / P_L(1)²)` for the harmonic ensemble. -/
theorem intensityTwo_harmonicKernel (d L : ℕ) (p : Sph d × Sph d) :
    intensityTwo (harmonicKernel d L) p = (dimPoly d L : ℝ) ^ 2 *
      (1 - (jacobiPoly d L).eval (sphInner p.1 p.2) ^ 2 / (jacobiPoly d L).eval 1 ^ 2) := by
  sorry

/-- **Theorem 1**, first part: the expected energy is finite if and only if `s < d + 2`. For
`L = 0` there is only one point and the energy is `0`. -/
theorem lintegral_rieszEnergy_lt_top_iff (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (rieszEnergy s x) ∂harmonicEnsemble d L < ⊤ ↔ s < d + 2 := by
  sorry

theorem integrable_rieszEnergy_harmonicEnsemble (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : s < d + 2) :
    Integrable (rieszEnergy s) (harmonicEnsemble d L) := by
  sorry

/-- The expected energy, before the evaluation of the integral. -/
theorem integral_rieszEnergy_harmonicEnsemble_eq_sub (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hsd : s < d) :
    ∫ x, rieszEnergy s x ∂harmonicEnsemble d L =
      (dimPoly d L : ℝ) ^ 2 * contEnergy d s -
        (dimPoly d L : ℝ) ^ 2 * sphereArea (d - 1) /
          ((jacobiPoly d L).eval 1 ^ 2 * (2 ^ (s / 2) * sphereArea d)) *
            ∫ t in Ioo (-1 : ℝ) 1, (jacobiPoly d L).eval t ^ 2 *
              (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) := by
  sorry

/-- **Theorem 1**, the formula. It holds for `-2 < s < d`. -/
theorem integral_rieszEnergy_harmonicEnsemble (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : -2 < s)
    (hsd : s < d) :
    ∫ x, rieszEnergy s x ∂harmonicEnsemble d L =
      (dimPoly d L : ℝ) ^ 2 * contEnergy d s -
        2 ^ (d - 1 - s) * sphereArea (d - 1) * (dimPoly d L : ℝ) ^ 2 /
            ((jacobiPoly d L).eval 1 ^ 2 * sphereArea d) *
          (Real.Gamma ((d - s) / 2) /
            (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2))) *
          constL s d L * hypF d L s := by
  sorry

/-- **Theorem 1**, last part: `C_{s,d}(L) ∼ L^s`. -/
theorem tendsto_constL_div (d : ℕ) (s : ℝ) :
    Tendsto (fun L : ℕ ↦ constL s d L / (L : ℝ) ^ s) atTop (𝓝 1) := by
  sorry

end HarmonicEnsemble
