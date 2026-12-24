/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Dpp
public import HarmonicEnsemble.Isotropic.Kernel
public import HarmonicEnsemble.Special.ContinuousEnergy
public import HarmonicEnsemble.Special.JacobiIntegral

/-!
# The energy of the isotropic processes

Theorems 5 and 6, Remark 3, Lemma 3 and Corollary 8 of the paper.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace HarmonicEnsemble

variable {d n : ℕ}

/-- **Theorem 5.** The expected energy of the process of an isotropic projection kernel. -/
theorem integral_rieszEnergy_isotropic (hd : 1 ≤ d) {K : Sph d → Sph d → ℂ}
    (hK : IsProjectionKernel K) (hn : HasTrace K n) {g : ℝ → ℂ}
    (hg : ∀ x y, K x y = g (sphInner x y)) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∫ x, rieszEnergy s x ∂dppMeasure K n = contEnergy d s * (n : ℝ) ^ 2 -
      sphereArea (d - 1) / (sphereArea d * 2 ^ (s / 2)) * ∫ t in Ioo (-1 : ℝ) 1,
        ‖g t‖ ^ 2 * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) / (1 - t) ^ (s / 2) := by
  sorry

/-- The integral of the product of two Gegenbauer polynomials in **Remark 3**, for `k ≤ j`. If `s`
is an even number the formula of the paper has no meaning for `k ≥ j + s/2`. -/
theorem integral_gegenbauerPoly_mul_div (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {k j : ℕ} (hkj : k ≤ j) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) *
        ((gegenbauerPoly d k).eval t * (gegenbauerPoly d j).eval t) =
      2 ^ (d - 1 - s / 2) * Real.Gamma ((d - s) / 2) * Real.Gamma ((d : ℝ) / 2) *
          Real.Gamma ((2 * j + s) / 2) * Real.Gamma (d - 1 + j) * Real.Gamma (d - 1 + k) /
        (Real.Gamma (j + 1) * Real.Gamma (k + 1) * Real.Gamma (s / 2) *
          Real.Gamma ((2 * d + 2 * j - s) / 2) * Real.Gamma ((d : ℝ) - 1) ^ 2) *
        genHypergeometric [-(k : ℝ), k + d - 1, (d - s) / 2, 1 - s / 2]
          [(d : ℝ) / 2, d - s / 2 + j, 1 - s / 2 - j] 1 := by
  sorry

/-- The integral `Q_{k,j}^d` of section 3.2.1. -/
@[expose] noncomputable def integralQ (d k j : ℕ) : ℝ :=
  ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ ((d : ℝ) / 2 - 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) *
    ((gegenbauerPoly d k).eval t * (gegenbauerPoly d j).eval t)

/-- `Q_{0,0} = 2^{d-2} B(d/2, d/2-1)`. -/
theorem integralQ_zero_zero (hd : 3 ≤ d) : integralQ d 0 0 =
    2 ^ ((d : ℝ) - 2) * ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) := by
  sorry

/-- **Remark 4.** `ω_{d-1}/(2 ω_d) Q_{0,0} = V_2(𝕊^d) = (d-1)/(2d-4)`. -/
theorem contEnergy_two (hd : 3 ≤ d) :
    sphereArea (d - 1) / (2 * sphereArea d) * integralQ d 0 0 = contEnergy d 2 ∧
      contEnergy d 2 = ((d : ℝ) - 1) / (2 * d - 4) := by
  sorry

/-- **Lemma 3.** -/
theorem integralQ_eq (hd : 3 ≤ d) {k j : ℕ} (hkj : k ≤ j) :
    integralQ d k j = ((d + k - 2).choose k : ℝ) * integralQ d 0 0 ∧
      integralQ d j k = ((d + k - 2).choose k : ℝ) * integralQ d 0 0 := by
  sorry

/-- The sum of Theorem 6. -/
@[expose] noncomputable def energySum (d : ℕ) (a : ℕ →₀ ℝ) : ℝ :=
  ∑ l ∈ a.support, a l * ((d + l - 2).choose l : ℝ) *
    (a l + 2 * ∑ j ∈ a.support with l < j, a j)

/-- **Theorem 6.** The expected energy for `s = 2` and `d ≥ 3`. -/
theorem integral_rieszEnergy_two (hd : 3 ≤ d) {a : ℕ →₀ ℝ} (ha : IsIsotropicCoeff d n a) :
    ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d a) n =
      contEnergy d 2 * ((n : ℝ) ^ 2 - energySum d a) := by
  sorry

/-- **Corollary 8.** -/
theorem integral_rieszEnergy_two_harmonicEnsemble (hd : 3 ≤ d) (L : ℕ) :
    ∫ x, rieszEnergy 2 x ∂harmonicEnsemble d L = contEnergy d 2 * ((dimPoly d L : ℝ) ^ 2 -
      ∑ l ∈ Finset.range (L + 1), (2 * l + d - 1) / (d - 1) * ((d + l - 2).choose l : ℝ) *
        ((2 * l + d - 1) / (d - 1) +
          2 * ∑ j ∈ Finset.Icc (l + 1) L, (2 * (j : ℝ) + d - 1) / (d - 1))) := by
  sorry

/-- **Remark 5.** The asymptotic expansion for `s = 2`, from Corollary 8. -/
theorem isLittleO_integral_rieszEnergy_two (hd : 3 ≤ d) :
    (fun L : ℕ ↦ ∫ x, rieszEnergy 2 x ∂harmonicEnsemble d L - contEnergy d 2 *
      ((dimPoly d L : ℝ) ^ 2 - 4 * (dimPoly d L : ℝ) ^ (1 + 2 / (d : ℝ)) / ((d + 2) * (d - 1)) *
        ((d.factorial : ℝ) / 2) ^ (2 / (d : ℝ)))) =o[atTop]
      fun L ↦ (dimPoly d L : ℝ) ^ (1 + 2 / (d : ℝ)) := by
  sorry

end HarmonicEnsemble
