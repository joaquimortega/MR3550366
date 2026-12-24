/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Isotropic.Energy

/-!
# The harmonic kernel is optimal for `s = 2`

Theorem 7 of the paper.
-/

public section

open MeasureTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d n : ℕ}

/-- The inequality `F(b) < F(a)` of the proof of Theorem 7. -/
theorem energySum_lt_energySum (hd : 3 ≤ d) {a b : ℕ →₀ ℝ} (ha : IsIsotropicCoeff d n a)
    (hb : IsIsotropicCoeff d n b) (hab : ∀ i j, i < j → a i = 0 → 0 < a j → b i = 0)
    (hne : a ≠ b) : energySum d b < energySum d a := by
  sorry

/-- **Theorem 7.** -/
theorem integral_rieszEnergy_two_le (hd : 3 ≤ d) {a b : ℕ →₀ ℝ} (ha : IsIsotropicCoeff d n a)
    (hb : IsIsotropicCoeff d n b) (hab : ∀ i j, i < j → a i = 0 → 0 < a j → b i = 0) :
    ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d a) n ≤
        ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d b) n ∧
      (a ≠ b → ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d a) n <
        ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d b) n) := by
  sorry

/-- **Theorem 7**, last part: the harmonic kernel is optimal among the isotropic projection kernels
with `π_L` points. -/
theorem integral_rieszEnergy_two_harmonicEnsemble_lt (hd : 3 ≤ d) (L : ℕ)
    {K : Sph d → Sph d → ℂ} (hK : IsProjectionKernel K) (hn : HasTrace K (dimPoly d L))
    {g : ℝ → ℂ} (hg : ∀ x y, K x y = g (sphInner x y)) (hne : K ≠ harmonicKernel d L) :
    ∫ x, rieszEnergy 2 x ∂harmonicEnsemble d L <
      ∫ x, rieszEnergy 2 x ∂dppMeasure K (dimPoly d L) := by
  sorry

end HarmonicEnsemble
