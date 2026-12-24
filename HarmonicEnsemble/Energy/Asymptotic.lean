/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Energy.Harmonic
public import HarmonicEnsemble.Special.HypergeometricLimit

/-!
# The asymptotic expansion of the Riesz energy, `0 < s < d`

Theorem 2 and Corollary 2 of the paper.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The constant `C_{s,d}` of Theorem 2, formula (8). -/
@[expose] noncomputable def constRiesz (s : ℝ) (d : ℕ) : ℝ :=
  2 ^ (s - s / d) * contEnergy d s * (d.factorial : ℝ) ^ (-1 + s / d) *
    (d * Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma ((1 + s) / 2) * Real.Gamma (d - s / 2)) /
      (√Real.pi * Real.Gamma (1 + s / 2) * Real.Gamma (1 + (s + d) / 2))

/-- **Theorem 2.** `𝔼 E_s = V_s n² - C_{s,d} n^{1+s/d} + o(n^{1+s/d})`, `n = π_L`. -/
theorem isLittleO_integral_rieszEnergy (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    (fun L : ℕ ↦ ∫ x, rieszEnergy s x ∂harmonicEnsemble d L -
      (contEnergy d s * (dimPoly d L : ℝ) ^ 2 -
        constRiesz s d * (dimPoly d L : ℝ) ^ (1 + s / d))) =o[atTop]
      fun L ↦ (dimPoly d L : ℝ) ^ (1 + s / d) := by
  sorry

/-- The minimal energy is at most the expected energy. -/
theorem minRieszEnergy_le_integral (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : 0 < s) (hsd : s < d + 2) :
    minRieszEnergy d s (dimPoly d L) ≤ ∫ x, rieszEnergy s x ∂harmonicEnsemble d L := by
  sorry

theorem minRieszEnergy_mono (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    Monotone (minRieszEnergy d s) := by
  sorry

/-- `ℰ(s, n) / (n (n - 1))` increases with `n`. -/
theorem minRieszEnergy_mul_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) {m n : ℕ} (hmn : m ≤ n) :
    (n : ℝ) * (n - 1) * minRieszEnergy d s m ≤ (m : ℝ) * (m - 1) * minRieszEnergy d s n := by
  sorry

/-- **Corollary 2.** For all `n`, and not only for `n = π_L`,
`ℰ(s, n) ≤ V_s n² - C_{s,d} n^{1+s/d} + o(n^{1+s/d})`. The paper has `d - 1 < s < d`; the inequality
holds for `0 < s < d`. -/
theorem minRieszEnergy_le_asymptotic (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 + s / d)) ∧ ∀ n : ℕ,
      minRieszEnergy d s n ≤
        contEnergy d s * (n : ℝ) ^ 2 - constRiesz s d * (n : ℝ) ^ (1 + s / d) + r n := by
  sorry

end HarmonicEnsemble
