/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Dpp
public import HarmonicEnsemble.Energy.Harmonic
public import HarmonicEnsemble.Special.JacobiBounds

/-!
# The variance of the number of points in a spherical cap

Proposition 2 of the paper.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The constant of Proposition 2, without the factor `θ^{d-1}`. -/
@[expose] noncomputable def constVar (d : ℕ) : ℝ :=
  4 / (2 ^ d * Real.pi * Real.Gamma ((d : ℝ) / 2) ^ 2)

/-- **Proposition 2**, uniformly in the radius `θ ∈ [1/L, π]`:
`Var(n_A) ≤ c_d (Lθ)^{d-1} log(Lθ) + C (Lθ)^{d-1}`, `c_d = 4 / (2^d π Γ(d/2)²)`. -/
theorem variance_countIn_cap_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ z : Sph d, ∀ θ ∈ Icc (1 / (L : ℝ)) Real.pi,
      variance (countIn (cap z θ)) (harmonicEnsemble d L) ≤
        constVar d * (L * θ) ^ (d - 1) * Real.log (L * θ) + C * (L * θ) ^ (d - 1) := by
  sorry

/-- A bound for all the caps. -/
theorem variance_countIn_cap_le_log (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
    ∀ (z : Sph d) (θ : ℝ), variance (countIn (cap z θ)) (harmonicEnsemble d L) ≤
      C * (L : ℝ) ^ (d - 1) * Real.log L := by
  sorry

/-- **Proposition 2**, as in the paper: if `θ_L → θ ∈ [0, π]` and `L θ_L → ∞`, then
`Var(n_A) ≤ (c_d θ^{d-1} + o(1)) L^{d-1} log L`. -/
theorem variance_countIn_cap_asymptotic (hd : 1 ≤ d) {θ : ℕ → ℝ} {θ₀ : ℝ}
    (hθ : ∀ L, θ L ∈ Ico 0 Real.pi) (hlim : Tendsto θ atTop (𝓝 θ₀))
    (hinf : Tendsto (fun L : ℕ ↦ L * θ L) atTop atTop)
    (z : ℕ → Sph d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, variance (countIn (cap (z L) (θ L))) (harmonicEnsemble d L) ≤
      (constVar d * θ₀ ^ (d - 1) + ε) * ((L : ℝ) ^ (d - 1) * Real.log L) := by
  sorry

end HarmonicEnsemble
