/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Special.JacobiIntegral
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic

/-!
# The formulas of Mehler–Heine

Formula (3) of the paper. The first one is proved for all the Jacobi polynomials, with the expansion
at `t = 1`; the second one follows by the symmetry `P_n^{(α,β)}(-t) = (-1)^n P_n^{(β,α)}(t)`. The
factor `(-1)^L` is missing in the paper.
-/

public section

open Set Filter Topology Polynomial

namespace HarmonicEnsemble

/-- The entire function `(z/2)^{-ν} J_ν(z) = ∑ (-1)^k (z/2)^{2k} / (k! Γ(ν+k+1))`. -/
@[expose] noncomputable def besselEntire (ν : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1) ^ k * (z / 2) ^ (2 * k) / (k.factorial * (Real.Gamma (ν + k + 1) : ℂ))

/-- `J_ν(z) = (z/2)^ν · besselEntire ν z`. -/
theorem besselJ_eq (ν : ℝ) (z : ℂ) :
    Complex.besselJ ν z = (z / 2) ^ (ν : ℂ) * besselEntire ν z := by
  sorry

/-- `besselEntire ν` is an entire function. -/
theorem differentiable_besselEntire (ν : ℝ) : Differentiable ℂ (besselEntire ν) := by
  sorry

/-- The formula of Mehler–Heine at `t = 1`, locally uniformly in the complex plane. -/
theorem tendstoLocallyUniformly_jacobi {α : ℝ} (hα : -1 < α) (β : ℝ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) ↦ ((n : ℝ) ^ (-α) : ℝ) *
        aeval (Complex.cos (z / n)) (jacobi α β n))
      (besselEntire α) atTop := by
  sorry

/-- The formula of Mehler–Heine at `t = -1`. -/
theorem tendstoLocallyUniformly_jacobi_neg (α : ℝ) {β : ℝ} (hβ : -1 < β) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) ↦ (-1) ^ n * ((n : ℝ) ^ (-β) : ℝ) *
        aeval (-Complex.cos (z / n)) (jacobi α β n))
      (besselEntire β) atTop := by
  sorry

/-- The first formula of (3), for `P_L^{(1+λ,λ)}` and a real variable. -/
theorem tendsto_jacobiPoly_cos (d : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (-((d : ℝ) / 2)) * (jacobiPoly d L).eval (Real.cos (x / L)))
      atTop (𝓝 ((x / 2) ^ (-((d : ℝ) / 2)) * (Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re)) := by
  sorry

end HarmonicEnsemble
