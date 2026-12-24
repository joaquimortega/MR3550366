/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Defs
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# The Gamma and digamma functions

Quotients of values of `Γ`, the digamma function at the integers, and the duplication formula
(22) of Legendre in the forms that the paper uses.
-/

public section

open Set Filter Topology Asymptotics

namespace HarmonicEnsemble

/-- `Γ(x + a) / Γ(x + b) = x^{a-b} (1 + O(1/x))`. -/
theorem isBigO_Gamma_div_sub (a b : ℝ) :
    (fun x : ℝ ↦ Real.Gamma (x + a) / Real.Gamma (x + b) / x ^ (a - b) - 1) =O[atTop]
      fun x : ℝ ↦ x⁻¹ := by
  sorry

/-- `Γ(L + a) / Γ(L + b) ∼ L^{a-b}`. -/
theorem tendsto_Gamma_div (a b : ℝ) :
    Tendsto (fun L : ℕ ↦ Real.Gamma (L + a) / Real.Gamma (L + b) / (L : ℝ) ^ (a - b)) atTop
      (𝓝 1) := by
  sorry

/-- `Γ(x + k) = (x)_k Γ(x)`, when `x` is not a pole. -/
theorem Gamma_add_natCast {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) (k : ℕ) :
    Real.Gamma (x + k) = (ascPochhammer ℝ k).eval x * Real.Gamma x := by
  sorry

/-- The derivative of `Γ` is `Γ ψ₀`. -/
theorem hasDerivAt_Gamma_digamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
  sorry

/-- `ψ₀(n + 1) = H_n - γ`. -/
theorem digamma_natCast_add_one (n : ℕ) :
    Real.digamma (n + 1) = harmonic n - Real.eulerMascheroniConstant := by
  sorry

/-- **Theorem 1**, last part: `C_{s,d}(L) ∼ L^s`. -/
theorem tendsto_constL_div (d : ℕ) (s : ℝ) :
    Tendsto (fun L : ℕ ↦ constL s d L / (L : ℝ) ^ s) atTop (𝓝 1) := by
  sorry

/-- The duplication formula (22). -/
theorem sqrt_pi_mul_Gamma (x : ℝ) : √Real.pi * Real.Gamma x =
    2 ^ (x - 1) * Real.Gamma ((x + 1) / 2) * Real.Gamma (x / 2) := by
  sorry

end HarmonicEnsemble
