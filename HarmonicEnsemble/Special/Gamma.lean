/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Defs
public import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# The Gamma and digamma functions

Quotients of values of `Γ`, the digamma function on the positive axis, and the duplication formula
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

theorem Gamma_add_natCast {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + k) = (ascPochhammer ℝ k).eval x * Real.Gamma x := by
  sorry

theorem hasDerivAt_Gamma_psi {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * psi x) x := by
  sorry

theorem psi_eq_re_digamma {x : ℝ} (hx : 0 < x) : psi x = (Complex.digamma x).re := by
  sorry

theorem psi_add_one {x : ℝ} (hx : 0 < x) : psi (x + 1) = psi x + 1 / x := by
  sorry

theorem psi_add_natCast {x : ℝ} (hx : 0 < x) (n : ℕ) :
    psi (x + n) = psi x + ∑ k ∈ Finset.range n, 1 / (x + k) := by
  sorry

theorem psi_one : psi 1 = -Real.eulerMascheroniConstant := by
  sorry

theorem psi_one_half : psi (1 / 2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  sorry

theorem psi_natCast_add_one (n : ℕ) :
    psi (n + 1) = harmonic n - Real.eulerMascheroniConstant := by
  sorry

/-- `ψ₀(x) = log x - 1/(2x) + o(1/x)`; only `ψ₀(x) - log x → 0` is needed. -/
theorem tendsto_psi_sub_log : Tendsto (fun x : ℝ ↦ psi x - Real.log x) atTop (𝓝 0) := by
  sorry

/-- The duplication formula (22). -/
theorem sqrt_pi_mul_Gamma (x : ℝ) : √Real.pi * Real.Gamma x =
    2 ^ (x - 1) * Real.Gamma ((x + 1) / 2) * Real.Gamma (x / 2) := by
  sorry

end HarmonicEnsemble
