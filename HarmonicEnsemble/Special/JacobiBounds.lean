/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Kernel.Reproducing
public import HarmonicEnsemble.Special.Gamma
public import HarmonicEnsemble.Sphere.Jacobi.Sonin

/-!
# Estimates of Jacobi polynomials

Lemma 4 of the paper, the bounds of Szegő, and the mean value of `P_L^{(1+λ,λ)}(cos θ)²`, which is
the part of the asymptotic formula (2) that the paper uses.
-/

public section

open MeasureTheory Set Filter Topology Polynomial Asymptotics

namespace HarmonicEnsemble

variable {d : ℕ}

/-- **Lemma 4**, the lower bound. It holds for `0 ≤ s ≤ 2`. -/
theorem le_eval_one_sub_jacobiPoly (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    1 - (L ^ 2 + L * d) / (d + 2) * s ≤
      (jacobiPoly d L).eval (1 - s) / (jacobiPoly d L).eval 1 := by
  sorry

/-- **Lemma 4**, the upper bound. The constant depends on `d` and `L`. -/
theorem eval_one_sub_jacobiPoly_le (hd : 1 ≤ d) (L : ℕ) : ∃ k₀ : ℝ, 0 < k₀ ∧
    ∀ s ∈ Icc (0 : ℝ) 2, (jacobiPoly d L).eval (1 - s) / (jacobiPoly d L).eval 1 ≤
      1 - (L ^ 2 + L * d) / (d + 2) * s + k₀ * s ^ 2 := by
  sorry

/-- **Lemma 4**, last part, the upper bound. -/
theorem one_sub_sq_jacobiPoly_le (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    1 - (jacobiPoly d L).eval (1 - s) ^ 2 / (jacobiPoly d L).eval 1 ^ 2 ≤
      2 * (L ^ 2 + L * d) / (d + 2) * s := by
  sorry

/-- **Lemma 4**, last part, the lower bound. -/
theorem le_one_sub_sq_jacobiPoly (hd : 1 ≤ d) (L : ℕ) : ∃ k₀ : ℝ, 0 < k₀ ∧
    ∀ s ∈ Icc (0 : ℝ) 2, 2 * (L ^ 2 + L * d) / (d + 2) * s - k₀ * s ^ 2 ≤
      1 - (jacobiPoly d L).eval (1 - s) ^ 2 / (jacobiPoly d L).eval 1 ^ 2 := by
  sorry

/-- The function `u(θ) = sin(θ/2)^{(d+1)/2} cos(θ/2)^{(d-1)/2} P_L^{(1+λ,λ)}(cos θ)`. -/
@[expose] noncomputable def jacobiU (d L : ℕ) (θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ (((d : ℝ) + 1) / 2) * Real.cos (θ / 2) ^ (((d : ℝ) - 1) / 2) *
    (jacobiPoly d L).eval (Real.cos θ)

/-- The bound of Szegő: `|u| ≤ C / √L`. -/
theorem abs_jacobiU_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ θ ∈ Icc 0 Real.pi,
    |jacobiU d L θ| ≤ C / √L := by
  sorry

/-- Near `t = 1`: `|P_L(cos θ)| ≤ C L^{d/2}`. -/
theorem abs_eval_jacobiPoly_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    ∀ t ∈ Icc (-1 : ℝ) 1, |(jacobiPoly d L).eval t| ≤ C * (L : ℝ) ^ ((d : ℝ) / 2) := by
  sorry

/-- Near `t = -1`: `|P_L(t)| ≤ C L^{d/2-1}` for `d ≥ 2`; for `d = 1` the bound is `C`. -/
theorem abs_eval_jacobiPoly_le_of_nonpos (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    ∀ t ∈ Icc (-1 : ℝ) 0,
      |(jacobiPoly d L).eval t| ≤ C * (L : ℝ) ^ (max ((d : ℝ) / 2 - 1) 0) := by
  sorry

/-- The norm of `P_L^{(1+λ,λ)}`: `∫₀^π u² = Γ(L+d/2+1) Γ(L+d/2) / ((2L+d) L! Γ(L+d))`. -/
theorem integral_jacobiU_sq (hd : 1 ≤ d) (L : ℕ) : ∫ θ in (0 : ℝ)..Real.pi, jacobiU d L θ ^ 2 =
    Real.Gamma (L + (d : ℝ) / 2 + 1) * Real.Gamma (L + (d : ℝ) / 2) /
      ((2 * L + d) * (L.factorial * Real.Gamma (L + d))) := by
  sorry

/-- The consequence of (2) that is used for the variance: the mean value of `u²` is `1/(2πL)`.
For `θ ∈ [1/L, π/2]`,
`∫_θ^{π-1/L} u(t)² / sin²(t/2) dt ≤ (1/(πL)) cot(θ/2) + C (1/(Lθ)² + log (L+1)/(L² θ))`. -/
theorem integral_jacobiU_sq_div_sin_sq_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
    ∀ θ ∈ Icc (1 / (L : ℝ)) (Real.pi - 1 / L),
      ∫ t in θ..(Real.pi - 1 / L), jacobiU d L t ^ 2 / Real.sin (t / 2) ^ 2 ≤
        1 / (Real.pi * L) * (Real.cos (θ / 2) / Real.sin (θ / 2)) +
          C * (1 / (L * θ) ^ 2 + Real.log L / (L ^ 2 * θ)) := by
  sorry

end HarmonicEnsemble
