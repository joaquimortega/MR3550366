/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Zonal
public import HarmonicEnsemble.Special.Gamma
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
public import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# Integrals of products of Jacobi polynomials

The integral of [14, p. 288] of the tables, used in Lemma 2 and in Remark 3 of the paper: one factor
is expanded at `t = 1` and the other one is integrated with the formula of Saalschütz.
-/

public section

open MeasureTheory Set Filter Topology Polynomial

namespace HarmonicEnsemble

variable {d : ℕ}

/-- A terminating hypergeometric series is a finite sum. -/
theorem genHypergeometric_neg_natCast (n : ℕ) (a b : List ℝ) (z : ℝ) :
    genHypergeometric (-(n : ℝ) :: a) b z = ∑ k ∈ Finset.range (n + 1),
      ((-(n : ℝ) :: a).map fun x ↦ (ascPochhammer ℝ k).eval x).prod /
        (b.map fun x ↦ (ascPochhammer ℝ k).eval x).prod * z ^ k / k.factorial := by
  sorry

/-- The expansion of a Jacobi polynomial in powers of `(1 - X) / 2`. -/
theorem jacobi_eq_sum {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    jacobi α β n = C ((jacobi α β n).eval 1) * ∑ k ∈ Finset.range (n + 1),
      C ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + α + β + 1) /
        ((ascPochhammer ℝ k).eval (α + 1) * k.factorial)) * (C (1 / 2) * (1 - X)) ^ k := by
  sorry

/-- The expansion of a Jacobi polynomial at `t = 1`. -/
theorem eval_jacobi_eq_sum {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (t : ℝ) :
    (jacobi α β n).eval t = (jacobi α β n).eval 1 * ∑ k ∈ Finset.range (n + 1),
      (ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + α + β + 1) /
        ((ascPochhammer ℝ k).eval (α + 1) * k.factorial) * ((1 - t) / 2) ^ k := by
  sorry

/-- `∫ (1-t)^ρ (1+t)^β P_n^{(α,β)}(t) dt`. -/
theorem integral_one_sub_rpow_mul_jacobi {α β ρ : ℝ} (hα : -1 < α) (hρ : -1 < ρ) (hβ : -1 < β)
    (n : ℕ) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ ρ * (1 + t) ^ β * (jacobi α β n).eval t =
      2 ^ (β + ρ + 1) * Real.Gamma (ρ + 1) * Real.Gamma (β + n + 1) /
        (n.factorial * Real.Gamma (β + ρ + n + 2)) * (ascPochhammer ℝ n).eval (α - ρ) := by
  sorry

/-- `∫ (1-t)^ρ (1+t)^β P_m^{(γ,δ)}(t) P_n^{(α,β)}(t) dt` as a finite sum. -/
theorem integral_one_sub_rpow_mul_jacobi_mul_jacobi (δ : ℝ) {α β γ ρ : ℝ} (hα : -1 < α)
    (hρ : -1 < ρ) (hβ : -1 < β) (hγ : -1 < γ) (m n : ℕ) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ ρ * (1 + t) ^ β *
        ((jacobi γ δ m).eval t * (jacobi α β n).eval t) =
      (jacobi γ δ m).eval 1 * ∑ k ∈ Finset.range (m + 1),
        (ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval (m + γ + δ + 1) /
          ((ascPochhammer ℝ k).eval (γ + 1) * k.factorial * 2 ^ k) *
        (2 ^ (β + (ρ + k) + 1) * Real.Gamma (ρ + k + 1) * Real.Gamma (β + n + 1) /
          (n.factorial * Real.Gamma (β + (ρ + k) + n + 2)) *
            (ascPochhammer ℝ n).eval (α - (ρ + k))) := by
  sorry

/-- **Lemma 2**, second equality, without the factor `ω_{d-1} / (2^{s/2} ω_d)`. It holds for
`-2 < s < d`. -/
theorem integral_jacobiPoly_sq (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : -2 < s) (hsd : s < d) :
    ∫ t in Ioo (-1 : ℝ) 1, (jacobiPoly d L).eval t ^ 2 * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) *
        (1 + t) ^ ((d : ℝ) / 2 - 1) =
      2 ^ (d - 1 - s / 2) * constL s d L * Real.Gamma ((d - s) / 2) /
        (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2)) * hypF d L s := by
  sorry

/-- **Lemma 2**, first equality. -/
theorem integral_jacobiPoly_sq_div_dist (hd : 1 ≤ d) (L : ℕ) (s : ℝ) (v : Sph d) :
    ∫ x, (jacobiPoly d L).eval (sphInner x v) ^ 2 / dist x v ^ s ∂normSurface d =
      sphereArea (d - 1) / (2 ^ (s / 2) * sphereArea d) * ∫ t in Ioo (-1 : ℝ) 1,
        (jacobiPoly d L).eval t ^ 2 * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) *
          (1 + t) ^ ((d : ℝ) / 2 - 1) := by
  sorry

/-- **Lemma 2.** The integral of `P_L^{(1+λ,λ)}(⟨x, 𝐧⟩)² / ‖x - 𝐧‖^s`; any point can be `𝐧`. -/
theorem lemma2 (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : -2 < s) (hsd : s < d) (v : Sph d) :
    ∫ x, (jacobiPoly d L).eval (sphInner x v) ^ 2 / dist x v ^ s ∂normSurface d =
      2 ^ (d - 1 - s) * sphereArea (d - 1) * constL s d L * Real.Gamma ((d - s) / 2) /
        (sphereArea d * Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2)) *
          hypF d L s := by
  sorry

end HarmonicEnsemble
