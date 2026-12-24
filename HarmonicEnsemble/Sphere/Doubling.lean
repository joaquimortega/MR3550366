/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Measures.DoublingIntegrals
public import HarmonicEnsemble.Defs

/-!
# Doubling measures on a metric space (M02)

General facts on measures `μ` with `μ(B(x, 2r)) ≤ D μ(B(x, r))` for all balls of the metric: the
upper bound in inequality (4) of J. Marzo and J. Ortega-Cerdà, *Equivalent norms for polynomials on
the sphere*, its consequences for balls with different centres, and two forms of Schur's test.
The constants depend only on `D`.

The proofs iterate the doubling inequality (`AnalysisToolkit.measure_ball_le_pow`), and the test
for the polynomial kernel decomposes the space into dyadic balls
(`AnalysisToolkit.lintegral_one_add_dist_div_rpow_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace HarmonicEnsemble

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- `μ` is doubling with constant `D` for the balls of the metric of `X`. -/
def MDoubling (D : ℝ≥0) (μ : Measure X) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r → μ (ball x (2 * r)) ≤ D * μ (ball x r)

/-- Iterated doubling: `μ(B(x, s)) ≤ D^k μ(B(x, t))` if `s ≤ 2^k t`. -/
theorem MDoubling.measure_ball_le (h : MDoubling D μ) (x : X) {s t : ℝ} (k : ℕ)
    (hst : s ≤ 2 ^ k * t) : μ (ball x s) ≤ (D : ℝ≥0∞) ^ k * μ (ball x t) := by
  refine AnalysisToolkit.measure_ball_le_pow (R := max s 1) (fun y r _ ↦ ?_) x k hst
    (by linarith [le_max_left s 1, le_max_right s 1])
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
  · exact h y r hr

/-- Iterated doubling for balls with different centres:
`μ(B(y, s)) ≤ D^k μ(B(x, t))` if `d(x, y) + s ≤ 2^k t`. -/
theorem MDoubling.measure_ball_le_of_dist (h : MDoubling D μ) {x y : X} {s t : ℝ}
    (k : ℕ) (hst : dist x y + s ≤ 2 ^ k * t) :
    μ (ball y s) ≤ (D : ℝ≥0∞) ^ k * μ (ball x t) := by
  refine (measure_mono (ball_subset_ball' ?_)).trans (h.measure_ball_le x k hst)
  rw [dist_comm]; linarith

/-- A doubling measure with constant `D` is doubling with every constant `D' ≥ D`. -/
theorem MDoubling.mono (h : MDoubling D μ) {D' : ℝ≥0} (hD : D ≤ D') : MDoubling D' μ := fun x r hr ↦
  (h x r hr).trans (by gcongr)

/-- A power bound in `ℝ` for two elements of `ℝ≥0`, read in `ℝ≥0∞`. -/
theorem coe_pow_le_coe_mul_ofReal {a b : ℝ≥0} {n : ℕ} {y : ℝ} (h : (a : ℝ) ^ n ≤ b * y) :
    (a : ℝ≥0∞) ^ n ≤ b * ENNReal.ofReal y := by
  rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
    ← ENNReal.ofReal_pow a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h

/-- **Comparison of balls of the same radius**: polynomial growth in the distance of the
centres. -/
theorem exists_measure_ball_le_pow_dist (D : ℝ≥0) : ∃ (m : ℕ) (A : ℝ≥0), ∀ (μ : Measure X),
    MDoubling D μ → ∀ (x y : X) (s : ℝ), 0 < s →
      μ (ball x s) ≤ A * ENNReal.ofReal ((1 + dist x y / s) ^ m) * μ (ball y s) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (D : ℝ) one_lt_two
  refine ⟨m, 2 ^ m, fun μ h x y s hs ↦ ?_⟩
  set t := dist x y / s with ht
  have ht0 : 0 ≤ t := by positivity
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ 1 + t) one_lt_two
  have hxy : dist y x + s ≤ 2 ^ (n + 1) * s := by
    have e : dist y x = t * s := by rw [ht, div_mul_cancel₀ _ hs.ne', dist_comm]
    rw [e]
    nlinarith
  have hD : (D : ℝ) ^ (n + 1) ≤ ((2 ^ m : ℝ≥0) : ℝ) * (1 + t) ^ m := by
    push_cast
    calc (D : ℝ) ^ (n + 1) ≤ ((2 : ℝ) ^ m) ^ (n + 1) := by gcongr
      _ = (2 ^ (n + 1)) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 * (1 + t)) ^ m := by
        rw [pow_succ']
        gcongr
      _ = 2 ^ m * (1 + t) ^ m := mul_pow _ _ _
  exact (h.measure_ball_le_of_dist (n + 1) hxy).trans
    (by gcongr; exact coe_pow_le_coe_mul_ofReal hD)

end HarmonicEnsemble
