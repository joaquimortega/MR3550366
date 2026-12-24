/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Kernel.Projection
public import HarmonicEnsemble.Zonal
public import TauCeti.Probability.Determinantal.LinearStatistic

/-!
# The determinantal process of a projection kernel

Proposition 1, Corollary 1 and formula (34) of the paper, and an inequality of Chernoff type for the
number of points in a set. The theory of finite determinantal ensembles is in Tau Ceti.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace HarmonicEnsemble

variable {d n : ℕ} {K : Sph d → Sph d → ℂ}

/-- The second joint intensity `ρ₂(x, y) = K(x, x) K(y, y) - |K(x, y)|²`. -/
@[expose] noncomputable def intensityTwo (K : Sph d → Sph d → ℂ) (p : Sph d × Sph d) : ℝ :=
  (K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2

/-- **Proposition 1**, first part: a projection kernel of trace `n` defines a process with `n`
points. -/
theorem isProbabilityMeasure_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    IsProbabilityMeasure (dppMeasure K n) := by
  sorry

/-- The joint intensities of the process are `ρ_k = det (K(x_i, x_j))`: for disjoint sets
`D_1, …, D_k`, `𝔼[𝒳(D_1) ⋯ 𝒳(D_k)] = ∫_{D_1 × ⋯ × D_k} det (K(x_i, x_j)) dμ ⋯ dμ`. -/
theorem lintegral_prod_card_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n) {k : ℕ}
    {D : Fin k → Set (Sph d)} (hD : ∀ i, MeasurableSet (D i))
    (hdisj : Pairwise fun i j ↦ Disjoint (D i) (D j)) :
    ∫⁻ x, ∏ i, (Nat.card {j // x j ∈ D i} : ℝ≥0∞) ∂dppMeasure K n =
      ∫⁻ y in univ.pi D, ENNReal.ofReal (Matrix.of fun i j ↦ K (y i) (y j)).det.re
        ∂Measure.pi fun _ ↦ normSurface d := by
  sorry

/-- Almost surely the points are different. -/
theorem ae_injective_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    ∀ᵐ x ∂dppMeasure K n, Function.Injective x := by
  sorry

/-- **Proposition 1**, second part, for functions with values in `[0, ∞]`. -/
theorem lintegral_sum_pairs_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {f : Sph d × Sph d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∑ i, ∑ j with j ≠ i, f (x i, x j) ∂dppMeasure K n =
      ∫⁻ p, ENNReal.ofReal (intensityTwo K p) * f p ∂(normSurface d).prod (normSurface d) := by
  sorry

/-- **Proposition 1**, second part, for real functions. -/
theorem integral_sum_pairs_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {f : Sph d × Sph d → ℝ}
    (hf : Integrable (fun p ↦ intensityTwo K p * f p) ((normSurface d).prod (normSurface d))) :
    ∫ x, ∑ i, ∑ j with j ≠ i, f (x i, x j) ∂dppMeasure K n =
      ∫ p, intensityTwo K p * f p ∂(normSurface d).prod (normSurface d) := by
  sorry

/-- **Corollary 1**, the Riesz energy. If one of the integrals diverges, the other one also does,
and both are `0` by convention. -/
theorem integral_rieszEnergy_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n) (s : ℝ) :
    ∫ x, rieszEnergy s x ∂dppMeasure K n =
      ∫ p, intensityTwo K p / dist p.1 p.2 ^ s ∂(normSurface d).prod (normSurface d) := by
  sorry

/-- **Corollary 1**, the logarithmic energy. -/
theorem integral_logEnergy_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    ∫ x, logEnergy x ∂dppMeasure K n =
      ∫ p, intensityTwo K p * Real.log (dist p.1 p.2)⁻¹
        ∂(normSurface d).prod (normSurface d) := by
  sorry

/-- **Corollary 1**, last part: `𝔼 E₀ = g'(0)` for `g(s) = 𝔼 E_s`. The paper does not say that the
energy `g(s₀)` has to be finite for some `s₀ > 0`; this holds for bounded kernels. -/
theorem hasDerivAt_integral_rieszEnergy (hK : IsProjectionKernel K) (hn : HasTrace K n) {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hfin : Integrable (fun p ↦ intensityTwo K p / dist p.1 p.2 ^ s₀)
      ((normSurface d).prod (normSurface d))) :
    HasDerivAt (fun s ↦ ∫ x, rieszEnergy s x ∂dppMeasure K n)
      (∫ x, logEnergy x ∂dppMeasure K n) 0 := by
  sorry

/-- The expectation of a linear statistic. -/
theorem integral_linStat_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {φ : Sph d → ℂ} (hφ : Integrable (fun x ↦ K x x * φ x) (normSurface d)) :
    ∫ x, linStat φ x ∂dppMeasure K n = ∫ x, K x x * φ x ∂normSurface d := by
  sorry

/-- Formula (34): `Cov(𝒳(f), 𝒳(g)) = ½ ∬ (f(x) - f(y)) (g(x) - g(y)) |K(x, y)|² dμ dμ` for bounded
`f`, `g`. -/
theorem covariance_linStat_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {f g : Sph d → ℝ} (hf : Measurable f) (hg : Measurable g) {M : ℝ} (hfM : ∀ x, |f x| ≤ M)
    (hgM : ∀ x, |g x| ≤ M) :
    cov[linStat f, linStat g; dppMeasure K n] =
      1 / 2 * ∫ p : Sph d × Sph d, (f p.1 - f p.2) * (g p.1 - g p.2) * ‖K p.1 p.2‖ ^ 2
        ∂(normSurface d).prod (normSurface d) := by
  sorry

/-- `Var(n_A) = ∫_A ∫_{Aᶜ} |K(x, y)|² dμ dμ`. -/
theorem variance_countIn_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {A : Set (Sph d)} (hA : MeasurableSet A) :
    variance (countIn A) (dppMeasure K n) =
      ∫ p in A ×ˢ Aᶜ, ‖K p.1 p.2‖ ^ 2 ∂(normSurface d).prod (normSurface d) := by
  sorry

/-- An inequality of Chernoff type for the number of points in a set, which is a sum of independent
Bernoulli variables. -/
theorem measure_le_abs_countIn_sub_le (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {A : Set (Sph d)} (hA : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (u : ℝ) :
    dppMeasure K n {x | u ≤ |countIn A x - ∫ y, countIn A y ∂dppMeasure K n|} ≤
      ENNReal.ofReal
        (2 * Real.exp (-(t * u) + t ^ 2 * variance (countIn A) (dppMeasure K n))) := by
  sorry

end HarmonicEnsemble
