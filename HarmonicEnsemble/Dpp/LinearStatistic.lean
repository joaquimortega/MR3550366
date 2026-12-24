/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Dpp.Intensities

/-!
# Linear statistics of a determinantal process

The expectation of a linear statistic, formula (34) of the paper for the covariance of two linear
statistics, and the variance of the number of points in a set.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal ComplexOrder
open TauCeti

namespace HarmonicEnsemble

variable {d n : ℕ} {K : Sph d → Sph d → ℂ}

/-- The expectation of a linear statistic. -/
theorem integral_linStat_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {φ : Sph d → ℂ} (hφ : Integrable (fun x ↦ K x x * φ x) (normSurface d)) :
    ∫ x, linStat φ x ∂dppMeasure K n = ∫ x, K x x * φ x ∂normSurface d := by
  have hre (x : Sph d) : K x x * φ x = (K x x).re • φ x := by
    rw [Complex.real_smul, hK.ofReal_re_apply_self]
  simp_rw [hre] at hφ ⊢
  obtain ⟨ψ, -, hψ, ho, rfl⟩ := exists_finiteRankKernel hK hn
  rw [dppMeasure_finiteRankKernel]
  exact integral_sum_apply_determinantalEnsemble hψ ho hφ

/-- The symmetrization in formula (34). -/
private theorem integral_symmetrize (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {f g : Sph d → ℝ} (hf : Measurable f) (hg : Measurable g) {M : ℝ} (hfM : ∀ x, |f x| ≤ M)
    (hgM : ∀ x, |g x| ≤ M) :
    1 / 2 * ∫ p : Sph d × Sph d, (f p.1 - f p.2) * (g p.1 - g p.2) * ‖K p.1 p.2‖ ^ 2
        ∂(normSurface d).prod (normSurface d) =
      ∫ x, (K x x).re * (f x * g x) ∂normSurface d -
        ∫ x, ∫ y, f x * g y * ‖K x y‖ ^ 2 ∂normSurface d ∂normSurface d := by
  set ν := (normSurface d).prod (normSurface d) with hν
  have hint {u v : Sph d × Sph d → ℝ} (hu : Measurable u) (hv : Measurable v)
      (huM : ∀ p, |u p| ≤ M) (hvM : ∀ p, |v p| ≤ M) :
      Integrable (fun p ↦ u p * v p * ‖K p.1 p.2‖ ^ 2) ν := by
    refine (integrable_norm_sq hK hn).bdd_mul (c := M * M) (hu.mul hv).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (huM p) (hvM p) (abs_nonneg _) ((abs_nonneg _).trans (huM p))
  have h11 := hint (u := fun p ↦ f p.1) (v := fun p ↦ g p.1) (by fun_prop) (by fun_prop)
    (fun p ↦ hfM _) (fun p ↦ hgM _)
  have h12 := hint (u := fun p ↦ f p.1) (v := fun p ↦ g p.2) (by fun_prop) (by fun_prop)
    (fun p ↦ hfM _) (fun p ↦ hgM _)
  have h21 := hint (u := fun p ↦ f p.2) (v := fun p ↦ g p.1) (by fun_prop) (by fun_prop)
    (fun p ↦ hfM _) (fun p ↦ hgM _)
  have h22 := hint (u := fun p ↦ f p.2) (v := fun p ↦ g p.2) (by fun_prop) (by fun_prop)
    (fun p ↦ hfM _) (fun p ↦ hgM _)
  have hswap (u v : Sph d → ℝ) : ∫ p, u p.2 * v p.2 * ‖K p.1 p.2‖ ^ 2 ∂ν =
      ∫ p, u p.1 * v p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν := by
    rw [hν, ← integral_prod_swap]
    simp only [Prod.fst_swap, Prod.snd_swap, hK.norm_apply_comm]
  have hswap' : ∫ p, f p.2 * g p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν =
      ∫ p, f p.1 * g p.2 * ‖K p.1 p.2‖ ^ 2 ∂ν := by
    rw [hν, ← integral_prod_swap]
    simp only [Prod.fst_swap, Prod.snd_swap, hK.norm_apply_comm]
  have hdiag : ∫ p, f p.1 * g p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν =
      ∫ x, (K x x).re * (f x * g x) ∂normSurface d := by
    rw [integral_prod _ h11]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only
    rw [integral_const_mul, hK.integral_norm_sq, mul_comm]
  have hexp : ∫ p, (f p.1 - f p.2) * (g p.1 - g p.2) * ‖K p.1 p.2‖ ^ 2 ∂ν =
      ∫ p, f p.1 * g p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν - ∫ p, f p.1 * g p.2 * ‖K p.1 p.2‖ ^ 2 ∂ν -
        ∫ p, f p.2 * g p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν + ∫ p, f p.2 * g p.2 * ‖K p.1 p.2‖ ^ 2 ∂ν := by
    have h1 : Integrable (fun p ↦ f p.1 * g p.1 * ‖K p.1 p.2‖ ^ 2 -
        f p.1 * g p.2 * ‖K p.1 p.2‖ ^ 2) ν := h11.sub h12
    have h2 : Integrable (fun p ↦ f p.1 * g p.1 * ‖K p.1 p.2‖ ^ 2 -
        f p.1 * g p.2 * ‖K p.1 p.2‖ ^ 2 - f p.2 * g p.1 * ‖K p.1 p.2‖ ^ 2) ν := h1.sub h21
    rw [← integral_sub h11 h12, ← integral_sub h1 h21, ← integral_add h2 h22]
    exact integral_congr_ae (.of_forall fun p ↦ by ring)
  rw [hexp, hswap f g, hswap', hdiag, integral_prod _ h12]
  ring

/-- Formula (34): `Cov(𝒳(f), 𝒳(g)) = ½ ∬ (f(x) - f(y)) (g(x) - g(y)) |K(x, y)|² dμ dμ` for bounded
`f`, `g`. -/
theorem covariance_linStat_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {f g : Sph d → ℝ} (hf : Measurable f) (hg : Measurable g) {M : ℝ} (hfM : ∀ x, |f x| ≤ M)
    (hgM : ∀ x, |g x| ≤ M) :
    cov[linStat f, linStat g; dppMeasure K n] =
      1 / 2 * ∫ p : Sph d × Sph d, (f p.1 - f p.2) * (g p.1 - g p.2) * ‖K p.1 p.2‖ ^ 2
        ∂(normSurface d).prod (normSurface d) := by
  rw [integral_symmetrize hK hn hf hg hfM hgM]
  have hsq {u : Sph d → ℝ} (hu : Measurable u) (huM : ∀ x, |u x| ≤ M) :
      Integrable (fun x ↦ (K x x).re * u x ^ 2) (normSurface d) := by
    refine (integrable_re_apply_self hn).mul_bdd (c := M ^ 2)
      (hu.pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (huM x) 2
  have hf2 := hsq hf hfM
  have hg2 := hsq hg hgM
  obtain ⟨φ, -, hφ, ho, rfl⟩ := exists_finiteRankKernel hK hn
  rw [dppMeasure_finiteRankKernel]
  exact covariance_sum_apply_determinantalEnsemble hφ ho hf.aestronglyMeasurable
    hg.aestronglyMeasurable hf2 hg2

/-- The number of points in a measurable set is measurable. -/
theorem measurable_countIn {A : Set (Sph d)} (hA : MeasurableSet A) :
    Measurable (countIn A : (Fin n → Sph d) → ℝ) := by
  change Measurable fun x : Fin n → Sph d ↦ ∑ i, A.indicator (fun _ ↦ (1 : ℝ)) (x i)
  exact Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_const.indicator hA).comp (measurable_pi_apply i)

/-- `Var(n_A) = ∫_A ∫_{Aᶜ} |K(x, y)|² dμ dμ`. -/
theorem variance_countIn_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {A : Set (Sph d)} (hA : MeasurableSet A) :
    variance (countIn A) (dppMeasure K n) =
      ∫ p in A ×ˢ Aᶜ, ‖K p.1 p.2‖ ^ 2 ∂(normSurface d).prod (normSurface d) := by
  set χ : Sph d → ℝ := A.indicator fun _ ↦ (1 : ℝ) with hχ
  set ν := (normSurface d).prod (normSurface d) with hν
  have hm : Measurable χ := measurable_const.indicator hA
  have hb (x : Sph d) : |χ x| ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [hχ, hx]
  rw [← covariance_self (measurable_countIn hA).aemeasurable,
    show (countIn A : (Fin n → Sph d) → ℝ) = linStat χ from rfl,
    covariance_linStat_dppMeasure hK hn hm hm hb hb]
  have hpt (p : Sph d × Sph d) : (χ p.1 - χ p.2) * (χ p.1 - χ p.2) * ‖K p.1 p.2‖ ^ 2 =
      (A ×ˢ Aᶜ).indicator (fun p ↦ ‖K p.1 p.2‖ ^ 2) p +
        (Aᶜ ×ˢ A).indicator (fun p ↦ ‖K p.1 p.2‖ ^ 2) p := by
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [hχ, h1, h2]
  have hi := integrable_norm_sq hK hn
  have hswap : ∫ p in Aᶜ ×ˢ A, ‖K p.1 p.2‖ ^ 2 ∂ν = ∫ p in A ×ˢ Aᶜ, ‖K p.1 p.2‖ ^ 2 ∂ν := by
    rw [← integral_indicator (hA.compl.prod hA), ← integral_indicator (hA.prod hA.compl), hν,
      ← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [h1, h2, hK.norm_apply_comm]
  rw [← hν]
  simp_rw [hpt]
  rw [integral_add (hi.indicator (hA.prod hA.compl)) (hi.indicator (hA.compl.prod hA)),
    integral_indicator (hA.prod hA.compl), integral_indicator (hA.compl.prod hA), hswap]
  ring

end HarmonicEnsemble
