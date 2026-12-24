/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Dpp.Intensities

/-!
# Expected energies of a determinantal process

Corollary 1 of the paper: the expected Riesz and logarithmic energies are integrals against the
second joint intensity, and `𝔼 E₀` is the derivative at `0` of `s ↦ 𝔼 E_s`. The last statement
assumes that `𝔼 E_{s₀}` is finite for some `s₀ > 0`, which the paper does not say.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal ComplexOrder
open TauCeti

namespace HarmonicEnsemble

variable {d n : ℕ} {K : Sph d → Sph d → ℂ}

/-- Corollary 1 for a nonnegative function: no integrability is needed, both sides being `0` if
they diverge. -/
private theorem integral_sum_pairs_of_nonneg (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {g : Sph d × Sph d → ℝ} (hg : Measurable g) (h0 : ∀ p, 0 ≤ g p) :
    ∫ x, ∑ i, ∑ j with j ≠ i, g (x i, x j) ∂dppMeasure K n =
      ∫ p, intensityTwo K p * g p ∂(normSurface d).prod (normSurface d) := by
  have hm : Measurable fun x : Fin n → Sph d ↦ ∑ i, ∑ j with j ≠ i, g (x i, x j) :=
    Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
      hg.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun x ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ h0 _)
      hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun p ↦ mul_nonneg (intensityTwo_nonneg hK p) (h0 p))
      ((measurable_intensityTwo hK).mul hg).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ h0 _,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ h0 _,
    ENNReal.ofReal_mul (intensityTwo_nonneg hK _)]
  rw [lintegral_sum_pairs_dppMeasure hK hn (f := fun p ↦ ENNReal.ofReal (g p))
    hg.ennreal_ofReal]

/-- **Corollary 1**, the Riesz energy. If one of the integrals diverges, the other one also does,
and both are `0` by convention. -/
theorem integral_rieszEnergy_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n) (s : ℝ) :
    ∫ x, rieszEnergy s x ∂dppMeasure K n =
      ∫ p, intensityTwo K p / dist p.1 p.2 ^ s ∂(normSurface d).prod (normSurface d) := by
  simp_rw [div_eq_mul_inv]
  exact integral_sum_pairs_of_nonneg hK hn (g := fun p ↦ (dist p.1 p.2 ^ s)⁻¹)
    (by fun_prop) fun p ↦ inv_nonneg.2 (Real.rpow_nonneg dist_nonneg s)

/-- `log (1 / ‖x - y‖) + log 2 ≥ 0` on the sphere, also for `x = y`. -/
private theorem log_inv_add_log_two_nonneg (x y : Sph d) :
    0 ≤ Real.log (dist x y)⁻¹ + Real.log 2 := by
  rw [Real.log_inv, neg_add_eq_sub, sub_nonneg]
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg one_le_two
  · exact Real.log_le_log h (dist_le_two x y)

/-- **Corollary 1**, the logarithmic energy. -/
theorem integral_logEnergy_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    ∫ x, logEnergy x ∂dppMeasure K n =
      ∫ p, intensityTwo K p * Real.log (dist p.1 p.2)⁻¹
        ∂(normSurface d).prod (normSurface d) := by
  set h : Sph d × Sph d → ℝ := fun p ↦ Real.log (dist p.1 p.2)⁻¹
  by_cases hi : Integrable (fun p ↦ intensityTwo K p * h p) ((normSurface d).prod (normSurface d))
  · exact integral_sum_pairs_dppMeasure hK hn hi
  have := isProbabilityMeasure_dppMeasure hK hn
  rw [show (∫ p, intensityTwo K p * Real.log (dist p.1 p.2)⁻¹
    ∂(normSurface d).prod (normSurface d)) = 0 from integral_undef hi]
  refine integral_undef fun hE ↦ hi ?_
  have hg : Measurable fun p ↦ h p + Real.log 2 := by fun_prop
  have h0 (p : Sph d × Sph d) : 0 ≤ h p + Real.log 2 := log_inv_add_log_two_nonneg p.1 p.2
  -- The shifted energy is integrable, so its `lintegral` is finite on both sides.
  have hS : Integrable (fun x : Fin n → Sph d ↦ ∑ i, ∑ j with j ≠ i,
      (h (x i, x j) + Real.log 2)) (dppMeasure K n) := by
    simp_rw [Finset.sum_add_distrib]
    exact hE.add (integrable_const _)
  have hfin := (lintegral_ofReal_ne_top_iff_integrable hS.aestronglyMeasurable
    (.of_forall fun x ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ h0 _)).2 hS
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ h0 _,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ h0 _] at hfin
  rw [lintegral_sum_pairs_dppMeasure hK hn (f := fun p ↦ ENNReal.ofReal (h p + Real.log 2))
    hg.ennreal_ofReal] at hfin
  simp_rw [← ENNReal.ofReal_mul (intensityTwo_nonneg hK _)] at hfin
  have hsum := (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_intensityTwo hK).mul hg).aestronglyMeasurable
    (.of_forall fun p ↦ mul_nonneg (intensityTwo_nonneg hK p) (h0 p))).1 hfin
  refine (hsum.sub ((integrable_intensityTwo hK hn).mul_const (Real.log 2))).congr
    (.of_forall fun p ↦ ?_)
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- The derivative of `s ↦ r^{-s}` is `r^{-s} log r^{-1}`. -/
private theorem hasDerivAt_inv_rpow {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (r ^ s)⁻¹) ((r ^ s)⁻¹ * Real.log r⁻¹) s := by
  have h := (Real.hasStrictDerivAt_const_rpow hr (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
  simp only [Function.comp_def, Real.rpow_neg hr.le] at h
  refine h.congr_deriv ?_
  rw [Real.log_inv]
  ring

/-- The bound for the derivative of `s ↦ r ^ (-s)` that is uniform in `|s| < s₀ / 2`. -/
private theorem abs_inv_rpow_mul_log_le {r s s₀ : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) (hs₀ : 0 < s₀)
    (hs : |s| < s₀ / 2) :
    |(r ^ s)⁻¹ * Real.log r⁻¹| ≤ (2 / s₀ + 2 ^ s₀ * Real.log 2) * (1 + (r ^ s₀)⁻¹) := by
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  have hA : 0 ≤ (r ^ s₀)⁻¹ := inv_nonneg.2 (Real.rpow_nonneg hr.le _)
  have hB : 0 ≤ 2 / s₀ := by positivity
  have hC : 0 ≤ (2 : ℝ) ^ s₀ * Real.log 2 :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.log_nonneg one_le_two)
  rw [← Real.rpow_neg hr.le, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  rcases le_total r 1 with h1 | h1
  · have hlog : |Real.log r⁻¹| ≤ r ^ (-(s₀ / 2)) / (s₀ / 2) := by
      rw [abs_of_nonneg (Real.log_nonneg (by rwa [one_le_inv₀ hr])), Real.rpow_neg hr.le,
        ← Real.inv_rpow hr.le]
      exact Real.log_le_rpow_div (inv_nonneg.2 hr.le) (by positivity)
    have hpow : r ^ (-s) ≤ r ^ (-(s₀ / 2)) :=
      Real.rpow_le_rpow_of_exponent_ge hr h1 (by linarith)
    have hprod : r ^ (-(s₀ / 2)) * r ^ (-(s₀ / 2)) = (r ^ s₀)⁻¹ := by
      rw [← Real.rpow_add hr, ← Real.rpow_neg hr.le]
      ring_nf
    calc r ^ (-s) * |Real.log r⁻¹|
        ≤ r ^ (-(s₀ / 2)) * (r ^ (-(s₀ / 2)) / (s₀ / 2)) :=
          mul_le_mul hpow hlog (abs_nonneg _) (Real.rpow_nonneg hr.le _)
      _ = 2 / s₀ * (r ^ s₀)⁻¹ := by rw [← hprod]; field_simp
      _ ≤ (2 / s₀ + 2 ^ s₀ * Real.log 2) * (1 + (r ^ s₀)⁻¹) :=
          mul_le_mul (le_add_of_nonneg_right hC) (le_add_of_nonneg_left zero_le_one) hA
            (add_nonneg hB hC)
  · have hlog : |Real.log r⁻¹| ≤ Real.log 2 := by
      rw [Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg h1)]
      exact Real.log_le_log hr hr2
    have hpow : r ^ (-s) ≤ 2 ^ s₀ :=
      calc r ^ (-s) ≤ r ^ s₀ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        _ ≤ 2 ^ s₀ := Real.rpow_le_rpow hr.le hr2 hs₀.le
    calc r ^ (-s) * |Real.log r⁻¹| ≤ 2 ^ s₀ * Real.log 2 :=
          mul_le_mul hpow hlog (abs_nonneg _) (Real.rpow_nonneg zero_le_two _)
      _ = 2 ^ s₀ * Real.log 2 * 1 := (mul_one _).symm
      _ ≤ (2 / s₀ + 2 ^ s₀ * Real.log 2) * (1 + (r ^ s₀)⁻¹) :=
          mul_le_mul (le_add_of_nonneg_left hB) (le_add_of_nonneg_right hA) zero_le_one
            (add_nonneg hB hC)

/-- **Corollary 1**, last part: `𝔼 E₀ = g'(0)` for `g(s) = 𝔼 E_s`. The paper does not say that the
energy `g(s₀)` has to be finite for some `s₀ > 0`; this holds for bounded kernels. -/
theorem hasDerivAt_integral_rieszEnergy (hK : IsProjectionKernel K) (hn : HasTrace K n) {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hfin : Integrable (fun p ↦ intensityTwo K p / dist p.1 p.2 ^ s₀)
      ((normSurface d).prod (normSurface d))) :
    HasDerivAt (fun s ↦ ∫ x, rieszEnergy s x ∂dppMeasure K n)
      (∫ x, logEnergy x ∂dppMeasure K n) 0 := by
  set C : ℝ := 2 / s₀ + 2 ^ s₀ * Real.log 2
  have hm (s : ℝ) : AEStronglyMeasurable (fun p ↦ intensityTwo K p * (dist p.1 p.2 ^ s)⁻¹)
      ((normSurface d).prod (normSurface d)) :=
    ((measurable_intensityTwo hK).mul (by fun_prop)).aestronglyMeasurable
  -- The diagonal does not contribute, since `ρ₂` vanishes there.
  have hdiag (p : Sph d × Sph d) (hp : dist p.1 p.2 = 0) : intensityTwo K p = 0 := by
    obtain ⟨x, y⟩ := p
    obtain rfl : x = y := dist_eq_zero.1 hp
    exact intensityTwo_self hK x
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (normSurface d).prod (normSurface d)) (x₀ := (0 : ℝ))
    (F := fun s p ↦ intensityTwo K p * (dist p.1 p.2 ^ s)⁻¹)
    (F' := fun s p ↦ intensityTwo K p * ((dist p.1 p.2 ^ s)⁻¹ * Real.log (dist p.1 p.2)⁻¹))
    (bound := fun p ↦ C * (intensityTwo K p + intensityTwo K p / dist p.1 p.2 ^ s₀))
    (Metric.ball_mem_nhds 0 (half_pos hs₀)) (.of_forall hm)
    (by simpa using integrable_intensityTwo hK hn)
    ((measurable_intensityTwo hK).mul (by fun_prop)).aestronglyMeasurable
    (.of_forall fun p s hs ↦ ?_)
    (((integrable_intensityTwo hK hn).add hfin).const_mul C)
    (.of_forall fun p s _ ↦ ?_)
  · rw [funext fun s ↦ integral_rieszEnergy_dppMeasure hK hn s,
      integral_logEnergy_dppMeasure hK hn]
    simp only [Real.rpow_zero, inv_one, one_mul] at key
    exact key.2
  · have hρ := intensityTwo_nonneg hK p
    rcases (dist_nonneg : 0 ≤ dist p.1 p.2).eq_or_lt with h | h
    · simp [hdiag p h.symm]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ]
    refine (mul_le_mul_of_nonneg_left (abs_inv_rpow_mul_log_le h (dist_le_two _ _) hs₀
      (by simpa using hs)) hρ).trans_eq ?_
    simp only [C]
    ring
  · rcases (dist_nonneg : 0 ≤ dist p.1 p.2).eq_or_lt with h | h
    · simpa [hdiag p h.symm] using hasDerivAt_const s (0 : ℝ)
    exact (hasDerivAt_inv_rpow h s).const_mul _

end HarmonicEnsemble
