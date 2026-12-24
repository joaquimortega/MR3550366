/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Zonal
public import HarmonicEnsemble.Special.Gamma

/-!
# The continuous energies of the sphere

Formulas (5), (6) and (11) of the paper, and the value of `V_log(𝕊^d)`.
-/

public section

open MeasureTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The integrand of the `s`-energy times the weight of Lemma 1. -/
private theorem rpow_mul_weight (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (2 - 2 * t) ^ (-s / 2) * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) =
      2 ^ (-s / 2) * ((1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1)) := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 + t := by linarith [ht.1]
  have hsplit : (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) =
      (1 - t) ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2) := by
    rw [← Real.rpow_add h1]
    ring_nf
  rw [show 2 - 2 * t = 2 * (1 - t) by ring, Real.mul_rpow zero_le_two h1.le,
    show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1.le h2.le, hsplit]
  ring

/-- By rotation invariance, the integral of a function of the distance to `x` does not depend
on the point `x`. -/
private theorem integral_comp_dist (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : Measurable f) (x v : Sph d) :
    ∫ y, f (dist x y) ∂normSurface d = ∫ y, f (dist y v) ∂normSurface d := by
  set g : ℝ → ℝ := fun t ↦ f (√(2 - 2 * t)) with hg
  have hgm : Measurable g := hf.comp (by fun_prop)
  have e : ∀ a b : Sph d, f (dist a b) = g (sphInner a b) := fun a b ↦ by
    simp only [hg]
    rw [← dist_sq_eq, Real.sqrt_sq dist_nonneg]
  have e1 : ∀ y, f (dist x y) = g (sphInner y x) := fun y ↦ by rw [e, sphInner_comm]
  simp only [e1, e _ v]
  rw [integral_sphInner hd x hgm, integral_sphInner hd v hgm]

/-- A point of the sphere has measure zero. -/
private theorem ae_ne_normSurface (hd : 1 ≤ d) (v : Sph d) : ∀ᵐ x ∂normSurface d, x ≠ v := by
  have hm : Measurable fun u : Sph d ↦ sphInner u v :=
    (continuous_sphInner.comp (by fun_prop : Continuous fun u : Sph d ↦ (u, v))).measurable
  have h0 : Polynomial.jacobiMeasure ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) {1} = 0 := by
    rw [Polynomial.jacobiMeasure_def]
    exact withDensity_absolutelyContinuous _ _
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self Real.volume_singleton)
  have h1 : (normSurface d).map (fun u ↦ sphInner u v) {1} = 0 := by
    rw [map_sphInner_normSurface hd v, smul_apply, h0, smul_zero]
  rw [Measure.map_apply hm (measurableSet_singleton 1)] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx hxv
  exact hx (by simp [hxv, sphInner_self])

/-- The domination of the derivative in `s` of `r ^ (-s)` near `s = 0`. -/
private theorem abs_log_inv_mul_le {r s : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) (hs : |s| < 1 / 4) :
    |Real.log r⁻¹ * (r ^ s)⁻¹| ≤ 4 * (r ^ (1 / 2 : ℝ))⁻¹ + 2 := by
  have hs' := abs_lt.1 hs
  have hpos : (0 : ℝ) ≤ (r ^ (1 / 2 : ℝ))⁻¹ := inv_nonneg.2 (Real.rpow_nonneg hr.le _)
  rw [abs_mul, ← Real.rpow_neg hr.le, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  rcases le_or_gt r 1 with h1 | h1
  · have hlog : |Real.log r⁻¹| ≤ 4 * r ^ (-(1 / 4) : ℝ) := by
      rw [abs_of_nonneg (Real.log_nonneg ((one_le_inv₀ hr).2 h1))]
      refine (Real.log_le_rpow_div (inv_nonneg.2 hr.le) (by norm_num : (0 : ℝ) < 1 / 4)).trans
        (le_of_eq ?_)
      rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
      ring
    have hpow : r ^ (-s) ≤ r ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr h1 (by linarith)
    have hprod : r ^ (-(1 / 4) : ℝ) * r ^ (-(1 / 4) : ℝ) = (r ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hr, ← Real.rpow_neg hr.le]
      norm_num
    have := mul_le_mul hlog hpow (Real.rpow_nonneg hr.le _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.rpow_nonneg hr.le _))
    rw [mul_assoc, hprod] at this
    linarith
  · have hlog : |Real.log r⁻¹| ≤ 1 := by
      rw [Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg h1.le)]
      linarith [Real.log_le_sub_one_of_pos hr]
    have hpow : r ^ (-s) ≤ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : -s ≤ 1)).trans ?_
      rwa [Real.rpow_one]
    have := mul_le_mul hlog hpow (Real.rpow_nonneg hr.le _) zero_le_one
    linarith

/-- The function `x ↦ ‖x - v‖^{-s}` is integrable for `s < d`. -/
theorem integrable_inv_dist_rpow (hd : 1 ≤ d) {s : ℝ} (hs : s < d) (v : Sph d) :
    Integrable (fun x ↦ (dist x v ^ s)⁻¹) (normSurface d) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  simp only [inv_dist_rpow_eq]
  have hg : Measurable fun t : ℝ ↦ (2 - 2 * t) ^ (-s / 2) := by fun_prop
  rw [integrable_sphInner_iff hd v hg,
    integrableOn_congr_fun (fun t ht ↦ rpow_mul_weight s ht) measurableSet_Ioo]
  exact (Polynomial.integrableOn_jacobiWeight_iff.2
    ⟨by linarith, by linarith⟩).const_mul _


/-- By rotation invariance `V_s(𝕊^d) = ∫ ‖x - v‖^{-s} dμ(x)` for each `v`. -/
theorem integral_inv_dist_rpow (hd : 1 ≤ d) (s : ℝ) (v : Sph d) :
    ∫ x, (dist x v ^ s)⁻¹ ∂normSurface d = contEnergy d s := by
  have hf : Measurable fun r : ℝ ↦ (r ^ s)⁻¹ := by fun_prop
  rw [contEnergy]
  simp only [integral_comp_dist hd hf _ v, integral_const, probReal_univ, one_smul]


/-- Formula (5). -/
theorem contEnergy_eq (hd : 1 ≤ d) {s : ℝ} (hs : s < d) : contEnergy d s =
    2 ^ (d - s - 1) * (Real.Gamma (((d : ℝ) + 1) / 2) * Real.Gamma ((d - s) / 2)) /
      (√Real.pi * Real.Gamma (d - s / 2)) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  obtain ⟨v⟩ : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hg : Measurable fun t : ℝ ↦ (2 - 2 * t) ^ (-s / 2) := by fun_prop
  rw [← integral_inv_dist_rpow hd s v]
  simp only [inv_dist_rpow_eq]
  rw [integral_sphInner hd v hg,
    setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ rpow_mul_weight s ht),
    integral_const_mul, Polynomial.integral_jacobiWeight (by linarith) (by linarith),
    sphereArea_div hd, ProbabilityTheory.beta]
  have e1 : (d : ℝ) / 2 - 1 - s / 2 + 1 = (d - s) / 2 := by ring
  have e2 : (d : ℝ) / 2 - 1 + 1 = d / 2 := by ring
  have e3 : (d : ℝ) / 2 - 1 - s / 2 + ((d : ℝ) / 2 - 1) + 1 = d - 1 - s / 2 := by ring
  have e4 : ((d : ℝ) - s) / 2 + d / 2 = d - s / 2 := by ring
  have e5 : (2 : ℝ) ^ ((d : ℝ) - s - 1) = 2 ^ (-s / 2) * 2 ^ ((d : ℝ) - 1 - s / 2) := by
    rw [← Real.rpow_add two_pos]
    ring_nf
  rw [e1, e2, e3, e4, e5]
  have h1 := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < d / 2)).ne'
  field_simp


/-- Formula (6), with `λ = (d - 2) / 2`. -/
theorem contEnergy_eq_beta (hd : 1 ≤ d) {s : ℝ} (hs : s < d) : contEnergy d s =
    sphereArea (d - 1) * 2 ^ (d - s - 1) / sphereArea d *
      ProbabilityTheory.beta (((d : ℝ) - 2) / 2 + 1) (((d : ℝ) - 2) / 2 + 1 - s / 2) := by
  have e1 : ((d : ℝ) - 2) / 2 + 1 = d / 2 := by ring
  have e2 : (d : ℝ) / 2 - s / 2 = (d - s) / 2 := by ring
  have e3 : (d : ℝ) / 2 + (d - s) / 2 = d - s / 2 := by ring
  rw [contEnergy_eq hd hs, mul_div_right_comm (sphereArea (d - 1)), sphereArea_div hd,
    ProbabilityTheory.beta, e1, e2, e3]
  have h1 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < d / 2)).ne'
  field_simp


/-- Formula (11): `V_log(𝕊^d)` is the derivative of `V_s(𝕊^d)` at `s = 0`. -/
theorem hasDerivAt_contEnergy (hd : 1 ≤ d) : HasDerivAt (contEnergy d) (contLogEnergy d) 0 := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  obtain ⟨v⟩ : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hf : Measurable fun r : ℝ ↦ Real.log r⁻¹ := by fun_prop
  have hlog : contLogEnergy d = ∫ x, Real.log (dist x v)⁻¹ ∂normSurface d := by
    rw [contLogEnergy]
    simp only [integral_comp_dist hd hf _ v, integral_const, probReal_univ, one_smul]
  have hV : contEnergy d = fun s ↦ ∫ x, (dist x v ^ s)⁻¹ ∂normSurface d :=
    funext fun s ↦ (integral_inv_dist_rpow hd s v).symm
  have hdist : Measurable fun x : Sph d ↦ dist x v :=
    (continuous_id.dist continuous_const).measurable
  have hmeas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ (dist x v ^ s)⁻¹) (normSurface d) :=
    fun s ↦ (hdist.pow_const s).inv.aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := normSurface d)
    (F := fun s x ↦ (dist x v ^ s)⁻¹)
    (F' := fun s x ↦ Real.log (dist x v)⁻¹ * (dist x v ^ s)⁻¹) (x₀ := 0)
    (bound := fun x ↦ 4 * (dist x v ^ (1 / 2 : ℝ))⁻¹ + 2) (s := Metric.ball 0 (1 / 4))
    (Metric.ball_mem_nhds _ (by norm_num)) (Eventually.of_forall hmeas)
    (integrable_inv_dist_rpow hd (by linarith) v)
    ((hf.comp hdist).aestronglyMeasurable.mul (hmeas 0))
    (by
      filter_upwards [ae_ne_normSurface hd v] with x hx s hs
      have h2 : dist x v ≤ 2 := by
        have h := dist_le_norm_add_norm (x : EuclideanSpace ℝ (Fin (d + 1))) v
        rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at h
        rw [Subtype.dist_eq]
        linarith
      rw [Real.norm_eq_abs]
      exact abs_log_inv_mul_le (dist_pos.2 hx) h2 (by simpa using hs))
    (((integrable_inv_dist_rpow hd (by linarith) v).const_mul 4).add (integrable_const 2))
    (by
      filter_upwards [ae_ne_normSurface hd v] with x hx s _
      have hr : 0 < dist x v := dist_pos.2 hx
      have h := ((hasDerivAt_neg s).const_rpow hr)
      have e : (fun t : ℝ ↦ (dist x v ^ t)⁻¹) = fun t ↦ dist x v ^ (-t) :=
        funext fun t ↦ (Real.rpow_neg hr.le t).symm
      rw [e, Real.log_inv, ← Real.rpow_neg hr.le]
      exact h.congr_deriv (by ring))
  rw [hV, hlog]
  simpa only [Real.rpow_zero, inv_one, mul_one] using key.2


/-- The continuous logarithmic energy. -/
theorem contLogEnergy_eq (hd : 1 ≤ d) :
    contLogEnergy d = 1 / 2 * (Real.digamma d - Real.digamma ((d : ℝ) / 2)) - Real.log 2 := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hd0 : (0 : ℝ) < d := by linarith
  set c : ℝ := Real.Gamma (((d : ℝ) + 1) / 2)
  set f : ℝ → ℝ := fun s ↦ 2 ^ ((d : ℝ) - s - 1) * (c * Real.Gamma (((d : ℝ) - s) / 2)) /
      (√Real.pi * Real.Gamma ((d : ℝ) - s / 2)) with hf
  have hfV : contEnergy d =ᶠ[𝓝 0] f := by
    filter_upwards [Iio_mem_nhds hd0] with s hs
    exact contEnergy_eq hd hs
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ ((d : ℝ) - s - 1))
      (2 ^ ((d : ℝ) - 1) * -Real.log 2) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_sub (d : ℝ)).sub_const 1).const_rpow two_pos
    simp only [id, sub_zero] at h
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.Gamma (((d : ℝ) - s) / 2))
      (Real.Gamma ((d : ℝ) / 2) * Real.digamma ((d : ℝ) / 2) * (-1 / 2)) 0 := by
    have hi := ((hasDerivAt_id (0 : ℝ)).const_sub (d : ℝ)).div_const 2
    exact (hasDerivAt_Gamma_digamma (half_pos hd0)).comp_of_eq 0 hi (by simp)
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.Gamma ((d : ℝ) - s / 2))
      (Real.Gamma d * Real.digamma d * (-(1 / 2))) 0 := by
    have hi := ((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub (d : ℝ)
    exact (hasDerivAt_Gamma_digamma hd0).comp_of_eq 0 hi (by simp)
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG := (Real.Gamma_pos_of_pos hd0).ne'
  have hden : √Real.pi * Real.Gamma ((d : ℝ) - 0 / 2) ≠ 0 := by
    rw [zero_div, sub_zero]
    exact mul_ne_zero hpi hG
  have h := (h1.mul (h2.const_mul c)).div (h3.const_mul √Real.pi) hden
  have h0 : f 0 = 1 := by
    obtain ⟨v⟩ : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    rw [← hfV.eq_of_nhds, ← integral_inv_dist_rpow hd 0 v]
    simp
  have hu := ((hasDerivAt_contEnergy hd).congr_of_eventuallyEq hfV.symm).unique h
  simp only [hf, sub_zero, zero_div] at h0
  rw [div_eq_one_iff_eq (mul_ne_zero hpi hG)] at h0
  rw [hu]
  simp only [Pi.mul_apply, sub_zero, zero_div]
  field_simp
  linear_combination (Real.digamma d - Real.digamma ((d : ℝ) / 2) - Real.log 2 * 2) * h0


/-- The continuous logarithmic energy of the circle is `0`. -/
theorem contLogEnergy_one : contLogEnergy 1 = 0 := by
  rw [contLogEnergy_eq le_rfl, Nat.cast_one, Real.digamma_one, Real.digamma_one_half]
  ring


/-- `V_s(𝕊^d)` has a simple pole at `s = d` with residue `-ω_{d-1}/ω_d`. -/
theorem tendsto_contEnergy_mul_sub (hd : 1 ≤ d) :
    Tendsto (fun s ↦ contEnergy d s * (s - d)) (𝓝[<] (d : ℝ))
      (𝓝 (-(sphereArea (d - 1) / sphereArea d))) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hd2 : (0 : ℝ) < d / 2 := by linarith
  set c : ℝ := Real.Gamma (((d : ℝ) + 1) / 2)
  set f : ℝ → ℝ := fun s ↦ -2 * (2 ^ ((d : ℝ) - s - 1) *
      (c * Real.Gamma (((d : ℝ) - s) / 2 + 1)) / (√Real.pi * Real.Gamma ((d : ℝ) - s / 2))) with hf
  have hfV : f =ᶠ[𝓝[<] (d : ℝ)] fun s ↦ contEnergy d s * (s - d) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < d)
    have h : ((d : ℝ) - s) / 2 ≠ 0 := by
      have : 0 < ((d : ℝ) - s) / 2 := by linarith
      exact this.ne'
    simp only [hf]
    rw [contEnergy_eq hd hs, Real.Gamma_add_one h]
    ring
  have hcont : ∀ (g : ℝ → ℝ) (a : ℝ), 0 < a → ContinuousAt g d → g d = a →
      ContinuousAt (fun s ↦ Real.Gamma (g s)) d := fun g a ha hg h ↦
    ContinuousAt.comp (g := Real.Gamma)
      (h ▸ (hasDerivAt_Gamma_digamma ha).continuousAt) hg
  have h1 : ContinuousAt (fun s : ℝ ↦ Real.Gamma (((d : ℝ) - s) / 2 + 1)) d :=
    hcont _ 1 one_pos (by fun_prop) (by simp)
  have h2 : ContinuousAt (fun s : ℝ ↦ Real.Gamma ((d : ℝ) - s / 2)) d :=
    hcont _ (d / 2) hd2 (by fun_prop) (by ring)
  have h3 : √Real.pi * Real.Gamma ((d : ℝ) - d / 2) ≠ 0 := by
    rw [sub_half]
    exact mul_ne_zero (Real.sqrt_pos.2 Real.pi_pos).ne' (Real.Gamma_pos_of_pos hd2).ne'
  have hfc : ContinuousAt f d :=
    continuousAt_const.mul (((continuousAt_const.rpow (by fun_prop) (Or.inl two_ne_zero)).mul
      (continuousAt_const.mul h1)).div (continuousAt_const.mul h2) h3)
  have hfd : f d = -(sphereArea (d - 1) / sphereArea d) := by
    simp only [hf]
    rw [sub_self, zero_div, zero_add, Real.Gamma_one, zero_sub, Real.rpow_neg_one, sub_half,
      sphereArea_div hd]
    ring
  rw [← hfd]
  exact (hfc.tendsto.mono_left nhdsWithin_le_nhds).congr' hfV


end HarmonicEnsemble
