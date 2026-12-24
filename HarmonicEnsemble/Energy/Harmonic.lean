/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Dpp
public import HarmonicEnsemble.Kernel.Reproducing
public import HarmonicEnsemble.Special.ContinuousEnergy
public import HarmonicEnsemble.Special.JacobiBounds
public import HarmonicEnsemble.Special.JacobiIntegral

/-!
# The Riesz energy of the harmonic ensemble

Theorem 1 of the paper. The number of points is `n = π_L = dimPoly d L`.

## Implementation notes

The paper projects a cap to `ℝ^d` to decide when the expected energy is finite; here Lemma 1 is used
in the variable `t = ⟨x, y⟩`. The inequality `P_L(t)² ≤ P_L(1)²` on `[-1, 1]` is
`|K_L(u, v)|² ≤ K_L(u, u) K_L(v, v)` at two points with `⟨u, v⟩ = t`.
-/

public section

open MeasureTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

instance isProbabilityMeasure_harmonicEnsemble (d L : ℕ) [NeZero d] :
    IsProbabilityMeasure (harmonicEnsemble d L) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  exact isProbabilityMeasure_dppMeasure (isProjectionKernel_harmonicKernel hd L)
    (hasTrace_harmonicKernel d L)

private theorem eval_one_jacobiPoly_ne_zero (d L : ℕ) : (jacobiPoly d L).eval 1 ≠ 0 := by
  rw [eval_one_jacobiPoly_eq]
  have h1 : (0 : ℝ) < L + (d : ℝ) / 2 + 1 := by positivity
  have h2 : (0 : ℝ) < L + 1 := by positivity
  have h3 : (0 : ℝ) < (d : ℝ) / 2 + 1 := by positivity
  exact (div_pos (Real.Gamma_pos_of_pos h1)
    (mul_pos (Real.Gamma_pos_of_pos h2) (Real.Gamma_pos_of_pos h3))).ne'

/-- `ρ₂(x, y) = π_L² (1 - P_L(⟨x, y⟩)² / P_L(1)²)` for the harmonic ensemble. -/
theorem intensityTwo_harmonicKernel (d L : ℕ) (p : Sph d × Sph d) :
    intensityTwo (harmonicKernel d L) p = (dimPoly d L : ℝ) ^ 2 *
      (1 - (jacobiPoly d L).eval (sphInner p.1 p.2) ^ 2 / (jacobiPoly d L).eval 1 ^ 2) := by
  have h := eval_one_jacobiPoly_ne_zero d L
  rw [intensityTwo, harmonicKernel_self, harmonicKernel_self, harmonicKernel, Complex.natCast_re,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp

/-- The integrand in `t = ⟨x, y⟩` of the expected energy. -/
private noncomputable def energyIntegrand (d L : ℕ) (s t : ℝ) : ℝ :=
  (dimPoly d L : ℝ) ^ 2 *
    (1 - (jacobiPoly d L).eval t ^ 2 / (jacobiPoly d L).eval 1 ^ 2) * (2 - 2 * t) ^ (-s / 2)

private theorem measurable_energyIntegrand (d L : ℕ) (s : ℝ) :
    Measurable (energyIntegrand d L s) := by
  have h : Measurable fun t ↦ (jacobiPoly d L).eval t := (jacobiPoly d L).continuous.measurable
  unfold energyIntegrand
  fun_prop

private theorem intensityTwo_div_dist (d L : ℕ) (s : ℝ) (p : Sph d × Sph d) :
    intensityTwo (harmonicKernel d L) p / dist p.1 p.2 ^ s =
      energyIntegrand d L s (sphInner p.1 p.2) := by
  rw [div_eq_mul_inv, intensityTwo_harmonicKernel, inv_dist_rpow_eq, energyIntegrand]

/-- Every `t ∈ [-1, 1]` is a scalar product of two points of `𝕊^d`, `d ≥ 1`. -/
private theorem exists_sphInner_eq (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ u v : Sph d, sphInner u v = t := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  set a : EuclideanSpace ℝ (Fin (e + 1 + 1)) := EuclideanSpace.single 0 1 with ha
  set b : EuclideanSpace ℝ (Fin (e + 1 + 1)) := EuclideanSpace.single 1 1 with hb
  have haa : inner ℝ a a = (1 : ℝ) := by simp [ha]
  have hbb : inner ℝ b b = (1 : ℝ) := by simp [hb]
  have hab : inner ℝ a b = (0 : ℝ) := by simp [ha, hb, PiLp.inner_apply]
  have hba : inner ℝ b a = (0 : ℝ) := by rw [real_inner_comm, hab]
  have hu : ‖t • a + √(1 - t ^ 2) • b‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, Real.sqrt_eq_one]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      haa, hbb, hab, hba]
    linear_combination Real.mul_self_sqrt ht2
  have hv : ‖a‖ = 1 := by simp [ha]
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hu⟩, ⟨a, mem_sphere_zero_iff_norm.2 hv⟩, ?_⟩
  simp only [sphInner, inner_add_left, real_inner_smul_left, haa, hba]
  ring

/-- `ρ₂ ≥ 0`, in the variable `t`. -/
private theorem one_sub_sq_div_nonneg (hd : 1 ≤ d) (L : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ 1 - (jacobiPoly d L).eval t ^ 2 / (jacobiPoly d L).eval 1 ^ 2 := by
  obtain ⟨u, v, huv⟩ := exists_sphInner_eq hd ht
  have h1 := (isProjectionKernel_harmonicKernel hd L).norm_sq_le u v
  rw [← sub_nonneg] at h1
  change 0 ≤ intensityTwo (harmonicKernel d L) (u, v) at h1
  rw [intensityTwo_harmonicKernel, huv] at h1
  have hπ : (0 : ℝ) < dimPoly d L := Nat.cast_pos.2 (dimPoly_pos d L)
  exact nonneg_of_mul_nonneg_right h1 (by positivity)

private theorem energyIntegrand_nonneg (hd : 1 ≤ d) (L : ℕ) (s : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 ≤ energyIntegrand d L s t := by
  have h := one_sub_sq_div_nonneg hd L (Ioo_subset_Icc_self ht)
  have h2 : (0 : ℝ) ≤ 2 - 2 * t := by linarith [ht.2]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) h) (Real.rpow_nonneg h2 _)

/-- The integrand with the weight of Lemma 1, split at the two end points. -/
private theorem energyIntegrand_mul_weight (d L : ℕ) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    energyIntegrand d L s t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) =
      (dimPoly d L : ℝ) ^ 2 * 2 ^ (-s / 2) *
        (1 - (jacobiPoly d L).eval t ^ 2 / (jacobiPoly d L).eval 1 ^ 2) *
        (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 + t := by linarith [ht.1]
  have hsplit : (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) =
      (1 - t) ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2) := by
    rw [← Real.rpow_add h1]
    ring_nf
  rw [energyIntegrand, show 2 - 2 * t = 2 * (1 - t) by ring, Real.mul_rpow zero_le_two h1.le,
    show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1.le h2.le, hsplit]
  ring

/-- The upper bound of Lemma 4 makes the integral finite for `s < d + 2`. -/
private theorem integrableOn_energyIntegrand (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : s < d + 2) :
    IntegrableOn (fun t ↦ energyIntegrand d L s t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1))
      (Ioo (-1) 1) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  set A : ℝ := 2 * ((L : ℝ) ^ 2 + L * d) / (d + 2)
  have hbound : IntegrableOn (fun t : ℝ ↦ (dimPoly d L : ℝ) ^ 2 * 2 ^ (-s / 2) * A *
      ((1 - t) ^ ((d : ℝ) / 2 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1))) (Ioo (-1) 1) :=
    (Polynomial.integrableOn_jacobiWeight_iff.2 ⟨by linarith, by linarith⟩).const_mul _
  refine hbound.mono' ?_ ?_
  · exact ((measurable_energyIntegrand d L s).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 + t := by linarith [ht.1]
  rw [Real.norm_of_nonneg (mul_nonneg (energyIntegrand_nonneg hd L s ht)
    (Real.rpow_nonneg (by nlinarith [mul_pos h1 h2]) _)), energyIntegrand_mul_weight d L s ht]
  have hy := one_sub_sq_jacobiPoly_le hd L (s := 1 - t) h1.le (by linarith [ht.1])
  rw [sub_sub_cancel] at hy
  have hpow : (1 - t) ^ ((d : ℝ) / 2 - s / 2) =
      (1 - t) * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) := by
    conv_rhs => arg 1; rw [← Real.rpow_one (1 - t)]
    rw [← Real.rpow_add h1]
    ring_nf
  have : 0 ≤ (dimPoly d L : ℝ) ^ 2 * 2 ^ (-s / 2) := by positivity
  calc (dimPoly d L : ℝ) ^ 2 * 2 ^ (-s / 2) *
        (1 - (jacobiPoly d L).eval t ^ 2 / (jacobiPoly d L).eval 1 ^ 2) *
        (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1)
      ≤ (dimPoly d L : ℝ) ^ 2 * 2 ^ (-s / 2) * (A * (1 - t)) *
        (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) := by
        gcongr
    _ = _ := by rw [hpow]; ring

/-- The lower bound of Lemma 4 makes the integral diverge for `s ≥ d + 2`, `L ≥ 1`. -/
private theorem not_integrableOn_energyIntegrand (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {s : ℝ}
    (hs : d + 2 ≤ s) :
    ¬IntegrableOn (fun t ↦ energyIntegrand d L s t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1))
      (Ioo (-1) 1) := by
  intro hint
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  obtain ⟨k₀, hk₀, hlow⟩ := le_one_sub_sq_jacobiPoly hd L
  set A : ℝ := 2 * ((L : ℝ) ^ 2 + L * d) / (d + 2)
  have : 0 < A := by
    have : (0 : ℝ) < (L : ℝ) ^ 2 + L * d := by positivity
    positivity
  set δ : ℝ := min 1 (A / (2 * k₀))
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  set c : ℝ := (dimPoly d L : ℝ) ^ 2 * 2 ^ (-s / 2) * (A / 2) * (1 / 2) with hc
  have hπ : (0 : ℝ) < dimPoly d L := Nat.cast_pos.2 (dimPoly_pos d L)
  have hc0 : 0 < c := by positivity
  set a : ℝ := (d : ℝ) / 2 - s / 2 with ha
  -- near `t = 1` the integrand is at least `c (1 - t)^a`
  have hpow : IntegrableOn (fun t : ℝ ↦ c * (1 - t) ^ a) (Ioo (1 - δ) 1) := by
    refine (hint.mono_set (Ioo_subset_Ioo_left (by linarith))).mono'
      (by exact (Measurable.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have ht0 : 0 < t := by linarith [ht.1]
    have htm : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ht.2⟩
    rw [Real.norm_of_nonneg (mul_nonneg hc0.le (Real.rpow_nonneg h1.le _)),
      energyIntegrand_mul_weight d L s htm]
    have hsmall : (1 - t) * k₀ ≤ A / 2 := by
      have : 1 - t ≤ A / (2 * k₀) := le_trans (by linarith [ht.1]) (min_le_right 1 _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have hy : A / 2 * (1 - t) ≤
        1 - (jacobiPoly d L).eval t ^ 2 / (jacobiPoly d L).eval 1 ^ 2 := by
      have h := hlow (1 - t) ⟨h1.le, by linarith⟩
      rw [sub_sub_cancel] at h
      nlinarith [mul_le_mul_of_nonneg_left hsmall h1.le]
    have hw : (1 : ℝ) / 2 ≤ (1 + t) ^ ((d : ℝ) / 2 - 1) := by
      calc (1 : ℝ) / 2 = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
        _ ≤ (1 + t) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.2]) (by norm_num)
        _ ≤ (1 + t) ^ ((d : ℝ) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hsplit : (1 - t) ^ a = (1 - t) * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) := by
      conv_rhs => arg 1; rw [← Real.rpow_one (1 - t)]
      rw [← Real.rpow_add h1, ha]
      ring_nf
    have hy0 : 0 ≤ A / 2 * (1 - t) := mul_nonneg (by positivity) h1.le
    calc c * (1 - t) ^ a
        = (dimPoly d L : ℝ) ^ 2 * 2 ^ (-s / 2) * (A / 2 * (1 - t)) *
          (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 / 2) := by rw [hsplit, hc]; ring
      _ ≤ _ := by
        gcongr
        exact mul_nonneg (mul_nonneg (by positivity) (hy0.trans hy)) (Real.rpow_nonneg h1.le _)
  have h2 : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ a) (Ioo (1 - δ) 1) := by
    have h := hpow.const_mul c⁻¹
    simp only [inv_mul_cancel_left₀ hc0.ne'] at h
    exact h
  have h3 : IntegrableOn (fun x : ℝ ↦ x ^ a) (Ioo 0 δ) := by
    have hmp : MeasurePreserving (fun x : ℝ ↦ 1 - x) volume volume :=
      Measure.measurePreserving_sub_left volume 1
    have h := (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding).2 h2
    have e : (fun x : ℝ ↦ 1 - x) ⁻¹' Ioo (1 - δ) 1 = Ioo 0 δ := by
      rw [preimage_const_sub_Ioo, sub_self, sub_sub_cancel]
    rw [e] at h
    simpa only [Function.comp_def, sub_sub_cancel] using h
  have h4 := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ0).1 h3
  rw [ha] at h4
  linarith

/-- Corollary 1 and Lemma 1 for the expected energy, with values in `[0, ∞]`. -/
private theorem lintegral_rieszEnergy_eq (hd : 1 ≤ d) (L : ℕ) (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (rieszEnergy s x) ∂harmonicEnsemble d L =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) * ∫⁻ t in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (energyIntegrand d L s t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1)) := by
  obtain ⟨v⟩ : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hf : Measurable fun p : Sph d × Sph d ↦ ENNReal.ofReal (dist p.1 p.2 ^ s)⁻¹ := by fun_prop
  have h0 : ∀ a b : Sph d, 0 ≤ (dist a b ^ s)⁻¹ := fun a b ↦
    inv_nonneg.2 (Real.rpow_nonneg dist_nonneg s)
  have e : ∀ x : Fin (dimPoly d L) → Sph d, ENNReal.ofReal (rieszEnergy s x) =
      ∑ i, ∑ j with j ≠ i, ENNReal.ofReal (dist (x i) (x j) ^ s)⁻¹ := fun x ↦ by
    rw [rieszEnergy, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ h0 _ _]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ h0 _ _
  simp_rw [e]
  rw [harmonicEnsemble, lintegral_sum_pairs_dppMeasure (isProjectionKernel_harmonicKernel hd L)
    (hasTrace_harmonicKernel d L) hf]
  have hg : Measurable fun t ↦ ENNReal.ofReal (energyIntegrand d L s t) :=
    (measurable_energyIntegrand d L s).ennreal_ofReal
  have e2 : ∀ p : Sph d × Sph d, ENNReal.ofReal (intensityTwo (harmonicKernel d L) p) *
      ENNReal.ofReal (dist p.1 p.2 ^ s)⁻¹ =
        ENNReal.ofReal (energyIntegrand d L s (sphInner p.1 p.2)) := fun p ↦ by
    rw [← ENNReal.ofReal_mul' (h0 _ _), ← div_eq_mul_inv, intensityTwo_div_dist]
  simp_rw [e2]
  rw [lintegral_prod_sphInner v hg, lintegral_sphInner hd v hg]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [ENNReal.ofReal_mul (energyIntegrand_nonneg hd L s ht)]

private theorem lintegral_rieszEnergy_lt_top_iff_integrableOn (hd : 1 ≤ d) (L : ℕ) (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (rieszEnergy s x) ∂harmonicEnsemble d L < ⊤ ↔
      IntegrableOn (fun t ↦ energyIntegrand d L s t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1))
        (Ioo (-1) 1) := by
  have hκ : 0 < sphereArea (d - 1) / sphereArea d := div_pos (sphereArea_pos _) (sphereArea_pos _)
  have hm : AEStronglyMeasurable
      (fun t ↦ energyIntegrand d L s t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1))
      (volume.restrict (Ioo (-1) 1)) :=
    ((measurable_energyIntegrand d L s).mul (by fun_prop)).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[volume.restrict (Ioo (-1) 1)]
      fun t ↦ energyIntegrand d L s t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (energyIntegrand_nonneg hd L s ht)
      (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
  rw [lintegral_rieszEnergy_eq hd, IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hm h0,
    ← lt_top_iff_ne_top]
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩
  exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.2 hκ).ne'

/-- **Theorem 1**, first part: the expected energy is finite if and only if `s < d + 2`. For
`L = 0` there is only one point and the energy is `0`. -/
theorem lintegral_rieszEnergy_lt_top_iff (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (rieszEnergy s x) ∂harmonicEnsemble d L < ⊤ ↔ s < d + 2 := by
  rw [lintegral_rieszEnergy_lt_top_iff_integrableOn hd]
  refine ⟨fun h ↦ ?_, integrableOn_energyIntegrand hd L⟩
  by_contra hs
  exact not_integrableOn_energyIntegrand hd hL (not_lt.1 hs) h

/-- The Riesz energy of the harmonic ensemble is integrable for `s < d + 2`. -/
theorem integrable_rieszEnergy_harmonicEnsemble (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : s < d + 2) :
    Integrable (rieszEnergy s) (harmonicEnsemble d L) := by
  have hm : Measurable fun x : Fin (dimPoly d L) → Sph d ↦ rieszEnergy s x := by
    unfold rieszEnergy
    exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ by fun_prop
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (.of_forall fun x ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      inv_nonneg.2 (Real.rpow_nonneg dist_nonneg s))).1 (lt_top_iff_ne_top.1 ?_)
  exact (lintegral_rieszEnergy_lt_top_iff_integrableOn hd L s).2
    (integrableOn_energyIntegrand hd L hs)

/-- The function `ρ₂(x, y) ‖x - y‖^{-s}` is integrable for `s < d + 2`. -/
theorem integrable_intensityTwo_harmonicKernel_div (hd : 1 ≤ d) (L : ℕ) {s : ℝ}
    (hs : s < d + 2) :
    Integrable (fun p ↦ intensityTwo (harmonicKernel d L) p / dist p.1 p.2 ^ s)
      ((normSurface d).prod (normSurface d)) := by
  obtain ⟨v⟩ : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hg := measurable_energyIntegrand d L s
  simp only [intensityTwo_div_dist]
  rw [integrable_prod_sphInner_iff v hg, integrable_sphInner_iff hd v hg]
  exact integrableOn_energyIntegrand hd L hs

/-- The expected energy, before the evaluation of the integral. -/
theorem integral_rieszEnergy_harmonicEnsemble_eq_sub (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hsd : s < d) :
    ∫ x, rieszEnergy s x ∂harmonicEnsemble d L =
      (dimPoly d L : ℝ) ^ 2 * contEnergy d s -
        (dimPoly d L : ℝ) ^ 2 * sphereArea (d - 1) /
          ((jacobiPoly d L).eval 1 ^ 2 * (2 ^ (s / 2) * sphereArea d)) *
            ∫ t in Ioo (-1 : ℝ) 1, (jacobiPoly d L).eval t ^ 2 *
              (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) := by
  obtain ⟨v⟩ : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hg := measurable_energyIntegrand d L s
  rw [harmonicEnsemble, integral_rieszEnergy_dppMeasure (isProjectionKernel_harmonicKernel hd L)
    (hasTrace_harmonicKernel d L)]
  simp only [intensityTwo_div_dist]
  rw [integral_prod_sphInner v hg]
  have e : ∀ u : Sph d, energyIntegrand d L s (sphInner u v) =
      (dimPoly d L : ℝ) ^ 2 * (dist u v ^ s)⁻¹ -
        (dimPoly d L : ℝ) ^ 2 / (jacobiPoly d L).eval 1 ^ 2 *
          ((jacobiPoly d L).eval (sphInner u v) ^ 2 / dist u v ^ s) := fun u ↦ by
    rw [energyIntegrand, ← inv_dist_rpow_eq]
    ring
  have h1 := integrable_inv_dist_rpow hd hsd v
  have h2 : Integrable (fun u ↦ (jacobiPoly d L).eval (sphInner u v) ^ 2 / dist u v ^ s)
      (normSurface d) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((jacobiPoly d L).continuous.pow 2).continuousOn (s := Icc (-1 : ℝ) 1)
    have hm : Measurable fun u : Sph d ↦ (jacobiPoly d L).eval (sphInner u v) ^ 2 :=
      ((jacobiPoly d L).continuous.measurable.comp
        (continuous_sphInner.comp (continuous_id.prodMk continuous_const)).measurable).pow_const 2
    simp only [div_eq_mul_inv]
    exact h1.bdd_mul (c := C) hm.aestronglyMeasurable
      (.of_forall fun u ↦ hC _ (sphInner_mem_Icc u v))
  simp only [e]
  rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    integral_inv_dist_rpow hd, integral_jacobiPoly_sq_div_dist hd]
  ring

/-- **Theorem 1**, the formula. It holds for `-2 < s < d`. -/
theorem integral_rieszEnergy_harmonicEnsemble (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : -2 < s)
    (hsd : s < d) :
    ∫ x, rieszEnergy s x ∂harmonicEnsemble d L =
      (dimPoly d L : ℝ) ^ 2 * contEnergy d s -
        2 ^ (d - 1 - s) * sphereArea (d - 1) * (dimPoly d L : ℝ) ^ 2 /
            ((jacobiPoly d L).eval 1 ^ 2 * sphereArea d) *
          (Real.Gamma ((d - s) / 2) /
            (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2))) *
          constL s d L * hypF d L s := by
  rw [integral_rieszEnergy_harmonicEnsemble_eq_sub hd L hsd, integral_jacobiPoly_sq hd L hs hsd]
  have e : (2 : ℝ) ^ ((d : ℝ) - 1 - s) = 2 ^ ((d : ℝ) - 1 - s / 2) * (2 ^ (s / 2))⁻¹ := by
    rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
    ring_nf
  rw [e]
  ring

end HarmonicEnsemble
