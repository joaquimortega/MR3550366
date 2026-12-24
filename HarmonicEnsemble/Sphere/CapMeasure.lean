/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.Annulus
public import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Isometries of the sphere and the measure of the caps (M02)

The group of linear isometries of `ℝ^{d+1}` is transitive on `𝕊^d` and preserves the geodesic
distance, the surface measure `σ` and the space `Π_L`. Hence the normalized measure `σ̃(B(u, r))`
of a cap does not depend on its centre. It is comparable to `r^d`, and it is continuous in `r`,
uniformly in the sense that it changes by a factor close to `1` when `r` does
(`HarmonicEnsemble.exists_surface_cap_diff_le`). The averaging lemmas `exists_le_card_mem_cap` and
`exists_card_mem_cap_le` give, for a finite set of `n` points, an isometry after which a given cap
of radius `r` has at least (at most) `n σ̃(B(r))` of them.

These are the facts on caps used in J. Marzo and J. Ortega-Cerdà, *Equidistribution of Fekete points
on the sphere*.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The normalized surface measure `σ̃` is a probability measure. -/
instance isProbabilityMeasure_normSurface (d : ℕ) : IsProbabilityMeasure (normSurface d) := by
  have : NeZero (surface d) := ⟨surface_ne_zero d⟩
  unfold normSurface
  infer_instance

/-- `σ̃(s) = σ(s) / σ(𝕊^d)`. -/
theorem normSurface_real_eq (s : Set (Sph d)) :
    (normSurface d).real s = (surface d).real s / (surface d).real univ := by
  simp [normSurface, measureReal_def, div_eq_inv_mul]

/-- The surface measure of the sphere is positive. -/
theorem surface_real_univ_pos (d : ℕ) : 0 < (surface d).real univ := by
  have : NeZero (surface d) := ⟨surface_ne_zero d⟩
  exact measureReal_univ_pos

/-- A linear isometry of `ℝ^{d+1}` acts on the sphere. -/
def sphMap (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (u : Sph d) : Sph d := ⟨T u, by simp⟩

/-- Isometries preserve the geodesic distance. -/
theorem geoDist_sphMap (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (u v : Sph d) : geoDist (sphMap T u) (sphMap T v) = geoDist u v := by
  simp [geoDist, sphMap, LinearIsometryEquiv.inner_map_map]

/-- The action of `T.symm` on the sphere is a left inverse of the action of `T`. -/
theorem sphMap_symm_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (u : Sph d) :
    sphMap T.symm (sphMap T u) = u :=
  Subtype.ext (T.symm_apply_apply _)

/-- Isometries preserve the surface measure. -/
theorem measurePreserving_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    MeasurePreserving (sphMap T) (surface d) (surface d) :=
  measurePreserving_sphereMap T _ fun _ ↦ rfl

/-- `Π_L` is invariant under isometries: if `Q ∈ Π_L` then `Q ∘ T ∈ Π_L`. -/
theorem exists_mem_polySpace_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) {L : ℕ}
    {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d L) :
    ∃ R ∈ polySpace d L, ∀ u, R u = Q (sphMap T u) := by
  obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
  set f : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℂ := fun i ↦
    ∑ j, MvPolynomial.C ((T (EuclideanSpace.single j 1) i : ℝ) : ℂ) * MvPolynomial.X j with hf
  have hdeg : ∀ i, (f i).totalDegree ≤ 1 := fun i ↦ by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  refine ⟨evalSph d (MvPolynomial.aeval f q), mem_polySpace.2 ⟨_, ?_, rfl⟩, fun u ↦ ?_⟩
  · exact (MvPolynomial.totalDegree_aeval_le q fun i _ ↦ hdeg i).trans (by simpa using hq)
  set x : Fin (d + 1) → ℂ := fun i ↦ (((u : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ) with hx
  have hT : ∀ i, MvPolynomial.aeval x (f i) =
      (((sphMap T u : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ) := fun i ↦ by
    have hu : (u : EuclideanSpace ℝ (Fin (d + 1))) =
        ∑ j, (u : EuclideanSpace ℝ (Fin (d + 1))) j • EuclideanSpace.single j (1 : ℝ) := by
      have := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_repr
        (u : EuclideanSpace ℝ (Fin (d + 1)))
      simpa using this.symm
    have h : T u = ∑ j, (u : EuclideanSpace ℝ (Fin (d + 1))) j •
        T (EuclideanSpace.single j 1) := by
      conv_lhs => rw [hu]
      simp only [map_sum, map_smul]
    change _ = ((T u i : ℝ) : ℂ)
    rw [h]
    simp [hf, hx, mul_comm]
  rw [evalSph_apply, evalSph_apply, ← MvPolynomial.coe_aeval_eq_eval]
  change MvPolynomial.aeval x (MvPolynomial.aeval f q) = MvPolynomial.aeval _ q
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [hT]

/-- The isometries are transitive on the sphere. -/
theorem exists_sphMap_eq (u v : Sph d) :
    ∃ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      sphMap T u = v := by
  refine ⟨(ℝ ∙ ((u : EuclideanSpace ℝ (Fin (d + 1))) - v))ᗮ.reflection, Subtype.ext ?_⟩
  exact Submodule.reflection_sub (by simp)

/-- The measure of a cap does not depend on its centre. -/
theorem normSurface_cap_eq (u v : Sph d) (r : ℝ) :
    (normSurface d).real (cap u r) = (normSurface d).real (cap v r) := by
  obtain ⟨T, rfl⟩ := exists_sphMap_eq u v
  have h : sphMap T ⁻¹' cap (sphMap T u) r = cap u r := by
    ext w
    change geoDist (sphMap T u) (sphMap T w) < r ↔ geoDist u w < r
    rw [geoDist_sphMap]
  rw [normSurface_real_eq, normSurface_real_eq, ← h, measureReal_def, measureReal_def,
    (measurePreserving_sphMap T).measure_preimage
      (isOpen_cap _ _).measurableSet.nullMeasurableSet, ← measureReal_def]

/-- A cap of positive radius has positive measure. -/
theorem normSurface_cap_pos (u : Sph d) {r : ℝ} (hr : 0 < r) :
    0 < (normSurface d).real (cap u r) := by
  rw [normSurface_real_eq]
  exact div_pos (ENNReal.toReal_pos (surface_cap_ne_zero u hr) (measure_ne_top _ _))
    (surface_real_univ_pos d)

/-- A cap of radius larger than `π` is the whole sphere. -/
theorem cap_eq_univ (u : Sph d) {r : ℝ} (hr : Real.pi < r) : cap u r = univ :=
  eq_univ_of_forall fun w ↦ (geoDist_le_pi u w).trans_lt hr

/-- `σ̃(B(u, r)) ≃ r^d`. -/
theorem exists_normSurface_cap_bounds (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (u : Sph d) (r : ℝ), 0 < r → r ≤ 4 →
      c * r ^ d ≤ (normSurface d).real (cap u r) ∧ (normSurface d).real (cap u r) ≤ C * r ^ d := by
  obtain ⟨c, C, hc, h⟩ := exists_surface_ball_bounds hd
  obtain ⟨K, hK⟩ := exists_surface_ball_le hd
  have hS := surface_real_univ_pos d
  have : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨c / 2 ^ d / (surface d).real univ, (K + 1) / (surface d).real univ, by positivity,
    by positivity, fun u r hr hr4 ↦ ?_⟩
  have h1 : (c : ℝ) * (r / 2) ^ d ≤ (surface d).real (cap u r) := by
    have := ENNReal.toReal_mono (measure_ne_top _ _)
      ((h u (r / 2) (by positivity) (by linarith)).1.trans
        (measure_mono (ball_half_subset_cap u r)))
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at this
  have h2 : (surface d).real (cap u r) ≤ K * r ^ d := by
    have := ENNReal.toReal_mono (by finiteness)
      ((measure_mono (cap_subset_ball u r)).trans (hK u r hr))
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at this
  have h3 : (c : ℝ) / 2 ^ d * r ^ d ≤ (surface d).real (cap u r) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    exact h1
  have h4 : (surface d).real (cap u r) ≤ (K + 1) * r ^ d := h2.trans (by gcongr; linarith)
  rw [normSurface_real_eq]
  constructor
  · rw [div_mul_eq_mul_div]
    gcongr
  · rw [div_mul_eq_mul_div]
    gcongr

/-- The measure of a cap changes little when its radius is multiplied by a number close to `1`,
uniformly in the radius. -/
theorem exists_normSurface_cap_le_mul (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ (u : Sph d) (r r' : ℝ), 0 < r → (1 - t) * r ≤ r' →
      (normSurface d).real (cap u r) ≤ (1 + η) * (normSurface d).real (cap u r') := by
  obtain ⟨t, ht0, ht1, h⟩ := exists_surface_cap_diff_le (d := d) hd
    (η := (η / (1 + η)).toNNReal) (Real.toNNReal_pos.2 (by positivity))
  refine ⟨t, ht0, ht1, fun u r r' hr hrr ↦ ?_⟩
  rw [normSurface_real_eq, normSurface_real_eq, ← mul_div_assoc]
  have hS := surface_real_univ_pos d
  gcongr
  have h1 := h u r hr
  have h2 : (surface d).real (cap u r \ cap u ((1 - t) * r)) ≤
      η / (1 + η) * (surface d).real (cap u r) := by
    have := ENNReal.toReal_mono (by finiteness) h1
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ (by positivity)] at this
  have h3 : (surface d).real (cap u r) ≤ (surface d).real (cap u r \ cap u ((1 - t) * r)) +
      (surface d).real (cap u r') := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro w hw
    by_cases hw' : w ∈ cap u ((1 - t) * r)
    · exact Or.inr (lt_of_lt_of_le hw' hrr)
    · exact Or.inl ⟨hw, hw'⟩
  have h4 : (1 + η) * (η / (1 + η) * (surface d).real (cap u r)) =
      η * (surface d).real (cap u r) := by
    field_simp
  nlinarith

/-- The measure of a cap is a continuous function of its radius `r > 0`. -/
theorem continuousAt_normSurface_cap (hd : 1 ≤ d) (u : Sph d) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun s ↦ (normSurface d).real (cap u s)) r := by
  refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  obtain ⟨t, ht0, ht1, h⟩ := exists_normSurface_cap_le_mul (d := d) hd (half_pos hε)
  refine ⟨t * r, mul_pos ht0 hr, fun s hs ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hs
  have htr : t * r < r := mul_lt_of_lt_one_left hr ht1
  have h1 := h u r s hr (by linarith)
  have h2 := h u s r (by linarith) (by
    have : (1 - t) * s ≤ (1 - t) * (r + t * r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : 0 ≤ t * (t * r) := by positivity
    linarith)
  have h3 : (normSurface d).real (cap u r) ≤ 1 := measureReal_le_one
  have h4 : (normSurface d).real (cap u s) ≤ 1 := measureReal_le_one
  have h5 : ε / 2 * (normSurface d).real (cap u r) ≤ ε / 2 :=
    mul_le_of_le_one_right (by positivity) h3
  have h6 : ε / 2 * (normSurface d).real (cap u s) ≤ ε / 2 :=
    mul_le_of_le_one_right (by positivity) h4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem natCard_mem_cap {n : ℕ} (w : Fin n → Sph d) (r : ℝ) (u : Sph d) :
    (Nat.card {j // w j ∈ cap u r} : ℝ) =
      ∑ j, (cap (w j) r).indicator (1 : Sph d → ℝ) u := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : w j ∈ cap u r ↔ u ∈ cap (w j) r := by
    change geoDist u (w j) < r ↔ geoDist (w j) u < r
    rw [geoDist_comm]
  simp [indicator_apply, h]

private theorem integrable_indicator_cap (z : Sph d) (r : ℝ) :
    Integrable ((cap z r).indicator (1 : Sph d → ℝ)) (normSurface d) :=
  (integrable_const (1 : ℝ)).indicator (isOpen_cap z r).measurableSet

private theorem natCard_sphMap_mem_cap {n : ℕ} (w : Fin n → Sph d) (r : ℝ) (v : Sph d)
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    Nat.card {j // sphMap T (w j) ∈ cap (sphMap T v) r} = Nat.card {j // w j ∈ cap v r} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
  change geoDist (sphMap T v) (sphMap T (w j)) < r ↔ geoDist v (w j) < r
  rw [geoDist_sphMap]

private theorem integrable_natCard_mem_cap {n : ℕ} (w : Fin n → Sph d) (r : ℝ) :
    Integrable (fun u ↦ (Nat.card {j // w j ∈ cap u r} : ℝ)) (normSurface d) := by
  simp only [natCard_mem_cap]
  exact integrable_finsetSum _ fun j _ ↦ integrable_indicator_cap (w j) r

/-- Averages over the centre of a cap: `∫ #{j | w_j ∈ B(u, r)} dσ̃(u) = n σ̃(B(r))`. -/
theorem integral_card_mem_cap {n : ℕ} (w : Fin n → Sph d) (r : ℝ) (v : Sph d) :
    ∫ u, (Nat.card {j // w j ∈ cap u r} : ℝ) ∂(normSurface d) =
      n * (normSurface d).real (cap v r) := by
  simp only [natCard_mem_cap]
  rw [integral_finsetSum _ fun j _ ↦ integrable_indicator_cap (w j) r]
  have h : ∀ j, ∫ u, (cap (w j) r).indicator 1 u ∂(normSurface d) =
      (normSurface d).real (cap v r) := fun j ↦ by
    rw [integral_indicator_one (isOpen_cap _ _).measurableSet, normSurface_cap_eq]
  simp [h]

/-- After an isometry, a given cap has at least the mean number of points. -/
theorem exists_le_card_mem_cap {n : ℕ} (w : Fin n → Sph d) (u : Sph d) (r : ℝ) :
    ∃ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      n * (normSurface d).real (cap u r) ≤ Nat.card {j // sphMap T (w j) ∈ cap u r} := by
  obtain ⟨v, hv⟩ := exists_integral_le (integrable_natCard_mem_cap w r)
  rw [integral_card_mem_cap w r u] at hv
  obtain ⟨T, rfl⟩ := exists_sphMap_eq v u
  exact ⟨T, by rwa [natCard_sphMap_mem_cap]⟩

/-- After an isometry, a given cap has at most the mean number of points. -/
theorem exists_card_mem_cap_le {n : ℕ} (w : Fin n → Sph d) (u : Sph d) (r : ℝ) :
    ∃ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      (Nat.card {j // sphMap T (w j) ∈ cap u r} : ℝ) ≤ n * (normSurface d).real (cap u r) := by
  obtain ⟨v, hv⟩ := exists_le_integral (integrable_natCard_mem_cap w r)
  rw [integral_card_mem_cap w r u] at hv
  obtain ⟨T, rfl⟩ := exists_sphMap_eq v u
  exact ⟨T, by rwa [natCard_sphMap_mem_cap]⟩

/-- The geodesic distance is continuous in both variables. -/
theorem continuous_geoDist_prod : Continuous fun x : Sph d × Sph d ↦ geoDist x.1 x.2 := by
  unfold geoDist
  fun_prop

end HarmonicEnsemble
