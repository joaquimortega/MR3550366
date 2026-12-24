/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Dpp
public import HarmonicEnsemble.Energy.Harmonic
import HarmonicEnsemble.Linear.Constant

/-!
# The variance of the smooth linear statistics

Proposition 3 of the paper.

## Implementation notes

The paper uses Toeplitz operators for the upper bound and the asymptotics (2) for the lower bound.
Here both bounds come from the exact value `∑ᵢ Var(𝒳(xᵢ)) = π_L d / (2L + d)`, computed with
formula (34), Lemma 1 and the norm of the Jacobi polynomial.

NOTEBOOK: in the paper `(1/2) ∬ |K|² (ψ(x) - ψ(y))²` is equal to `tr T_{ψ²} - tr T_ψ²`; it is
printed with the opposite sign.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Manifold ContDiff

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The norm of `P_L^{(d/2, d/2-1)}` as an integral on `(-1, 1)`. -/
private theorem integral_one_sub_rpow_mul_sq (hd : 1 ≤ d) (L : ℕ) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ ((d : ℝ) / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) *
        (jacobiPoly d L).eval t ^ 2 =
      2 ^ d * (Real.Gamma (L + (d : ℝ) / 2 + 1) * Real.Gamma (L + (d : ℝ) / 2) /
        ((2 * L + d) * (L.factorial * Real.Gamma (L + d)))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h := Polynomial.integral_jacobi_mul_jacobi_jacobiMeasure (α := (d : ℝ) / 2)
    (β := (d : ℝ) / 2 - 1) (by linarith) (by linarith) L L
  rw [ite_eq_left rfl, Polynomial.integral_jacobiMeasure] at h
  have e : (d : ℝ) / 2 + ((d : ℝ) / 2 - 1) + 1 = d := by ring
  have e1 : 2 * (L : ℝ) + d / 2 + (d / 2 - 1) + 1 = 2 * L + d := by ring
  have e2 : (L : ℝ) + ((d : ℝ) / 2 - 1) + 1 = L + d / 2 := by ring
  have e3 : (L : ℝ) + d / 2 + (d / 2 - 1) + 1 = L + d := by ring
  rw [Polynomial.jacobiNormSq_eq_div (by rw [e1]; positivity), e, e1, e2, e3,
    Real.rpow_natCast] at h
  have : Real.Gamma ((L : ℝ) + d) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have : 2 * (L : ℝ) + d ≠ 0 := by positivity
  have h' : ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ ((d : ℝ) / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) *
      (jacobiPoly d L).eval t ^ 2 = _ :=
    (setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      simp only [jacobiPoly, sq]; ring).trans h
  rw [h']
  field_simp

/-- A continuous function on the sphere, or on its square, is integrable. -/
private theorem integrable_of_continuous {f : Sph d × Sph d → ℝ} (hf : Continuous f) :
    Integrable f ((normSurface d).prod (normSurface d)) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace f)

private theorem continuous_norm_sq_harmonicKernel (d L : ℕ) :
    Continuous fun p : Sph d × Sph d ↦ ‖harmonicKernel d L p.1 p.2‖ ^ 2 :=
  (continuous_harmonicKernel d L).norm.pow 2

/-- `∬ (1 - ⟨x, y⟩) |K_L(x, y)|² = π_L d / (2L + d)`. -/
private theorem integral_one_sub_sphInner_mul_norm_sq (hd : 1 ≤ d) (L : ℕ) :
    ∫ p : Sph d × Sph d, (1 - sphInner p.1 p.2) * ‖harmonicKernel d L p.1 p.2‖ ^ 2
        ∂(normSurface d).prod (normSurface d) = dimPoly d L * (d : ℝ) / (2 * L + d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set B : ℝ := (dimPoly d L : ℝ) / (jacobiPoly d L).eval 1 with hB
  set g : ℝ → ℝ := fun t ↦ (1 - t) * (B ^ 2 * (jacobiPoly d L).eval t ^ 2) with hg
  have hgm : Measurable g := by
    have := (jacobiPoly d L).continuous
    exact (by fun_prop : Continuous g).measurable
  obtain ⟨v⟩ := nonempty_sph d
  have e1 : ∀ p : Sph d × Sph d, (1 - sphInner p.1 p.2) * ‖harmonicKernel d L p.1 p.2‖ ^ 2 =
      g (sphInner p.1 p.2) := fun p ↦ by rw [norm_sq_harmonicKernel]
  have e2 : EqOn (fun t ↦ g t * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1))
      (fun t ↦ B ^ 2 * ((1 - t) ^ ((d : ℝ) / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) *
        (jacobiPoly d L).eval t ^ 2)) (Ioo (-1) 1) := by
    intro t ht
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : 0 < 1 + t := by linarith [ht.1]
    have hsplit : (1 - t) ^ ((d : ℝ) / 2) = (1 - t) ^ ((d : ℝ) / 2 - 1) * (1 - t) := by
      rw [← Real.rpow_add_one h1.ne', sub_add_cancel]
    simp only [hg]
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1.le h2.le, hsplit]
    ring
  simp_rw [e1]
  rw [integral_prod_sphInner v hgm, integral_sphInner hd v hgm,
    setIntegral_congr_fun measurableSet_Ioo e2, integral_const_mul,
    integral_one_sub_rpow_mul_sq hd]
  have hA := sphereArea_div_mul_dimPoly_div hd L
  rw [← hB] at hA
  have hB' : B = _ := dimPoly_div_eval_one hd L
  have : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have : Real.Gamma (L + (d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have : Real.Gamma (L + (d : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have : Real.Gamma (d : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have : (d : ℝ) ≠ 0 := by positivity
  have : 2 * (L : ℝ) + d ≠ 0 := by positivity
  have : (L : ℝ) + d / 2 ≠ 0 := by positivity
  rw [show ∀ k I : ℝ, k * (B ^ 2 * I) = k * B * (B * I) from fun k I ↦ by ring, hA, hB',
    dimPoly_eq_Gamma hd, Real.Gamma_add_one (s := (L : ℝ) + d / 2) (by assumption),
    Real.Gamma_add_one (s := (d : ℝ)) (by assumption), Real.Gamma_nat_eq_factorial]
  have e2d : (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have : (L.factorial : ℝ) ≠ 0 := by positivity
  rw [e2d]
  field_simp

private theorem continuous_coordSph (i : Fin (d + 1)) :
    Continuous fun u : Sph d ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i := by fun_prop

/-- Formula (34) for a bounded continuous function and the harmonic ensemble. -/
private theorem variance_linStat_eq (hd : 1 ≤ d) (L : ℕ) {f : Sph d → ℝ} (hf : Continuous f) :
    variance (linStat f) (harmonicEnsemble d L) =
      1 / 2 * ∫ p : Sph d × Sph d, (f p.1 - f p.2) ^ 2 * ‖harmonicKernel d L p.1 p.2‖ ^ 2
        ∂(normSurface d).prod (normSurface d) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_abs.comp hf)).bddAbove
  have hM' : ∀ x, |f x| ≤ M := fun x ↦ hM (mem_range_self x)
  have hm : Measurable (linStat (n := dimPoly d L) f) :=
    Finset.measurable_sum _ fun j _ ↦ hf.measurable.comp (measurable_pi_apply j)
  unfold harmonicEnsemble
  rw [← covariance_self hm.aemeasurable,
    covariance_linStat_dppMeasure (isProjectionKernel_harmonicKernel hd L)
      (hasTrace_harmonicKernel d L) hf.measurable hf.measurable hM' hM']
  simp only [sq]

/-- `(1/2) ∑ᵢ (xᵢ - yᵢ)² = 1 - ⟨x, y⟩`. -/
private theorem sum_sub_coord_sq (x y : Sph d) :
    ∑ i, ((x : EuclideanSpace ℝ (Fin (d + 1))) i - (y : EuclideanSpace ℝ (Fin (d + 1))) i) ^ 2 =
      2 - 2 * sphInner x y := by
  rw [← dist_sq_eq, Subtype.dist_eq, EuclideanSpace.dist_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp only [Real.dist_eq, sq_abs]

/-- The sum of the variances of the coordinate functions, exactly. -/
theorem sum_variance_coord (hd : 1 ≤ d) (L : ℕ) :
    ∑ i, variance (linStat fun u : Sph d ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i)
        (harmonicEnsemble d L) =
      dimPoly d L * (d : ℝ) / (2 * L + d) := by
  have hi : ∀ i : Fin (d + 1), Integrable (fun p : Sph d × Sph d ↦
      ((p.1 : EuclideanSpace ℝ (Fin (d + 1))) i -
        (p.2 : EuclideanSpace ℝ (Fin (d + 1))) i) ^ 2 * ‖harmonicKernel d L p.1 p.2‖ ^ 2)
      ((normSurface d).prod (normSurface d)) := fun i ↦
    integrable_of_continuous <| ((((continuous_coordSph i).comp continuous_fst).sub
      ((continuous_coordSph i).comp continuous_snd)).pow 2).mul
      (continuous_norm_sq_harmonicKernel d L)
  simp_rw [variance_linStat_eq hd L (continuous_coordSph _)]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hi i,
    ← integral_one_sub_sphInner_mul_norm_sq hd L, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [← Finset.sum_mul, sum_sub_coord_sq]
  ring

/-- **Proposition 3**, for the functions of Lipschitz. -/
theorem variance_linStat_le_of_lipschitz (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (M : NNReal) (φ : Sph d → ℝ), LipschitzWith M φ → ∀ L : ℕ, 1 ≤ L →
      variance (linStat φ) (harmonicEnsemble d L) ≤ C * M ^ 2 * (L : ℝ) ^ (d - 1) := by
  obtain ⟨c, C, -, hC, hb⟩ := exists_dimPoly_bounds hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨C * 2 ^ d * d, by positivity, fun M φ hφ L hL ↦ ?_⟩
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hle : variance (linStat φ) (harmonicEnsemble d L) ≤
      M ^ 2 * (dimPoly d L * (d : ℝ) / (2 * L + d)) := by
    rw [variance_linStat_eq hd L hφ.continuous, ← integral_one_sub_sphInner_mul_norm_sq hd L,
      ← integral_const_mul, ← integral_const_mul]
    have hs : Continuous fun p : Sph d × Sph d ↦ sphInner p.1 p.2 := continuous_sphInner
    have h1 : Continuous fun p : Sph d × Sph d ↦ φ p.1 := hφ.continuous.comp continuous_fst
    have h2 : Continuous fun p : Sph d × Sph d ↦ φ p.2 := hφ.continuous.comp continuous_snd
    have hK := continuous_norm_sq_harmonicKernel d L
    refine integral_mono (integrable_of_continuous
        (continuous_const.mul (((h1.sub h2).pow 2).mul hK)))
      (integrable_of_continuous
        (continuous_const.mul ((continuous_const.sub hs).mul hK)))
      fun p ↦ ?_
    have h3 : (φ p.1 - φ p.2) ^ 2 ≤ M ^ 2 * (2 - 2 * sphInner p.1 p.2) := by
      rw [← dist_sq_eq, ← mul_pow, ← sq_abs (φ p.1 - φ p.2), ← Real.dist_eq]
      exact pow_le_pow_left₀ dist_nonneg (hφ.dist_le_mul _ _) 2
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖harmonicKernel d L p.1 p.2‖)
    linarith
  refine hle.trans ?_
  have hpow : (L : ℝ) ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hn : (dimPoly d L : ℝ) ≤ C * 2 ^ d * (L ^ (d - 1) * L) := by
    refine (hb L).2.trans ?_
    rw [← hpow, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hC.le
  have h2 : (dimPoly d L : ℝ) * d / (2 * L + d) ≤ C * 2 ^ d * d * L ^ (d - 1) := by
    rw [div_le_iff₀ (by positivity)]
    calc (dimPoly d L : ℝ) * d ≤ C * 2 ^ d * (L ^ (d - 1) * L) * d :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = C * 2 ^ d * d * L ^ (d - 1) * L := by ring
      _ ≤ C * 2 ^ d * d * L ^ (d - 1) * (2 * L + d) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (M : ℝ) ^ 2 * (dimPoly d L * (d : ℝ) / (2 * L + d))
      ≤ M ^ 2 * (C * 2 ^ d * d * L ^ (d - 1)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = C * 2 ^ d * d * M ^ 2 * L ^ (d - 1) := by ring

/-- A `𝒞¹` function on the sphere is Lipschitz for the chordal distance. -/
private theorem exists_lipschitzWith_of_contMDiff {φ : Sph d → ℝ}
    (hφ : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) 1 φ) : ∃ M : NNReal, LipschitzWith M φ := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨{x | x ≠ 0}, isOpen_ne⟩
  let f : U → EuclideanSpace ℝ (Fin (d + 1)) := fun x ↦
    ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ • (x : EuclideanSpace ℝ (Fin (d + 1)))
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 1 f := by
    intro x
    have h : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖y‖⁻¹ • y) x.val :=
      ((contDiffAt_norm ℝ x.property).inv (norm_ne_zero_iff.2 x.property)).smul contDiffAt_id
    exact contMDiffAt_subtype_iff.2 h.contMDiffAt
  have hmem : ∀ x : U, f x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := fun x ↦ by
    simp only [mem_sphere_zero_iff_norm, f]
    exact norm_smul_inv_norm x.property
  have hr : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (𝓡 d) 1
      (Set.codRestrict f _ hmem) := hf.codRestrict_sphere hmem
  have hφr := hφ.comp hr
  let F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦
    if h : x ≠ 0 then φ (Set.codRestrict f _ hmem ⟨x, h⟩) else 0
  have hF : ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 → ContDiffAt ℝ 1 F x := by
    intro x hx
    have e : (fun y : U ↦ F y.val) = φ ∘ Set.codRestrict f _ hmem := by
      funext y
      exact dite_eq_left y.property
    have h : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, ℝ) 1
        (fun y : U ↦ F y.val) ⟨x, hx⟩ := e ▸ hφr.contMDiffAt
    exact (contMDiffAt_subtype_iff.1 h).contDiffAt
  have hloc : LocallyLipschitzOn (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) F := by
    intro x hx
    obtain ⟨K, t, ht, hL⟩ := (hF x (ne_zero_of_mem_unit_sphere ⟨x, hx⟩)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  obtain ⟨M, hM⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  have hFφ : ∀ u : Sph d, F u.val = φ u := fun u ↦ by
    have hu : u.val ≠ 0 := ne_zero_of_mem_unit_sphere u
    rw [show F u.val = _ from dite_eq_left hu]
    congr 1
    refine Subtype.ext ?_
    change ‖u.val‖⁻¹ • u.val = u.val
    rw [norm_eq_of_mem_sphere u, inv_one, one_smul]
  refine ⟨M, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [← hFφ u, ← hFφ v]
  exact hM.dist_le_mul _ u.property _ v.property

/-- **Proposition 3**, first part: `Var(𝒳(φ)) ≲ L^{d-1}` for `φ ∈ 𝒞¹(𝕊^d)`. -/
theorem variance_linStat_le (hd : 1 ≤ d) {φ : Sph d → ℝ}
    (hφ : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) 1 φ) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      variance (linStat φ) (harmonicEnsemble d L) ≤ C * (L : ℝ) ^ (d - 1) := by
  obtain ⟨M, hM⟩ := exists_lipschitzWith_of_contMDiff hφ
  obtain ⟨C, hC, h⟩ := variance_linStat_le_of_lipschitz hd
  refine ⟨C * M ^ 2 + 1, by positivity, fun L hL ↦ (h M φ hM L hL).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- All the coordinate functions have the same variance. -/
private theorem variance_linStat_coord_eq (hd : 1 ≤ d) (L : ℕ) (i j : Fin (d + 1)) :
    variance (linStat fun u : Sph d ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) j)
        (harmonicEnsemble d L) =
      variance (linStat fun u : Sph d ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i)
        (harmonicEnsemble d L) := by
  let e : Fin (d + 1) → Sph d := fun k ↦ ⟨EuclideanSpace.single k 1, by simp⟩
  obtain ⟨T, hT⟩ := exists_sphMap_eq (e i) (e j)
  have hT' : T (EuclideanSpace.single i 1) = EuclideanSpace.single j 1 :=
    congrArg Subtype.val hT
  have hcoord : ∀ u : Sph d, (sphMap T u : EuclideanSpace ℝ (Fin (d + 1))) j =
      (u : EuclideanSpace ℝ (Fin (d + 1))) i := fun u ↦ by
    have := T.inner_map_map (EuclideanSpace.single i 1) (u : EuclideanSpace ℝ (Fin (d + 1)))
    rw [hT'] at this
    simpa [sphMap, EuclideanSpace.inner_single_left] using this
  have hinv : ∀ x y : Sph d, ‖harmonicKernel d L (sphMap T x) (sphMap T y)‖ ^ 2 =
      ‖harmonicKernel d L x y‖ ^ 2 := fun x y ↦ by
    have : sphInner (sphMap T x) (sphMap T y) = sphInner x y := T.inner_map_map _ _
    rw [norm_sq_harmonicKernel, norm_sq_harmonicKernel, this]
  have hmp : MeasurePreserving (sphMap T) (normSurface d) (normSurface d) :=
    (measurePreserving_sphMap T).smul_measure _
  have hmp2 := hmp.prod hmp
  rw [variance_linStat_eq hd L (continuous_coordSph j),
    variance_linStat_eq hd L (continuous_coordSph i)]
  congr 1
  have hc : Continuous fun p : Sph d × Sph d ↦
      ((p.1 : EuclideanSpace ℝ (Fin (d + 1))) j -
        (p.2 : EuclideanSpace ℝ (Fin (d + 1))) j) ^ 2 * ‖harmonicKernel d L p.1 p.2‖ ^ 2 :=
    ((((continuous_coordSph j).comp continuous_fst).sub
      ((continuous_coordSph j).comp continuous_snd)).pow 2).mul
      (continuous_norm_sq_harmonicKernel d L)
  conv_lhs => rw [← hmp2.map_eq]
  rw [integral_map hmp2.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [Prod.map_fst, Prod.map_snd, hcoord, hinv]

/-- **Proposition 3**, second part: `Var(𝒳(x_i)) ∼ L^{d-1}`. -/
theorem variance_linStat_coord (hd : 1 ≤ d) (i : Fin (d + 1)) : ∃ c C : ℝ, 0 < c ∧ ∀ L : ℕ,
    1 ≤ L → variance (linStat fun u : Sph d ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i)
      (harmonicEnsemble d L) ∈ Icc (c * (L : ℝ) ^ (d - 1)) (C * (L : ℝ) ^ (d - 1)) := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_dimPoly_bounds hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨c * d / ((d + 1) * (d + 2)), C * 2 ^ d * d, by positivity, fun L hL ↦ ?_⟩
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsum : ((d : ℝ) + 1) * variance
      (linStat fun u : Sph d ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i) (harmonicEnsemble d L) =
      dimPoly d L * (d : ℝ) / (2 * L + d) := by
    rw [← sum_variance_coord hd L,
      Finset.sum_congr rfl fun j _ ↦ variance_linStat_coord_eq hd L i j]
    simp
  set V := variance (linStat fun u : Sph d ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i)
    (harmonicEnsemble d L)
  have hpow : (L : ℝ) ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hV : V * ((d + 1) * (2 * L + d)) = dimPoly d L * d := by
    have h2 : 2 * (L : ℝ) + d ≠ 0 := by positivity
    rw [eq_div_iff h2] at hsum
    linear_combination hsum
  have hn : (dimPoly d L : ℝ) ≤ C * 2 ^ d * (L ^ (d - 1) * L) := by
    refine (hb L).2.trans ?_
    rw [← hpow, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hC.le
  have hn' : c * (L ^ (d - 1) * L) ≤ (dimPoly d L : ℝ) := by
    refine le_trans ?_ (hb L).1
    rw [← hpow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hc.le
  have hden : 0 < ((d : ℝ) + 1) * (2 * L + d) := by positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ hden
    rw [hV]
    have h1 : (2 * L + d : ℝ) ≤ (d + 2) * L := by nlinarith
    calc c * d / ((d + 1) * (d + 2)) * L ^ (d - 1) * ((d + 1) * (2 * L + d))
        = c * d * L ^ (d - 1) * (2 * L + d) / (d + 2) := by field_simp
      _ ≤ c * d * L ^ (d - 1) * ((d + 2) * L) / (d + 2) := by gcongr
      _ = c * (L ^ (d - 1) * L) * d := by field_simp
      _ ≤ dimPoly d L * d := mul_le_mul_of_nonneg_right hn' (by positivity)
  · refine le_of_mul_le_mul_right ?_ hden
    rw [hV]
    have h1 : (L : ℝ) ≤ (d + 1) * (2 * L + d) := by nlinarith
    calc (dimPoly d L : ℝ) * d ≤ C * 2 ^ d * (L ^ (d - 1) * L) * d :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = C * 2 ^ d * d * L ^ (d - 1) * L := by ring
      _ ≤ C * 2 ^ d * d * L ^ (d - 1) * ((d + 1) * (2 * L + d)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

end HarmonicEnsemble
