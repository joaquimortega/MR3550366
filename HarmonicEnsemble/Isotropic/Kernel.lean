/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Kernel.Projection
public import HarmonicEnsemble.Kernel.Reproducing
public import HarmonicEnsemble.Sphere.CapMeasure
public import HarmonicEnsemble.Sphere.Harmonics

/-!
# Isotropic projection kernels

Section 1.4 of the paper: the projection kernels with `n` points that only depend on `⟨x, y⟩` are
the kernels `∑ a_k C_k^{(d-1)/2}(⟨x, y⟩)` with the conditions (14) and (15). The paper refers to the
theorem of Schoenberg.

## Implementation notes

The theorem of Schoenberg is not used. Let `Z_l` be the reproducing kernel of `ℋ_l`. An isotropic
projection kernel `K` commutes with `Z_l`, the product is a zonal element of `ℋ_l`, hence
`K Z_l = c_l Z_l`, and `K² = K` gives `c_l ∈ {0, 1}`. Bessel's inequality shows that only finitely
many `c_l` are `1`, and `K - ∑_{c_l = 1} Z_l` is orthogonal to the polynomials, hence zero.

The hypothesis of measurability in `map_dppMeasure_isometry` is redundant (`K` only enters through
a function invariant under the isometries); the proof uses it.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HarmonicEnsemble

variable {d n : ℕ}

/-! ### The zonal harmonics -/

/-- The zonal harmonic `Z_l`, the reproducing kernel of `ℋ_l`. -/
private noncomputable def zk (d l : ℕ) (x y : Sph d) : ℂ :=
  (((2 * l + d - 1) / (d - 1) * (gegenbauerPoly d l).eval (sphInner x y) : ℝ) : ℂ)

/-- `Z_l` is the reproducing kernel of `ℋ_l`. -/
private theorem isReproducingKernel_zk (hd : 2 ≤ d) (l : ℕ) :
    IsReproducingKernel (harmonicSpace d l) (zk d l) :=
  (isReproducingKernel_harmonicSpace_iff hd l).2 rfl

/-- `Z_l` is symmetric. -/
private theorem zk_comm (l : ℕ) (x y : Sph d) : zk d l x y = zk d l y x := by
  rw [zk, zk, sphInner_comm]

/-- `Z_l` is continuous. -/
private theorem continuous_zk (l : ℕ) : Continuous (Function.uncurry (zk d l)) :=
  Complex.continuous_ofReal.comp
    (continuous_const.mul ((gegenbauerPoly d l).continuous.comp continuous_sphInner))

/-- `Z_l(·, y)` is continuous. -/
private theorem continuous_zk_left (l : ℕ) (y : Sph d) : Continuous fun x ↦ zk d l x y :=
  (continuous_zk l).comp (Continuous.prodMk_left y)

/-- `Z_l(x, ·)` is continuous. -/
private theorem continuous_zk_right (l : ℕ) (x : Sph d) : Continuous (zk d l x) :=
  (continuous_zk l).comp (Continuous.prodMk_right x)

/-- `Z_l(x, x)` is the dimension of `ℋ_l`, in the form `(2l+d-1)/(d-1) binom(d+l-2, l)`. -/
private theorem zk_self (hd : 2 ≤ d) (l : ℕ) (x : Sph d) :
    zk d l x x = (((2 * l + d - 1) / (d - 1) * ((d + l - 2).choose l : ℝ) : ℝ) : ℂ) := by
  rw [zk, sphInner_self, eval_one_gegenbauerPoly hd]

/-- The coefficients `(2l+d-1)/(d-1)` of the zonal harmonics are positive. -/
theorem isotropicCoeff_pos (hd : 2 ≤ d) (l : ℕ) : (0 : ℝ) < (2 * l + d - 1) / (d - 1) := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (by linarith) (by linarith)

/-- `Z_l(x, x) ≥ 1`. -/
private theorem one_le_dim (hd : 2 ≤ d) (l : ℕ) :
    (1 : ℝ) ≤ (2 * l + d - 1) / (d - 1) * ((d + l - 2).choose l : ℝ) := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ ((d + l - 2).choose l : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  refine one_le_mul_of_one_le_of_one_le ?_ h1
  rw [one_le_div (by linarith)]
  linarith [Nat.cast_nonneg (α := ℝ) l]

/-- `ℋ_l ⊆ Π_l`. -/
private theorem mem_polySpace_of_mem_harmonicSpace {l : ℕ} {Q : C(Sph d, ℂ)}
    (hQ : Q ∈ harmonicSpace d l) : Q ∈ polySpace d l := by
  rw [polySpace_eq_iSup]
  exact le_iSup₂_of_le (f := fun j (_ : j ≤ l) ↦ harmonicSpace d j) l le_rfl le_rfl hQ

/-- `Z_l Z_m = δ_{lm} Z_l` as integral operators. -/
private theorem integral_zk_mul_zk (hd : 2 ≤ d) (l m : ℕ) (x y : Sph d) :
    ∫ z, zk d l x z * zk d m z y ∂normSurface d = if l = m then zk d l x y else 0 := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨Q, hQ, hQz⟩ := (isReproducingKernel_zk hd m).2.1 y
  obtain ⟨R, hR, hRz⟩ := (isReproducingKernel_zk hd l).2.1 x
  split_ifs with h
  · subst h
    simp only [← hQz]
    exact ((isReproducingKernel_zk hd l).2.2 Q hQ x).symm
  have hR' : ∀ z, zk d l x z = R z := fun z ↦ by rw [hRz, zk_comm]
  simp only [hR', ← hQz]
  rcases lt_or_gt_of_ne h with h | h
  · simp only [mul_comm (R _)]
    exact integral_mul_eq_zero_of_lt hd1 h hQ (mem_polySpace_of_mem_harmonicSpace hR)
  · exact integral_mul_eq_zero_of_lt hd1 h hR (mem_polySpace_of_mem_harmonicSpace hQ)

/-! ### Sums of zonal harmonics -/

/-- The coefficients of the kernel `∑_{k ∈ s} Z_k`. -/
private noncomputable def coeffOn (d : ℕ) (s : Finset ℕ) : ℕ →₀ ℝ :=
  Finsupp.indicator s fun k _ ↦ (2 * (k : ℝ) + d - 1) / (d - 1)

/-- A sum over the coefficients `coeffOn d s` is a sum over `s`. -/
private theorem sum_coeffOn (s : Finset ℕ) (f : ℕ → ℝ) :
    (coeffOn d s).sum (fun k c ↦ c * f k) = ∑ k ∈ s, (2 * (k : ℝ) + d - 1) / (d - 1) * f k := by
  rw [coeffOn, Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) _
    fun _ _ ↦ zero_mul _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finsupp.indicator_of_mem hk]

/-- The kernel with coefficients `coeffOn d s` is `∑_{k ∈ s} Z_k`. -/
private theorem isotropicKernel_coeffOn (s : Finset ℕ) (x y : Sph d) :
    isotropicKernel d (coeffOn d s) x y = ∑ k ∈ s, zk d k x y := by
  rw [isotropicKernel, isotropicFun, sum_coeffOn]
  simp only [zk, Complex.ofReal_sum]

/-- `coeffOn d s` satisfies (14) and (15) if the dimensions of `ℋ_k`, `k ∈ s`, add up to `n`. -/
private theorem isIsotropicCoeff_coeffOn (s : Finset ℕ)
    (h : ∑ k ∈ s, (2 * (k : ℝ) + d - 1) / (d - 1) * ((d + k - 2).choose k : ℝ) = n) :
    IsIsotropicCoeff d n (coeffOn d s) := by
  refine ⟨fun k ↦ ?_, (sum_coeffOn s _).trans h⟩
  by_cases hk : k ∈ s
  · exact Or.inr (by rw [coeffOn, Finsupp.indicator_of_mem hk])
  · exact Or.inl (by rw [coeffOn, Finsupp.indicator_of_notMem hk])

/-- `∑_{k ∈ s} Z_k` is reproducing. -/
private theorem integral_sum_zk_mul_sum_zk (hd : 2 ≤ d) (s : Finset ℕ) (x y : Sph d) :
    ∫ z, (∑ k ∈ s, zk d k x z) * (∑ k ∈ s, zk d k z y) ∂normSurface d =
      ∑ k ∈ s, zk d k x y := by
  have hint : ∀ k l, Integrable (fun z ↦ zk d k x z * zk d l z y) (normSurface d) := fun k l ↦
    ((continuous_zk_right k x).mul (continuous_zk_left l y)).integrable_of_compactSpace
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hint k l]
  simp only [integral_zk_mul_zk hd, Finset.sum_ite_eq, hk, ite_true]

/-- `∑_{k ∈ s} Z_k` is a projection kernel. -/
private theorem isProjectionKernel_sum_zk (hd : 2 ≤ d) (s : Finset ℕ) :
    IsProjectionKernel fun x y : Sph d ↦ ∑ k ∈ s, zk d k x y := by
  have hc : Continuous (Function.uncurry fun x y : Sph d ↦ ∑ k ∈ s, zk d k x y) :=
    continuous_finsetSum _ fun k _ ↦ continuous_zk k
  refine ⟨hc.measurable, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ integral_sum_zk_mul_sum_zk hd s x y⟩
  · exact (hc.comp (Continuous.prodMk_right x)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zk_comm k y x]
    exact Complex.conj_ofReal _

/-! ### Invariance under isometries -/

/-- Isometries preserve the scalar product. -/
private theorem sphInner_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (x y : Sph d) :
    sphInner (sphMap T x) (sphMap T y) = sphInner x y :=
  T.inner_map_map _ _

/-- `Z_l` is invariant under the isometries. -/
private theorem zk_sphMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (l : ℕ)
    (x y : Sph d) : zk d l (sphMap T x) (sphMap T y) = zk d l x y := by
  rw [zk, zk, sphInner_sphMap]

/-- The isometry `T` of the sphere as a measurable equivalence. -/
private noncomputable def sphEquiv
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    Sph d ≃ᵐ Sph d where
  toFun := sphMap T
  invFun := sphMap T.symm
  left_inv u := sphMap_symm_sphMap T u
  right_inv u := sphMap_symm_sphMap T.symm u
  measurable_toFun := (show Continuous (sphMap T) from
    Continuous.subtype_mk (T.continuous.comp continuous_subtypeVal) _).measurable
  measurable_invFun := (show Continuous (sphMap T.symm) from
    Continuous.subtype_mk (T.symm.continuous.comp continuous_subtypeVal) _).measurable

/-- The isometries preserve the normalized surface measure. -/
private theorem measurePreserving_sphEquiv
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    MeasurePreserving (sphEquiv T) (normSurface d) (normSurface d) :=
  (measurePreserving_sphMap T).smul_measure _

/-! ### A projection kernel commutes with the zonal harmonics -/

/-- The integral of a function against the reproducing kernel of `V` belongs to `V`. -/
private theorem exists_mem_eq_integral_reproducing {V : Submodule ℂ C(Sph d, ℂ)}
    [FiniteDimensional ℂ V] {k : Sph d → Sph d → ℂ} (hk : IsReproducingKernel V k)
    {F : Sph d → ℂ} (hF : MemLp F 2 (normSurface d)) :
    ∃ f ∈ V, ∀ x, f x = ∫ z, k x z * F z ∂normSurface d := by
  set ι : C(Sph d, ℂ) →ₗ[ℂ] Lp ℂ 2 (normSurface d) :=
    (ContinuousMap.toLp 2 (normSurface d) ℂ).toLinearMap
  set W := V.map ι
  set w := W.starProjection (hF.toLp F) with hw
  obtain ⟨f, hfV, hf⟩ := Submodule.mem_map.1 (W.starProjection_apply_mem (hF.toLp F))
  refine ⟨f, hfV, fun x ↦ ?_⟩
  obtain ⟨Q, hQ, hQk⟩ := hk.2.1 x
  have hQc : ∀ z, (starRingEnd ℂ) (Q z) = k x z := fun z ↦ by rw [hQk, hk.1]
  have h1 : inner ℂ (ι Q) (hF.toLp F) = ∫ z, k x z * F z ∂normSurface d := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (normSurface d) Q,
      hF.coeFn_toLp] with z h1 h2
    change inner ℂ (ContinuousMap.toLp 2 (normSurface d) ℂ Q z) _ = _
    rw [RCLike.inner_apply, h1, h2, hQc, mul_comm]
  have h2 : inner ℂ (ι Q) w = ∫ z, k x z * f z ∂normSurface d := by
    rw [hw, ← hf]
    change inner ℂ (ContinuousMap.toLp 2 (normSurface d) ℂ Q)
      (ContinuousMap.toLp 2 (normSurface d) ℂ f) = _
    rw [ContinuousMap.inner_toLp (𝕜 := ℂ) (normSurface d)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      change f z * (starRingEnd ℂ) (Q z) = _
      rw [hQc, mul_comm])
  have h3 : inner ℂ (ι Q) (hF.toLp F - w) = 0 :=
    inner_eq_zero_symm.1
      (W.starProjection_inner_eq_zero (hF.toLp F) _ (Submodule.mem_map_of_mem hQ))
  rw [inner_sub_right, sub_eq_zero, h1, h2] at h3
  rw [h3]
  exact hk.2.2 f hfV x

/-- An element of `ℋ_l` that depends only on `⟨x, y⟩` is a multiple of `C_l(⟨x, y⟩)`. -/
private theorem exists_eq_mul_gegenbauerPoly (hd : 2 ≤ d) {l : ℕ} {f : C(Sph d, ℂ)}
    (hf : f ∈ harmonicSpace d l) (y : Sph d)
    (hz : ∀ x x', sphInner x y = sphInner x' y → f x = f x')
    (hr : ∀ x, (starRingEnd ℂ) (f x) = f x) :
    ∃ c : ℝ, ∀ x, f x = ((c * (gegenbauerPoly d l).eval (sphInner x y) : ℝ) : ℂ) := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨p, hp, hfp⟩ :=
    exists_polynomial_of_zonal hd1 y (mem_polySpace_of_mem_harmonicSpace hf) hz hr
  set G := gegenbauerPoly d l with hG
  have hGdeg : G.natDegree ≤ l ∧ G.coeff l ≠ 0 := by
    have hq : (ascPochhammer ℝ l).eval ((d : ℝ) - 1) / (ascPochhammer ℝ l).eval ((d : ℝ) / 2)
        ≠ 0 := (div_pos (ascPochhammer_pos _ _ (by linarith))
      (ascPochhammer_pos _ _ (by linarith))).ne'
    rw [hG, gegenbauerPoly_eq_jacobi hd1]
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_jacobi_le _ _ _), ?_⟩
    rw [Polynomial.coeff_C_mul]
    exact mul_ne_zero hq (Polynomial.coeff_jacobi_self_ne_zero
      (Polynomial.ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) l))
  set c := p.coeff l / G.coeff l with hc
  refine ⟨c, ?_⟩
  set r := p - Polynomial.C c * G with hr'
  suffices h : ∀ x : Sph d, r.eval (sphInner x y) = 0 by
    intro x
    have := h x
    rw [hr', Polynomial.eval_sub, Polynomial.eval_C_mul, sub_eq_zero] at this
    rw [hfp, this]
  have hcoeff : r.coeff l = 0 := by
    rw [hr', Polynomial.coeff_sub, Polynomial.coeff_C_mul, hc, div_mul_cancel₀ _ hGdeg.2,
      sub_self]
  have hrdeg : r.natDegree ≤ l :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le hp ((Polynomial.natDegree_C_mul_le _ _).trans hGdeg.1))
  cases l with
  | zero =>
    intro x
    rw [Polynomial.eq_C_of_natDegree_le_zero hrdeg, hcoeff]
    simp
  | succ m =>
    have hrm : r.natDegree ≤ m := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rcases (Nat.succ_le_of_lt hj).eq_or_lt with h | h
      · exact h ▸ hcoeff
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hrdeg.trans_lt h)
    obtain ⟨R, hR, hRr⟩ := exists_zonal_mem_polySpace y hrm
    have hRr' : ∀ x, R x = ((r.eval (sphInner x y) : ℝ) : ℂ) := fun x ↦ by
      rw [hRr]
      rfl
    obtain ⟨Q, hQ, hQz⟩ := (isReproducingKernel_zk hd (m + 1)).2.1 y
    set a : ℝ := (2 * ((m + 1 : ℕ) : ℝ) + d - 1) / (d - 1) with ha
    have ha0 : a ≠ 0 := (isotropicCoeff_pos hd (m + 1)).ne'
    have hRH : f - ((c / a : ℝ) : ℂ) • Q = R := by
      ext x
      rw [sub_apply, smul_apply, smul_eq_mul, hfp, hQz, hRr', zk,
        ← ha, ← Complex.ofReal_mul, ← Complex.ofReal_sub, hr', Polynomial.eval_sub,
        Polynomial.eval_C_mul, ← hG]
      congr 1
      field_simp
    have hRV : R ∈ harmonicSpace d (m + 1) :=
      hRH ▸ Submodule.sub_mem _ hf (Submodule.smul_mem _ _ hQ)
    have h0 := integral_mul_eq_zero_of_lt hd1 (Nat.lt_succ_self m) hRV hR
    have h1 : ∫ x, r.eval (sphInner x y) ^ 2 ∂normSurface d = 0 := by
      have : (fun x ↦ R x * R x) = fun x ↦ ((r.eval (sphInner x y) ^ 2 : ℝ) : ℂ) := by
        funext x
        rw [hRr', ← Complex.ofReal_mul, sq]
      rw [this, integral_complex_ofReal] at h0
      exact_mod_cast h0
    have hcont : Continuous fun x : Sph d ↦ r.eval (sphInner x y) :=
      r.continuous.comp (continuous_sphInner.comp (Continuous.prodMk_left y))
    have h2 := (integral_eq_zero_iff_of_nonneg
      (f := fun x : Sph d ↦ r.eval (sphInner x y) ^ 2) (fun x ↦ sq_nonneg _)
      ((hcont.pow 2).integrable_of_compactSpace)).1 h1
    have : (normSurface d).IsOpenPosMeasure :=
      Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    have h3 := ((hcont.pow 2).ae_eq_iff_eq (normSurface d) continuous_const).1 h2
    intro x
    exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h3 x)

/-- The restrictions of polynomials are dense in the continuous functions on the sphere. -/
private theorem eq_zero_of_forall_polySpace (φ : C(Sph d, ℂ) →L[ℂ] ℂ)
    (h : ∀ L, ∀ Q ∈ polySpace d L, φ Q = 0) : φ = 0 := by
  let A : StarSubalgebra ℂ C(Sph d, ℂ) :=
    { (evalSph d).range with
      star_mem' := by
        rintro _ ⟨q, rfl⟩
        exact ⟨_, evalSph_map_conj q⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, (x : EuclideanSpace ℝ (Fin (d + 1))) i ≠
        (y : EuclideanSpace ℝ (Fin (d + 1))) i := by
      by_contra! hc
      exact hxy (Subtype.ext (PiLp.ext hc))
    refine ⟨_, ⟨coord d i, ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩, rfl⟩, ?_⟩
    exact fun h ↦ hi (Complex.ofReal_injective h)
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hdense : Dense (A : Set C(Sph d, ℂ)) := by
    rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, htop]
    rfl
  refine DFunLike.coe_injective (Continuous.ext_on hdense φ.continuous
    (0 : C(Sph d, ℂ) →L[ℂ] ℂ).continuous ?_)
  rintro _ ⟨q, rfl⟩
  exact h q.totalDegree _ (mem_polySpace.2 ⟨q, le_rfl, rfl⟩)

/-- A function orthogonal to all the zonal harmonics is orthogonal to the polynomials. -/
private theorem integral_mul_polySpace_eq_zero (hd : 2 ≤ d) {F : Sph d → ℂ}
    (hF : MemLp F 2 (normSurface d))
    (h : ∀ (w : Sph d) l, ∫ z, F z * zk d l z w ∂normSurface d = 0) {L : ℕ} {Q : C(Sph d, ℂ)}
    (hQ : Q ∈ polySpace d L) : ∫ z, F z * Q z ∂normSurface d = 0 := by
  have hi : ∀ G : C(Sph d, ℂ), Integrable (fun z ↦ F z * G z) (normSurface d) := fun G ↦
    hF.integrable_mul ((map_continuous G).memLp_of_hasCompactSupport (p := 2)
      (HasCompactSupport.of_compactSpace _))
  let φ : C(Sph d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun Q ↦ ∫ z, F z * Q z ∂normSurface d
      map_add' := fun G G' ↦ by
        simp only [add_apply, mul_add]
        exact integral_add (hi G) (hi G')
      map_smul' := fun a G ↦ by
        simp only [smul_apply, smul_eq_mul, mul_left_comm (F _), RingHom.id_apply]
        exact integral_const_mul _ _ }
  have hle : polySpace d L ≤ LinearMap.ker φ := by
    rw [polySpace_eq_iSup]
    refine iSup₂_le fun l _ Q hQ ↦ ?_
    change ∫ z, F z * Q z ∂normSurface d = 0
    have hrep : ∀ z, Q z = ∫ w, zk d l z w * Q w ∂normSurface d := fun z ↦
      (isReproducingKernel_zk hd l).2.2 Q hQ z
    have hint : Integrable (Function.uncurry fun z w : Sph d ↦ F z * (zk d l z w * Q w))
        ((normSurface d).prod (normSurface d)) := by
      have h2 : Continuous fun p : Sph d × Sph d ↦ zk d l p.1 p.2 * Q p.2 :=
        (continuous_zk l).mul ((map_continuous Q).comp continuous_snd)
      obtain ⟨M, hM⟩ := (isCompact_range h2).isBounded.exists_norm_le
      exact ((hF.integrable one_le_two).comp_fst (normSurface d)).mul_bdd (c := M)
        h2.aestronglyMeasurable (Eventually.of_forall fun p ↦ hM _ (mem_range_self p))
    calc ∫ z, F z * Q z ∂normSurface d
        = ∫ z, ∫ w, F z * (zk d l z w * Q w) ∂normSurface d ∂normSurface d := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [integral_const_mul, ← hrep]
      _ = ∫ w, ∫ z, F z * (zk d l z w * Q w) ∂normSurface d ∂normSurface d :=
          integral_integral_swap hint
      _ = 0 := by simp only [← mul_assoc, integral_mul_const, h, zero_mul, integral_zero]
  exact hle hQ

/-- A square integrable function orthogonal to the polynomials vanishes almost everywhere. -/
private theorem ae_eq_zero_of_forall_polySpace {F : Sph d → ℂ} (hF : MemLp F 2 (normSurface d))
    (hreal : ∀ z, (starRingEnd ℂ) (F z) = F z)
    (h : ∀ L, ∀ Q ∈ polySpace d L, ∫ z, F z * Q z ∂normSurface d = 0) :
    F =ᵐ[normSurface d] 0 := by
  set ι := ContinuousMap.toLp (E := ℂ) 2 (normSurface d) ℂ
  set φ : C(Sph d, ℂ) →L[ℂ] ℂ := (innerSL ℂ (hF.toLp F)).comp ι
  have hφ : ∀ Q, φ Q = ∫ z, F z * Q z ∂normSurface d := fun Q ↦ by
    change inner ℂ (hF.toLp F) (ι Q) = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (normSurface d) Q,
      hF.coeFn_toLp] with z h1 h2
    rw [RCLike.inner_apply, h1, h2, hreal, mul_comm]
  have h0 : φ = 0 := eq_zero_of_forall_polySpace φ fun L Q hQ ↦ (hφ Q).trans (h L Q hQ)
  have hdense : DenseRange ι :=
    ContinuousMap.toLp_denseRange ℂ (normSurface d) ℂ (by norm_num)
  have h1 : (innerSL ℂ (hF.toLp F) : Lp ℂ 2 (normSurface d) → ℂ) = fun _ ↦ 0 :=
    hdense.equalizer (innerSL ℂ (hF.toLp F)).continuous continuous_const
      (funext fun Q ↦ congrArg (fun ψ : C(Sph d, ℂ) →L[ℂ] ℂ ↦ ψ Q) h0)
  have h2 : hF.toLp F = 0 := inner_self_eq_zero.1 (congrFun h1 (hF.toLp F))
  exact hF.coeFn_toLp.symm.trans (h2 ▸ Lp.coeFn_zero _ _ _)

/-- The coefficients of the harmonic kernel: `a_k = (2k+d-1)/(d-1)` for `k ≤ L`. -/
@[expose] noncomputable def harmonicCoeff (d L : ℕ) : ℕ →₀ ℝ :=
  Finsupp.indicator (Finset.range (L + 1)) fun k _ ↦ (2 * (k : ℝ) + d - 1) / (d - 1)

/-- `harmonicCoeff d L` is `coeffOn d {0, …, L}`. -/
private theorem harmonicCoeff_eq_coeffOn (d L : ℕ) :
    harmonicCoeff d L = coeffOn d (Finset.range (L + 1)) := rfl

/-- `a_k = (2k+d-1)/(d-1)` for the harmonic kernel and `k ≤ L`. -/
theorem harmonicCoeff_of_mem (d : ℕ) {L k : ℕ} (hk : k ∈ Finset.range (L + 1)) :
    harmonicCoeff d L k = (2 * k + d - 1) / (d - 1) := by
  rw [harmonicCoeff, Finsupp.indicator_of_mem hk]

/-- The coefficients of the harmonic kernel are supported on `{0, …, L}`. -/
theorem support_harmonicCoeff (hd : 2 ≤ d) (L : ℕ) :
    (harmonicCoeff d L).support = Finset.range (L + 1) := by
  refine Finset.Subset.antisymm (Finsupp.support_indicator_subset _ _) fun k hk ↦ ?_
  rw [Finsupp.mem_support_iff, harmonicCoeff_of_mem d hk]
  exact (isotropicCoeff_pos hd k).ne'

/-- The coefficients of the harmonic kernel satisfy (14) and (15) with `n = π_L`. -/
theorem isIsotropicCoeff_harmonicCoeff (hd : 2 ≤ d) (L : ℕ) :
    IsIsotropicCoeff d (dimPoly d L) (harmonicCoeff d L) := by
  rw [harmonicCoeff_eq_coeffOn]
  refine isIsotropicCoeff_coeffOn _ ?_
  have h := sum_gegenbauerPoly_eq hd L 1
  rw [div_mul_cancel₀ _ (eval_one_jacobiPoly_pos d L).ne'] at h
  simpa only [eval_one_gegenbauerPoly hd] using h

/-- The kernel with the coefficients `harmonicCoeff d L` is `K_L`. -/
theorem isotropicKernel_harmonicCoeff (hd : 2 ≤ d) (L : ℕ) :
    isotropicKernel d (harmonicCoeff d L) = harmonicKernel d L := by
  funext x y
  rw [harmonicCoeff_eq_coeffOn, isotropicKernel_coeffOn, harmonicKernel,
    ← sum_gegenbauerPoly_eq hd]
  simp only [zk, Complex.ofReal_sum]

/-- The conditions (14) and (15) give a projection kernel with trace `n`. -/
theorem IsIsotropicCoeff.isProjectionKernel (hd : 2 ≤ d) {a : ℕ →₀ ℝ}
    (ha : IsIsotropicCoeff d n a) :
    IsProjectionKernel (isotropicKernel d a) ∧ HasTrace (isotropicKernel d a) n := by
  have hav : ∀ k ∈ a.support, a k = (2 * k + d - 1) / (d - 1) := fun k hk ↦
    (ha.1 k).resolve_left (Finsupp.mem_support_iff.1 hk)
  have haeq : a = coeffOn d a.support := by
    ext k
    by_cases hk : k ∈ a.support
    · rw [coeffOn, Finsupp.indicator_of_mem hk, hav k hk]
    · rw [coeffOn, Finsupp.indicator_of_notMem hk, Finsupp.notMem_support_iff.1 hk]
  have hK : isotropicKernel d a = fun x y ↦ ∑ k ∈ a.support, zk d k x y := by
    funext x y
    rw [← isotropicKernel_coeffOn, ← haeq]
  have hdiag : ∀ x : Sph d, ∑ k ∈ a.support, zk d k x x = n := fun x ↦ by
    have h := ha.2
    rw [Finsupp.sum, Finset.sum_congr rfl fun k hk ↦ by rw [hav k hk]] at h
    simp only [zk_self hd]
    exact_mod_cast h
  rw [hK]
  refine ⟨isProjectionKernel_sum_zk hd _, ?_⟩
  simp only [HasTrace, hdiag, integral_const, probReal_univ, one_smul, and_true]
  exact integrable_const _

/-- The data of an isotropic projection kernel `K` with trace `n`. -/
private structure IsIsotropicKernel (n : ℕ) (K : Sph d → Sph d → ℂ) : Prop where
  proj : IsProjectionKernel K
  trace : HasTrace K n
  comm : ∀ x y, K x y = K y x
  inv : ∀ (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) x y,
    K (sphMap T x) (sphMap T y) = K x y
  diag : ∀ x, K x x = n

namespace IsIsotropicKernel

variable {K : Sph d → Sph d → ℂ}

/-- `K` is real. -/
private theorem conj_eq (hK : IsIsotropicKernel n K) (x y : Sph d) :
    (starRingEnd ℂ) (K x y) = K x y := by
  rw [hK.proj.conj_apply, hK.comm]

/-- `|K| ≤ n`. -/
private theorem norm_le (hK : IsIsotropicKernel n K) (x y : Sph d) : ‖K x y‖ ≤ n := by
  have h := hK.proj.norm_sq_le x y
  rw [hK.diag, hK.diag, Complex.natCast_re, ← sq] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg n) two_ne_zero).1 h

/-- `K(x, ·) F` is integrable for continuous `F`. -/
private theorem integrable_mul (hK : IsIsotropicKernel n K) (x : Sph d) {F : Sph d → ℂ}
    (hF : Continuous F) : Integrable (fun z ↦ K x z * F z) (normSurface d) :=
  ((hK.proj.memLp x).integrable one_le_two).mul_of_top_left
    (hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- `F K(·, x)` is integrable for continuous `F`. -/
private theorem integrable_mul' (hK : IsIsotropicKernel n K) (x : Sph d) {F : Sph d → ℂ}
    (hF : Continuous F) : Integrable (fun z ↦ F z * K z x) (normSurface d) := by
  simpa only [hK.comm _ x, mul_comm (F _)] using hK.integrable_mul x hF

/-- `∫ K(x, z) Z_l(z, y) dμ(z)` is symmetric in `x, y`: `K` and `Z_l` commute. -/
private theorem integral_comm (hK : IsIsotropicKernel n K) (l : ℕ) (x y : Sph d) :
    ∫ z, K x z * zk d l z y ∂normSurface d = ∫ z, zk d l x z * K z y ∂normSurface d := by
  obtain ⟨T, h1, h2, -⟩ := exists_isometry_swap x y
  have hsw : ∫ z, K x z * zk d l z y ∂normSurface d =
      ∫ z, K y z * zk d l z x ∂normSurface d := by
    rw [← (measurePreserving_sphEquiv T).integral_comp' fun z ↦ K y z * zk d l z x]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change _ = K y (sphMap T z) * zk d l (sphMap T z) x
    rw [show zk d l (sphMap T z) x = zk d l z y by rw [← h2, zk_sphMap], ← h1, hK.inv]
  rw [hsw]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only
    rw [hK.comm y z, zk_comm l z x, mul_comm])

/-- `K Z_l = c Z_l` with a real constant `c`. -/
private theorem exists_integral_eq (hd : 2 ≤ d) (hK : IsIsotropicKernel n K) (l : ℕ) :
    ∃ c : ℂ, ∀ x y : Sph d, ∫ z, K x z * zk d l z y ∂normSurface d = c * zk d l x y := by
  have := finiteDimensional_harmonicSpace d l
  have key : ∀ y : Sph d, ∃ c : ℝ, ∀ x,
      ∫ z, K x z * zk d l z y ∂normSurface d = c * zk d l x y := by
    intro y
    have hF : MemLp (fun z ↦ K z y) 2 (normSurface d) := by
      simpa only [hK.comm _ y] using hK.proj.memLp y
    obtain ⟨f, hf, hfx⟩ := exists_mem_eq_integral_reproducing (isReproducingKernel_zk hd l) hF
    have hfS : ∀ x, f x = ∫ z, K x z * zk d l z y ∂normSurface d := fun x ↦ by
      rw [hfx, hK.integral_comm]
    have hz : ∀ x x', sphInner x y = sphInner x' y → f x = f x' := by
      intro x x' h
      obtain ⟨T, h1, -, h3⟩ := exists_isometry_swap x x'
      have hTy : sphMap T y = y := h3 y h
      rw [hfS, hfS, ← (measurePreserving_sphEquiv T).integral_comp' fun z ↦ K x' z * zk d l z y]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      change _ = K x' (sphMap T z) * zk d l (sphMap T z) y
      rw [show zk d l (sphMap T z) y = zk d l z y by
        conv_lhs => rw [← hTy]
        rw [zk_sphMap], ← h1, hK.inv]
    have hr : ∀ x, (starRingEnd ℂ) (f x) = f x := fun x ↦ by
      rw [hfS, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      change (starRingEnd ℂ) (K x z * zk d l z y) = _
      rw [map_mul, hK.conj_eq, zk, Complex.conj_ofReal]
      rfl
    obtain ⟨c, hc⟩ := exists_eq_mul_gegenbauerPoly hd hf y hz hr
    refine ⟨c / ((2 * l + d - 1) / (d - 1)), fun x ↦ ?_⟩
    rw [← hfS, hc, zk, ← Complex.ofReal_mul]
    congr 1
    have := (isotropicCoeff_pos hd l).ne'
    generalize (2 * (l : ℝ) + d - 1) / (d - 1) = a at this ⊢
    field_simp
  choose c hc using key
  obtain ⟨e⟩ := nonempty_sph d
  refine ⟨c e, fun x y ↦ ?_⟩
  suffices c y = c e by rw [hc y x, this]
  obtain ⟨T, hT⟩ := exists_sphMap_eq y e
  have h : ∫ z, K y z * zk d l z y ∂normSurface d = ∫ z, K e z * zk d l z e ∂normSurface d := by
    rw [← (measurePreserving_sphEquiv T).integral_comp' fun z ↦ K e z * zk d l z e]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change _ = K e (sphMap T z) * zk d l (sphMap T z) e
    rw [← hT, hK.inv, zk_sphMap]
  have h0 : zk d l e e ≠ 0 := by
    rw [zk_self hd]
    exact Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (one_le_dim hd l)).ne'
  have hyy : zk d l y y = zk d l e e := by rw [zk_self hd, zk_self hd]
  rw [hc y y, hc e e, hyy] at h
  exact_mod_cast mul_right_cancel₀ h0 h

/-- `K² = K` implies `c² = c`. -/
private theorem eq_zero_or_one (hd : 2 ≤ d) (hK : IsIsotropicKernel n K) {l : ℕ} {c : ℂ}
    (hc : ∀ x y : Sph d, ∫ z, K x z * zk d l z y ∂normSurface d = c * zk d l x y) :
    c = 0 ∨ c = 1 := by
  obtain ⟨e⟩ := nonempty_sph d
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_zk_left l e)).isBounded.exists_norm_le
  have hint : Integrable (Function.uncurry fun z w : Sph d ↦ K e z * (K z w * zk d l w e))
      ((normSurface d).prod (normSurface d)) := by
    have hm : Measurable (Function.uncurry fun z w : Sph d ↦ K e z * (K z w * zk d l w e)) := by
      have h1 : Measurable fun p : Sph d × Sph d ↦ K e p.1 :=
        hK.proj.measurable.comp (measurable_const.prodMk measurable_fst)
      exact h1.mul (hK.proj.measurable.mul
        ((continuous_zk_left l e).measurable.comp measurable_snd))
    refine Integrable.of_bound hm.aestronglyMeasurable ((n : ℝ) * ((n : ℝ) * M))
      (Eventually.of_forall fun p ↦ ?_)
    have hMp := hM _ (mem_range_self p.2)
    simp only [Function.uncurry, norm_mul]
    exact mul_le_mul (hK.norm_le _ _) (mul_le_mul (hK.norm_le _ _) hMp (norm_nonneg _)
      (Nat.cast_nonneg n)) (by positivity) (Nat.cast_nonneg n)
  have h1 : ∫ z, K e z * (∫ w, K z w * zk d l w e ∂normSurface d) ∂normSurface d =
      c * zk d l e e := by
    simp only [← integral_const_mul]
    rw [integral_integral_swap hint, ← hc e e]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [← mul_assoc]
    rw [integral_mul_const, hK.proj.integral_mul]
  have h2 : ∫ z, K e z * (∫ w, K z w * zk d l w e ∂normSurface d) ∂normSurface d =
      c * (c * zk d l e e) := by
    simp only [hc _ e, mul_left_comm (K e _)]
    rw [integral_const_mul, hc]
  have h0 : zk d l e e ≠ 0 := by
    rw [zk_self hd]
    exact Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (one_le_dim hd l)).ne'
  have h3 : c * c = c := mul_right_cancel₀ h0 (by rw [mul_assoc]; exact h2.symm.trans h1)
  exact IsIdempotentElem.iff_eq_zero_or_one.1 h3

/-- Bessel: `∑_{l ∈ s} h_l ≤ n` if `K Z_l = Z_l` for `l ∈ s`. -/
private theorem card_le (hd : 2 ≤ d) (hK : IsIsotropicKernel n K) (s : Finset ℕ)
    (hs : ∀ l ∈ s, ∀ x y : Sph d, ∫ z, K x z * zk d l z y ∂normSurface d = zk d l x y) :
    s.card ≤ n := by
  obtain ⟨e⟩ := nonempty_sph d
  set P : Sph d → ℂ := fun z ↦ ∑ l ∈ s, zk d l e z with hP
  set h : ℝ := ∑ l ∈ s, (2 * l + d - 1) / (d - 1) * ((d + l - 2).choose l : ℝ) with hh
  have hPe : ∑ l ∈ s, zk d l e e = h := by
    simp only [zk_self hd, hh, Complex.ofReal_sum]
  have hPc : Continuous P := continuous_finsetSum _ fun l _ ↦ continuous_zk_right l e
  have hPz : ∀ z, ∑ l ∈ s, zk d l z e = P z := fun z ↦
    Finset.sum_congr rfl fun l _ ↦ zk_comm _ _ _
  have hPP : ∫ z, P z * P z ∂normSurface d = h := by
    have := integral_sum_zk_mul_sum_zk hd s e e
    simp only [hPz] at this
    exact this.trans hPe
  have hKP : ∫ z, K e z * P z ∂normSurface d = h := by
    simp only [← hPz, Finset.mul_sum]
    rw [integral_finsetSum _ fun l _ ↦ hK.integrable_mul e (continuous_zk_left l e), ← hPe]
    exact Finset.sum_congr rfl fun l hl ↦ hs l hl e e
  have hKK : ∫ z, K e z * K e z ∂normSurface d = n := by
    have := hK.proj.integral_mul e e
    simp only [hK.comm _ e] at this
    rw [this, hK.diag]
  have hreal : ∀ z, K e z - P z = (((K e z - P z).re : ℝ) : ℂ) := fun z ↦ by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [map_sub, hK.conj_eq, hP, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ Complex.conj_ofReal _)
  have hsq : ∫ z, (K e z - P z) * (K e z - P z) ∂normSurface d = n - h := by
    have e1 : ∀ z, (K e z - P z) * (K e z - P z) =
        (K e z * K e z - K e z * P z) - (K e z * P z - P z * P z) := fun z ↦ by ring
    have i1 : Integrable (fun z ↦ K e z * K e z) (normSurface d) :=
      (hK.proj.memLp e).integrable_mul (hK.proj.memLp e)
    have i2 := hK.integrable_mul e hPc
    have i3 : Integrable (fun z ↦ P z * P z) (normSurface d) :=
      (hPc.mul hPc).integrable_of_compactSpace
    simp only [e1]
    have i4 : Integrable (fun z ↦ K e z * K e z - K e z * P z) (normSurface d) := i1.sub i2
    have i5 : Integrable (fun z ↦ K e z * P z - P z * P z) (normSurface d) := i2.sub i3
    rw [integral_sub i4 i5, integral_sub i1 i2, integral_sub i2 i3, hKK, hKP, hPP]
    ring
  have hnonneg : 0 ≤ (n : ℝ) - h := by
    have : ∫ z, (K e z - P z) * (K e z - P z) ∂normSurface d =
        ((∫ z, (K e z - P z).re ^ 2 ∂normSurface d : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [Complex.ofReal_pow, ← hreal, sq]
    rw [hsq] at this
    have h' : (n : ℝ) - h = ∫ z, (K e z - P z).re ^ 2 ∂normSurface d := by exact_mod_cast this
    rw [h']
    exact integral_nonneg fun z ↦ sq_nonneg _
  have : (s.card : ℝ) ≤ h := by
    rw [hh, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun l _ ↦ by simpa using one_le_dim hd l
  exact_mod_cast this.trans (sub_nonneg.1 hnonneg)

/-- An isotropic projection kernel is a finite sum of zonal harmonics. -/
private theorem exists_eq_sum (hd : 2 ≤ d) (hK : IsIsotropicKernel n K) :
    ∃ s : Finset ℕ, ∀ x y, K x y = ∑ l ∈ s, zk d l x y := by
  choose c hc using fun l ↦ hK.exists_integral_eq hd l
  have h01 : ∀ l, c l = 0 ∨ c l = 1 := fun l ↦ hK.eq_zero_or_one hd (hc l)
  have hfin : {l | c l = 1}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have := hK.card_le hd t fun l hl x y ↦ by
      rw [hc l, show c l = 1 from ht hl, one_mul]
    omega
  set s := hfin.toFinset
  have hmem : ∀ l, l ∈ s ↔ c l = 1 := fun l ↦ hfin.mem_toFinset
  refine ⟨s, fun x y ↦ ?_⟩
  set P : Sph d → Sph d → ℂ := fun x y ↦ ∑ l ∈ s, zk d l x y with hP
  have hPproj := isProjectionKernel_sum_zk (d := d) hd s
  have hPc : ∀ x, Continuous (P x) := fun x ↦
    continuous_finsetSum _ fun l _ ↦ continuous_zk_right l x
  have hPc' : ∀ y, Continuous fun x ↦ P x y := fun y ↦
    continuous_finsetSum _ fun l _ ↦ continuous_zk_left l y
  set R : Sph d → Sph d → ℂ := fun x y ↦ K x y - P x y with hR
  have hRmemLp : ∀ x, MemLp (R x) 2 (normSurface d) := fun x ↦
    (hK.proj.memLp x).sub (hPproj.memLp x)
  have hRreal : ∀ x z, (starRingEnd ℂ) (R x z) = R x z := fun x z ↦ by
    simp only [hR, hP, map_sub, map_sum, hK.conj_eq]
    exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ Complex.conj_ofReal _)
  -- `R` is orthogonal to every `Z_l`
  have hRZ : ∀ x w l, ∫ z, R x z * zk d l z w ∂normSurface d = 0 := by
    intro x w l
    have hPZ : ∫ z, P x z * zk d l z w ∂normSurface d = c l * zk d l x w := by
      have hi : ∀ m, Integrable (fun z ↦ zk d m x z * zk d l z w) (normSurface d) := fun m ↦
        ((continuous_zk_right m x).mul (continuous_zk_left l w)).integrable_of_compactSpace
      simp only [hP, Finset.sum_mul]
      rw [integral_finsetSum _ fun m _ ↦ hi m]
      simp only [integral_zk_mul_zk hd, Finset.sum_ite_eq', hmem]
      rcases h01 l with h | h <;> simp [h]
    simp only [hR, sub_mul]
    have i1 : Integrable (fun z ↦ P x z * zk d l z w) (normSurface d) :=
      ((hPc x).mul (continuous_zk_left l w)).integrable_of_compactSpace
    rw [integral_sub (hK.integrable_mul x (continuous_zk_left l w)) i1, hPZ, hc l, sub_self]
  have hR0 : R x =ᵐ[normSurface d] 0 :=
    ae_eq_zero_of_forall_polySpace (hRmemLp x) (hRreal x) fun L Q hQ ↦
      integral_mul_polySpace_eq_zero hd (hRmemLp x) (fun w l ↦ hRZ x w l) hQ
  -- `R` is a projection kernel, so it vanishes everywhere
  have hsum : ∫ z, K x z * P z y ∂normSurface d = P x y := by
    simp only [hP, Finset.mul_sum]
    rw [integral_finsetSum _ fun l _ ↦ hK.integrable_mul x (continuous_zk_left l y)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hc l, (hmem l).1 hl, one_mul]
  have hsum' : ∫ z, P x z * K z y ∂normSurface d = P x y := by
    simp only [hP, Finset.sum_mul]
    rw [integral_finsetSum _ fun l _ ↦ hK.integrable_mul' y (continuous_zk_right l x)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [← hK.integral_comm, hc l, (hmem l).1 hl, one_mul]
  have hzero : ∫ z, R x z * R z y ∂normSurface d = 0 :=
    integral_eq_zero_of_ae (hR0.mono fun z hz ↦ by simp [hz])
  have hRR : ∫ z, R x z * R z y ∂normSurface d = R x y := by
    have i1 : Integrable (fun z ↦ K x z * K z y) (normSurface d) := by
      simp only [hK.comm _ y]
      exact (hK.proj.memLp x).integrable_mul (hK.proj.memLp y)
    have i2 := hK.integrable_mul x (hPc' y)
    have i3 := hK.integrable_mul' y (hPc x)
    have i4 : Integrable (fun z ↦ P x z * P z y) (normSurface d) :=
      ((hPc x).mul (hPc' y)).integrable_of_compactSpace
    have e1 : ∀ z, R x z * R z y =
        (K x z * K z y - K x z * P z y) - (P x z * K z y - P x z * P z y) := fun z ↦ by
      simp only [hR]
      ring
    simp only [e1]
    have i5 : Integrable (fun z ↦ K x z * K z y - K x z * P z y) (normSurface d) := i1.sub i2
    have i6 : Integrable (fun z ↦ P x z * K z y - P x z * P z y) (normSurface d) := i3.sub i4
    rw [integral_sub i5 i6, integral_sub i1 i2, integral_sub i3 i4,
      hK.proj.integral_mul, hsum, hsum', hPproj.integral_mul x y]
    simp only [hR, hP]
    ring
  rw [hzero] at hRR
  exact sub_eq_zero.1 hRR.symm

end IsIsotropicKernel

/-- A projection kernel with trace `n` that only depends on `⟨x, y⟩` is `n` on the diagonal. -/
theorem HasTrace.apply_self_of_zonal {K : Sph d → Sph d → ℂ} (hn : HasTrace K n) {g : ℝ → ℂ}
    (hg : ∀ x y, K x y = g (sphInner x y)) (x : Sph d) : K x x = n := by
  have h : ∀ x, K x x = g 1 := fun x ↦ by rw [hg, sphInner_self]
  have h2 := hn.2
  simp only [h, integral_const, probReal_univ, one_smul] at h2
  rw [h, h2]

/-- An isotropic projection kernel with trace `n` has the form (13), with (14) and (15). -/
theorem IsProjectionKernel.exists_isIsotropicCoeff (hd : 2 ≤ d) {K : Sph d → Sph d → ℂ}
    (hK : IsProjectionKernel K) (hn : HasTrace K n) {g : ℝ → ℂ}
    (hg : ∀ x y, K x y = g (sphInner x y)) :
    ∃ a : ℕ →₀ ℝ, IsIsotropicCoeff d n a ∧ K = isotropicKernel d a := by
  obtain ⟨e⟩ := nonempty_sph d
  have hdiag : ∀ x, K x x = n := hn.apply_self_of_zonal hg
  have hiso : IsIsotropicKernel n K :=
    { proj := hK
      trace := hn
      comm := fun x y ↦ by rw [hg, hg, sphInner_comm]
      inv := fun T x y ↦ by rw [hg, hg, sphInner_sphMap]
      diag := hdiag }
  obtain ⟨s, hs⟩ := hiso.exists_eq_sum hd
  refine ⟨coeffOn d s, isIsotropicCoeff_coeffOn s ?_, ?_⟩
  · have h := hs e e
    rw [hdiag] at h
    simp only [zk_self hd] at h
    exact_mod_cast h.symm
  · funext x y
    rw [isotropicKernel_coeffOn, hs]

/-- The process of an isotropic kernel is invariant under the isometries of the sphere. -/
theorem map_dppMeasure_isometry {K : Sph d → Sph d → ℂ} {g : ℝ → ℂ}
    (hg : ∀ x y, K x y = g (sphInner x y)) (hK : Measurable (Function.uncurry K))
    (U : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (dppMeasure K n).map (fun x i ↦
      (sphMap U (x i))) = dppMeasure K n := by
  set μ : Measure (Fin n → Sph d) := Measure.pi fun _ : Fin n ↦ normSurface d
  set E : (Fin n → Sph d) ≃ᵐ (Fin n → Sph d) :=
    MeasurableEquiv.piCongrRight fun _ ↦ sphEquiv U
  have hmp : MeasurePreserving E μ μ :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_sphEquiv U
  set f : (Fin n → Sph d) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((Matrix.of fun i j ↦ K (x i) (x j)).det.re / n.factorial)
  have hfm : Measurable f := by
    have h : ∀ i j : Fin n, Measurable fun x : Fin n → Sph d ↦ K (x i) (x j) := fun i j ↦
      hK.comp (f := fun x : Fin n → Sph d ↦ (x i, x j))
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have hdet : Measurable fun x : Fin n → Sph d ↦ (Matrix.of fun i j ↦ K (x i) (x j)).det := by
      simp only [Matrix.det_apply, Matrix.of_apply]
      exact Finset.measurable_fun_sum _ fun σ _ ↦
        (Finset.measurable_fun_prod _ fun i _ ↦ h _ _).const_smul _
    exact ((Complex.measurable_re.comp hdet).div_const _).ennreal_ofReal
  have hf : ∀ x, f (E x) = f x := fun x ↦ by
    have : (Matrix.of fun i j ↦ K (E x i) (E x j)) = Matrix.of fun i j ↦ K (x i) (x j) := by
      ext i j
      change K (sphMap U (x i)) (sphMap U (x j)) = K (x i) (x j)
      rw [hg, hg, sphInner_sphMap]
    simp only [f, this]
  change Measure.map E (μ.withDensity f) = μ.withDensity f
  ext t ht
  rw [E.map_apply, withDensity_apply _ (E.measurable ht), withDensity_apply _ ht,
    ← hmp.setLIntegral_comp_preimage ht hfm]
  simp only [hf]

end HarmonicEnsemble
