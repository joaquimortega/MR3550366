/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Kernel.Projection
public import HarmonicEnsemble.Zonal
public import TauCeti.Probability.Determinantal.LinearStatistic
import TauCeti.Data.Fin.Tuple.Embedding

/-!
# The determinantal process of a projection kernel and its joint intensities

Proposition 1 of the paper: a projection kernel of trace `n` defines a process of `n` points, with
joint intensities `ρ_k = det (K(x_i, x_j))`. A projection kernel of trace `n` is the kernel of an
orthonormal system, so the process is a finite determinantal ensemble, whose theory is in Tau
Ceti.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal ComplexOrder
open TauCeti

namespace HarmonicEnsemble

variable {d n : ℕ} {K : Sph d → Sph d → ℂ}

/-- The second joint intensity `ρ₂(x, y) = K(x, x) K(y, y) - |K(x, y)|²`. -/
@[expose] noncomputable def intensityTwo (K : Sph d → Sph d → ℂ) (p : Sph d × Sph d) : ℝ :=
  (K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2

/-! ### The bridge to the finite determinantal ensembles of Tau Ceti -/

/-- For the kernel of `φ_1, …, φ_n` the process is the determinantal ensemble of Tau Ceti. -/
theorem dppMeasure_finiteRankKernel (φ : Fin n → Sph d → ℂ) :
    dppMeasure (finiteRankKernel φ) n = determinantalEnsemble (normSurface d) φ := by
  rw [determinantalEnsemble_def, dppMeasure]
  congr 1
  ext x
  rw [determinantalDensity_eq_re_det_finiteRankKernel_div_factorial]
  simp

/-- A projection kernel of trace `n` is the finite rank kernel of `n` orthonormal functions. -/
theorem exists_finiteRankKernel (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    ∃ φ : Fin n → Sph d → ℂ, (∀ i, Measurable (φ i)) ∧ (∀ i, MemLp (φ i) 2 (normSurface d)) ∧
      (∀ i j, ∫ x, φ i x * star (φ j x) ∂normSurface d = if i = j then 1 else 0) ∧
      K = finiteRankKernel φ := by
  obtain ⟨φ, hm, hφ, ho, h⟩ := hK.exists_orthonormal hn
  exact ⟨φ, hm, hφ, ho, funext₂ fun x y ↦ by rw [h, finiteRankKernel_def]⟩

/-- The off-diagonal sum is the sum over the injective choices of two labels. -/
private theorem sum_offDiag_eq_sum_embedding {M : Type*} [AddCommMonoid M]
    (F : Fin n → Fin n → M) :
    ∑ i, ∑ j with j ≠ i, F i j = ∑ a : Fin 2 ↪ Fin n, F (a 0) (a 1) := by
  rw [Fintype.sum_equiv Function.Embedding.twoEmbeddingEquiv (fun a ↦ F (a 0) (a 1))
      (fun p ↦ F p.val.1 p.val.2) fun _ ↦ rfl,
    ← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
      (fun p ↦ by simp) (fun p ↦ F p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]
  simp only [ne_comm]

/-! ### The second joint intensity -/

/-- The second joint intensity of a projection kernel is measurable. -/
theorem measurable_intensityTwo (hK : IsProjectionKernel K) :
    Measurable (intensityTwo K) := by
  have h : Measurable fun p : Sph d × Sph d ↦ K p.1 p.2 := hK.measurable
  have hd : Measurable fun x ↦ K x x := h.comp (measurable_id.prodMk measurable_id)
  exact ((Complex.measurable_re.comp (hd.comp measurable_fst)).mul
    (Complex.measurable_re.comp (hd.comp measurable_snd))).sub (h.norm.pow_const 2)

/-- The second joint intensity of a projection kernel is nonnegative. -/
theorem intensityTwo_nonneg (hK : IsProjectionKernel K) (p : Sph d × Sph d) :
    0 ≤ intensityTwo K p :=
  sub_nonneg.2 (hK.norm_sq_le p.1 p.2)

/-- The second joint intensity of a projection kernel vanishes on the diagonal. -/
theorem intensityTwo_self (hK : IsProjectionKernel K) (x : Sph d) :
    intensityTwo K (x, x) = 0 := by
  have h2 : ‖K x x‖ = (K x x).re := by
    conv_lhs => rw [← hK.ofReal_re_apply_self x]
    rw [Complex.norm_real, Real.norm_of_nonneg (hK.apply_self_nonneg x).1]
  simp [intensityTwo, h2, sq]

/-- The diagonal of a kernel with a trace is integrable. -/
theorem integrable_re_apply_self (hn : HasTrace K n) :
    Integrable (fun x ↦ (K x x).re) (normSurface d) :=
  hn.1.re

/-- `|K(x, y)|²` is integrable on the product. -/
theorem integrable_norm_sq (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    Integrable (fun p : Sph d × Sph d ↦ ‖K p.1 p.2‖ ^ 2)
      ((normSurface d).prod (normSurface d)) := by
  have h : Measurable fun p : Sph d × Sph d ↦ K p.1 p.2 := hK.measurable
  refine ((integrable_re_apply_self hn).mul_prod (integrable_re_apply_self hn)).mono'
    (h.norm.pow_const 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hK.norm_sq_le p.1 p.2

/-- The second joint intensity is integrable. -/
theorem integrable_intensityTwo (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    Integrable (intensityTwo K) ((normSurface d).prod (normSurface d)) :=
  ((integrable_re_apply_self hn).mul_prod (integrable_re_apply_self hn)).sub
    (integrable_norm_sq hK hn)

/-- **Proposition 1**, first part: a projection kernel of trace `n` defines a process with `n`
points. -/
theorem isProbabilityMeasure_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    IsProbabilityMeasure (dppMeasure K n) := by
  obtain ⟨φ, -, hφ, ho, rfl⟩ := exists_finiteRankKernel hK hn
  rw [dppMeasure_finiteRankKernel]
  exact isProbabilityMeasure_determinantalEnsemble hφ ho

/-- For disjoint sets, the product of the numbers of points is a sum over the injective choices
of labels. -/
private theorem prod_card_eq_sum_embedding {k : ℕ} {D : Fin k → Set (Sph d)}
    (hdisj : Pairwise fun i j ↦ Disjoint (D i) (D j)) (x : Fin n → Sph d) :
    ∏ i, (Nat.card {j // x j ∈ D i} : ℝ≥0∞) =
      ∑ a : Fin k ↪ Fin n, ∏ i, (D i).indicator (1 : Sph d → ℝ≥0∞) (x (a i)) := by
  classical
  have hc (i : Fin k) : (Nat.card {j // x j ∈ D i} : ℝ≥0∞) =
      ∑ j, (D i).indicator (1 : Sph d → ℝ≥0∞) (x j) := by
    simp [Set.indicator_apply, Finset.sum_boole, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  simp_rw [hc]
  rw [Fintype.prod_sum]
  refine (Fintype.sum_of_injective (fun a : Fin k ↪ Fin n ↦ ⇑a) DFunLike.coe_injective _ _
    (fun a ha ↦ ?_) fun _ ↦ rfl).symm
  have hni : ¬Function.Injective a := fun h ↦ ha ⟨⟨a, h⟩, rfl⟩
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hni
  by_cases hi : x (a i) ∈ D i
  · have hj : x (a j) ∉ D j := fun hj ↦ Set.disjoint_left.1 (hdisj hne) hi (hij ▸ hj)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

/-- The joint intensities of the process are `ρ_k = det (K(x_i, x_j))`: for disjoint sets
`D_1, …, D_k`, `𝔼[𝒳(D_1) ⋯ 𝒳(D_k)] = ∫_{D_1 × ⋯ × D_k} det (K(x_i, x_j)) dμ ⋯ dμ`. -/
theorem lintegral_prod_card_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n) {k : ℕ}
    {D : Fin k → Set (Sph d)} (hD : ∀ i, MeasurableSet (D i))
    (hdisj : Pairwise fun i j ↦ Disjoint (D i) (D j)) :
    ∫⁻ x, ∏ i, (Nat.card {j // x j ∈ D i} : ℝ≥0∞) ∂dppMeasure K n =
      ∫⁻ y in univ.pi D, ENNReal.ofReal (Matrix.of fun i j ↦ K (y i) (y j)).det.re
        ∂Measure.pi fun _ ↦ normSurface d := by
  obtain ⟨φ, -, hφ, ho, rfl⟩ := exists_finiteRankKernel hK hn
  have hF : Measurable fun y : Fin k → Sph d ↦
      ∏ i, (D i).indicator (1 : Sph d → ℝ≥0∞) (y i) :=
    Finset.measurable_fun_prod _ fun i _ ↦
      (measurable_one.indicator (hD i)).comp (measurable_pi_apply i)
  simp_rw [prod_card_eq_sum_embedding hdisj]
  rw [dppMeasure_finiteRankKernel]
  refine (lintegral_sum_embedding_comp_determinantalEnsemble hφ ho hF).trans ?_
  rw [← lintegral_indicator (MeasurableSet.univ_pi hD)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ univ.pi D
  · rw [indicator_of_mem hy, Finset.prod_eq_one fun i _ ↦ ?_, one_mul]
    · rfl
    · rw [indicator_of_mem (hy i (mem_univ i)), Pi.one_apply]
  · rw [indicator_of_notMem hy]
    obtain ⟨i, hi⟩ : ∃ i, y i ∉ D i := by simpa [Set.mem_univ_pi] using hy
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), zero_mul]

/-- Almost surely the points are different. -/
theorem ae_injective_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    ∀ᵐ x ∂dppMeasure K n, Function.Injective x := by
  obtain ⟨φ, -, hφ, -, rfl⟩ := exists_finiteRankKernel hK hn
  rw [dppMeasure_finiteRankKernel]
  exact ae_injective_determinantalEnsemble fun i ↦ (hφ i).aemeasurable

/-- **Proposition 1**, second part, for functions with values in `[0, ∞]`. -/
theorem lintegral_sum_pairs_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {f : Sph d × Sph d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∑ i, ∑ j with j ≠ i, f (x i, x j) ∂dppMeasure K n =
      ∫⁻ p, ENNReal.ofReal (intensityTwo K p) * f p ∂(normSurface d).prod (normSurface d) := by
  obtain ⟨φ, -, hφ, ho, rfl⟩ := exists_finiteRankKernel hK hn
  have hF : Measurable fun y : Fin 2 → Sph d ↦ f (y 0, y 1) :=
    hf.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  simp_rw [sum_offDiag_eq_sum_embedding]
  rw [dppMeasure_finiteRankKernel]
  refine (lintegral_sum_embedding_comp_determinantalEnsemble hφ ho hF).trans ?_
  rw [← (measurePreserving_piFinTwo fun _ : Fin 2 ↦ normSurface d).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun y ↦ ?_
  rw [re_det_submatrix_finiteRankKernel_fin_two, mul_comm]
  rfl

/-- **Proposition 1**, second part, for real functions. -/
theorem integral_sum_pairs_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {f : Sph d × Sph d → ℝ}
    (hf : Integrable (fun p ↦ intensityTwo K p * f p) ((normSurface d).prod (normSurface d))) :
    ∫ x, ∑ i, ∑ j with j ≠ i, f (x i, x j) ∂dppMeasure K n =
      ∫ p, intensityTwo K p * f p ∂(normSurface d).prod (normSurface d) := by
  obtain ⟨φ, -, hφ, ho, rfl⟩ := exists_finiteRankKernel hK hn
  have hdet (y : Fin 2 → Sph d) :
      RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det =
        intensityTwo (finiteRankKernel φ) (y 0, y 1) :=
    re_det_submatrix_finiteRankKernel_fin_two φ y
  have hmp := measurePreserving_piFinTwo fun _ : Fin 2 ↦ normSurface d
  have hF : Integrable (fun y : Fin 2 → Sph d ↦
      RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det • f (y 0, y 1))
      (Measure.pi fun _ ↦ normSurface d) := by
    simp_rw [hdet, smul_eq_mul]
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  simp_rw [sum_offDiag_eq_sum_embedding]
  rw [dppMeasure_finiteRankKernel]
  refine (integral_sum_embedding_comp_determinantalEnsemble hφ ho
    (F := fun y : Fin 2 → Sph d ↦ f (y 0, y 1)) hF).trans ?_
  rw [← hmp.integral_comp']
  simp_rw [hdet, smul_eq_mul]
  rfl

end HarmonicEnsemble
