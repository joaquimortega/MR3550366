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
# The determinantal process of a projection kernel

Proposition 1, Corollary 1 and formula (34) of the paper, and an inequality of Chernoff type for the
number of points in a set. The theory of finite determinantal ensembles is in Tau Ceti.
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

private theorem dppMeasure_finiteRankKernel (φ : Fin n → Sph d → ℂ) :
    dppMeasure (finiteRankKernel φ) n = determinantalEnsemble (normSurface d) φ := by
  rw [determinantalEnsemble_def, dppMeasure]
  congr 1
  ext x
  rw [determinantalDensity_eq_re_det_finiteRankKernel_div_factorial]
  simp

private theorem exists_finiteRankKernel (hK : IsProjectionKernel K) (hn : HasTrace K n) :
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

private theorem measurable_intensityTwo (hK : IsProjectionKernel K) :
    Measurable (intensityTwo K) := by
  have h : Measurable fun p : Sph d × Sph d ↦ K p.1 p.2 := hK.measurable
  have hd : Measurable fun x ↦ K x x := h.comp (measurable_id.prodMk measurable_id)
  exact ((Complex.measurable_re.comp (hd.comp measurable_fst)).mul
    (Complex.measurable_re.comp (hd.comp measurable_snd))).sub (h.norm.pow_const 2)

private theorem intensityTwo_nonneg (hK : IsProjectionKernel K) (p : Sph d × Sph d) :
    0 ≤ intensityTwo K p :=
  sub_nonneg.2 (hK.norm_sq_le p.1 p.2)

private theorem intensityTwo_self (hK : IsProjectionKernel K) (x : Sph d) :
    intensityTwo K (x, x) = 0 := by
  have h : K x x = ((K x x).re : ℂ) := Complex.ext rfl (by simp [(hK.apply_self_nonneg x).2])
  have h2 : ‖K x x‖ = (K x x).re := by
    conv_lhs => rw [h]
    rw [Complex.norm_real, Real.norm_of_nonneg (hK.apply_self_nonneg x).1]
  simp [intensityTwo, h2, sq]

private theorem integrable_re_apply_self (hn : HasTrace K n) :
    Integrable (fun x ↦ (K x x).re) (normSurface d) :=
  hn.1.re

private theorem integrable_norm_sq (hK : IsProjectionKernel K) (hn : HasTrace K n) :
    Integrable (fun p : Sph d × Sph d ↦ ‖K p.1 p.2‖ ^ 2)
      ((normSurface d).prod (normSurface d)) := by
  have h : Measurable fun p : Sph d × Sph d ↦ K p.1 p.2 := hK.measurable
  refine ((integrable_re_apply_self hn).mul_prod (integrable_re_apply_self hn)).mono'
    (h.norm.pow_const 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hK.norm_sq_le p.1 p.2

private theorem integrable_intensityTwo (hK : IsProjectionKernel K) (hn : HasTrace K n) :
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

/-- The expectation of a linear statistic. -/
theorem integral_linStat_dppMeasure (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {φ : Sph d → ℂ} (hφ : Integrable (fun x ↦ K x x * φ x) (normSurface d)) :
    ∫ x, linStat φ x ∂dppMeasure K n = ∫ x, K x x * φ x ∂normSurface d := by
  have hre (x : Sph d) : K x x * φ x = (K x x).re • φ x := by
    rw [Complex.real_smul]
    congr 1
    exact Complex.ext rfl (by simp [(hK.apply_self_nonneg x).2])
  simp_rw [hre] at hφ ⊢
  obtain ⟨ψ, -, hψ, ho, rfl⟩ := exists_finiteRankKernel hK hn
  rw [dppMeasure_finiteRankKernel]
  exact integral_sum_apply_determinantalEnsemble hψ ho hφ

/-- `∫ |K(x, y)|² dμ(y) = K(x, x)`. -/
private theorem integral_norm_sq (hK : IsProjectionKernel K) (x : Sph d) :
    ∫ y, ‖K x y‖ ^ 2 ∂normSurface d = (K x x).re := by
  have h : ∫ y, ((‖K x y‖ ^ 2 : ℝ) : ℂ) ∂normSurface d = K x x := by
    rw [← hK.integral_mul x x]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only
    rw [← hK.conj_apply x y, Complex.mul_conj']
    norm_cast
  rw [← h, integral_complex_ofReal, Complex.ofReal_re]

/-- The symmetrization in formula (34). -/
private theorem integral_symmetrize (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {f g : Sph d → ℝ} (hf : Measurable f) (hg : Measurable g) {M : ℝ} (hfM : ∀ x, |f x| ≤ M)
    (hgM : ∀ x, |g x| ≤ M) :
    1 / 2 * ∫ p : Sph d × Sph d, (f p.1 - f p.2) * (g p.1 - g p.2) * ‖K p.1 p.2‖ ^ 2
        ∂(normSurface d).prod (normSurface d) =
      ∫ x, (K x x).re * (f x * g x) ∂normSurface d -
        ∫ x, ∫ y, f x * g y * ‖K x y‖ ^ 2 ∂normSurface d ∂normSurface d := by
  set ν := (normSurface d).prod (normSurface d) with hν
  have hsymm (p : Sph d × Sph d) : ‖K p.2 p.1‖ = ‖K p.1 p.2‖ := by
    rw [← hK.conj_apply p.1 p.2, RCLike.norm_conj]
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
    simp only [Prod.fst_swap, Prod.snd_swap, hsymm]
  have hswap' : ∫ p, f p.2 * g p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν =
      ∫ p, f p.1 * g p.2 * ‖K p.1 p.2‖ ^ 2 ∂ν := by
    rw [hν, ← integral_prod_swap]
    simp only [Prod.fst_swap, Prod.snd_swap, hsymm]
  have hdiag : ∫ p, f p.1 * g p.1 * ‖K p.1 p.2‖ ^ 2 ∂ν =
      ∫ x, (K x x).re * (f x * g x) ∂normSurface d := by
    rw [integral_prod _ h11]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only
    rw [integral_const_mul, integral_norm_sq hK, mul_comm]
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

private theorem measurable_countIn {A : Set (Sph d)} (hA : MeasurableSet A) :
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
  have hsymm (p : Sph d × Sph d) : ‖K p.2 p.1‖ = ‖K p.1 p.2‖ := by
    rw [← hK.conj_apply p.1 p.2, RCLike.norm_conj]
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
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [h1, h2, hsymm]
  rw [← hν]
  simp_rw [hpt]
  rw [integral_add (hi.indicator (hA.prod hA.compl)) (hi.indicator (hA.compl.prod hA)),
    integral_indicator (hA.prod hA.compl), integral_indicator (hA.compl.prod hA), hswap]
  ring

/-! ### The Chernoff inequality -/

/-- `log 𝔼 e^{t (B - p)} ≤ t² p (1 - p)` for a Bernoulli variable `B` of parameter `p`. -/
private theorem bernoulli_mgf_le {p t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ 1) :
    1 + (Real.exp t - 1) * p ≤ Real.exp (t * p + t ^ 2 * (p * (1 - p))) := by
  have key {y : ℝ} (hy : |y| ≤ 1) : Real.exp y ≤ 1 + y + y ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hy)).2
    linarith
  have hb {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) : |t * c| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul ht hc1 hc zero_le_one).trans_eq (one_mul 1)
  have h0 := key (y := -(t * p)) (by rw [abs_neg]; exact hb hp hp1)
  have h1 := key (hb (sub_nonneg.2 hp1) (sub_le_self 1 hp))
  have h : (1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p)) ≤
      Real.exp (t ^ 2 * (p * (1 - p))) :=
    calc _ ≤ (1 - p) * (1 + -(t * p) + (-(t * p)) ^ 2) +
          p * (1 + t * (1 - p) + (t * (1 - p)) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hp1))
            (mul_le_mul_of_nonneg_left h1 hp)
      _ = t ^ 2 * (p * (1 - p)) + 1 := by ring
      _ ≤ _ := Real.add_one_le_exp _
  have e : Real.exp (t * (1 - p)) = Real.exp t * Real.exp (-(t * p)) := by
    rw [← Real.exp_add]; ring_nf
  have e1 : Real.exp (t * p) * Real.exp (-(t * p)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc 1 + (Real.exp t - 1) * p
      = Real.exp (t * p) * ((1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p))) := by
        rw [e]
        linear_combination (-(1 - p + p * Real.exp t)) * e1
    _ ≤ Real.exp (t * p) * Real.exp (t ^ 2 * (p * (1 - p))) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

/-- The matrix `(∫_A φ_i conj φ_j)`. -/
private noncomputable def gramOn (φ : Fin n → Sph d → ℂ) (A : Set (Sph d)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ∫ x in A, φ i x * star (φ j x) ∂normSurface d

private theorem posSemidef_gramOn {φ : Fin n → Sph d → ℂ}
    (hφ : ∀ i, MemLp (φ i) 2 (normSurface d)) (A : Set (Sph d)) :
    (gramOn φ A).PosSemidef := by
  have hs (i : Fin n) : MemLp (star (φ i)) 2 ((normSurface d).restrict A) :=
    (hφ i).star.restrict A
  have h : gramOn φ A = Matrix.gram ℂ fun i ↦ (hs i).toLp _ := by
    ext i j
    rw [Matrix.gram_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hs i).coeFn_toLp, (hs j).coeFn_toLp] with x hi hj
    rw [hi, hj, RCLike.inner_apply, Pi.star_apply, Pi.star_apply, ← RCLike.star_def, star_star,
      mul_comm]
  rw [h]
  exact Matrix.posSemidef_gram ℂ _

/-- The eigenvalues of a Hermitian matrix `0 ≤ G ≤ 1` are in `[0, 1]`. -/
private theorem eigenvalues_mem_Icc {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef)
    (hG1 : (1 - G).PosSemidef) (i : Fin n) : hG.isHermitian.eigenvalues i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨hG.eigenvalues_nonneg i, ?_⟩
  set v : Fin n → ℂ := ⇑(hG.isHermitian.eigenvectorBasis i) with hv
  have hvv : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hG.isHermitian.eigenvectorBasis.orthonormal.1 i]
    simp
  have h := hG1.re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, hG.isHermitian.mulVec_eigenvectorBasis i,
    ← hv, dotProduct_sub, dotProduct_smul, hvv] at h
  simpa using h

/-- Determinant and traces of a Hermitian matrix in terms of its eigenvalues. -/
private theorem det_one_add_smul_eq_prod {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (c : ℂ) : (1 + c • G).det = ∏ i, (1 + c * hG.eigenvalues i) := by
  set U := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hG.eigenvectorUnitary with hU
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues)
  have h : 1 + c • G = U (1 + c • D) := by
    rw [map_add, map_one, map_smul, ← hG.spectral_theorem]
  have hdet (M : Matrix (Fin n) (Fin n) ℂ) : (U M).det = M.det := by
    rw [hU, Unitary.conjStarAlgAut_apply, Matrix.det_mul_right_comm,
      Unitary.mul_star_self_of_mem hG.eigenvectorUnitary.property, one_mul]
  have hD : 1 + c • D = Matrix.diagonal fun i ↦ 1 + c * hG.eigenvalues i := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    rfl
  rw [h, hdet, hD, Matrix.det_diagonal]

private theorem trace_mul_self_eq_sum {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) :
    (G * G).trace = ∑ i, (hG.eigenvalues i : ℂ) ^ 2 := by
  set U := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hG.eigenvectorUnitary with hU
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues)
  have h : G * G = U (D * D) := by rw [map_mul, ← hG.spectral_theorem]
  have htr (M : Matrix (Fin n) (Fin n) ℂ) : (U M).trace = M.trace := by
    rw [hU, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.star_mul_self_of_mem hG.eigenvectorUnitary.property, one_mul]
  rw [h, htr, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [sq]

/-- `tr G² = ∫_A ∫_A |K(x, y)|²`. -/
private theorem trace_mul_self_gramOn {φ : Fin n → Sph d → ℂ}
    (hφ : ∀ i, MemLp (φ i) 2 (normSurface d)) {A : Set (Sph d)} :
    (gramOn φ A * gramOn φ A).trace =
      ((∫ x in A, ∫ y in A, ‖finiteRankKernel φ x y‖ ^ 2 ∂normSurface d
        ∂normSurface d : ℝ) : ℂ) := by
  set ν := (normSurface d).restrict A
  have hint (i j : Fin n) : Integrable (fun x ↦ φ i x * star (φ j x)) ν :=
    ((hφ i).integrable_mul (hφ j).star).restrict
  have hpt (x y : Sph d) : ((‖finiteRankKernel φ x y‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (φ i x * star (φ j x)) * (φ j y * star (φ i y)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', finiteRankKernel_def, map_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, RCLike.star_def, Complex.conj_conj]
    ring
  have hinner (x : Sph d) : ((∫ y, ‖finiteRankKernel φ x y‖ ^ 2 ∂ν : ℝ) : ℂ) =
      ∑ i, ∑ j, (φ i x * star (φ j x)) * gramOn φ A j i := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint j i).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint j i).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [← integral_complex_ofReal]
  simp_rw [hinner]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply,
    integral_finsetSum _ fun j _ ↦ (hint i j).mul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_mul_const _ _).symm

/-- The mean and the variance of `n_A` are `tr G` and `tr G - tr G²`. -/
private theorem integral_countIn_eq_trace {φ : Fin n → Sph d → ℂ}
    (hφ : ∀ i, MemLp (φ i) 2 (normSurface d))
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂normSurface d = if i = j then 1 else 0)
    {A : Set (Sph d)} (hA : MeasurableSet A) :
    ((∫ x, countIn A x ∂determinantalEnsemble (normSurface d) φ : ℝ) : ℂ) =
        (gramOn φ A).trace ∧
      ((variance (countIn A) (determinantalEnsemble (normSurface d) φ) : ℝ) : ℂ) =
        (gramOn φ A).trace - (gramOn φ A * gramOn φ A).trace := by
  set χ : Sph d → ℝ := A.indicator fun _ ↦ (1 : ℝ) with hχ
  set μ := normSurface d
  set K := finiteRankKernel φ with hKdef
  have hχm : Measurable χ := measurable_const.indicator hA
  have hint (i j : Fin n) : Integrable (fun x ↦ φ i x * star (φ j x)) μ :=
    (hφ i).integrable_mul (hφ j).star
  have hKd : Integrable (fun x ↦ RCLike.re (K x x)) μ := (integrable_finiteRankKernel_self hφ).re
  have h1 : Integrable (fun x ↦ RCLike.re (K x x) • χ x) μ := by
    refine hKd.mul_bdd (c := 1) hχm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hχ, hx]
  have h2 : Integrable (fun x ↦ RCLike.re (K x x) * χ x ^ 2) μ := by
    refine hKd.mul_bdd (c := 1) (hχm.pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hχ, hx]
  have htr : ((∫ x in A, RCLike.re (K x x) ∂μ : ℝ) : ℂ) = (gramOn φ A).trace := by
    have him (x : Sph d) : ((RCLike.re (K x x) : ℝ) : ℂ) = ∑ i, φ i x * star (φ i x) := by
      rw [hKdef, finiteRankKernel_def]
      refine Complex.conj_eq_iff_re.1 ?_
      simp [mul_comm]
    rw [← integral_complex_ofReal]
    simp_rw [him]
    rw [integral_finsetSum _ fun i _ ↦ (hint i i).restrict]
    rfl
  have hmean : ∫ x, RCLike.re (K x x) • χ x ∂μ = ∫ x in A, RCLike.re (K x x) ∂μ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hχ, hx]
  have hsq : ∫ x, RCLike.re (K x x) * χ x ^ 2 ∂μ = ∫ x in A, RCLike.re (K x x) ∂μ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hχ, hx]
  have hoff : ∫ x, ∫ y, χ x * χ y * ‖K x y‖ ^ 2 ∂μ ∂μ =
      ∫ x in A, ∫ y in A, ‖K x y‖ ^ 2 ∂μ ∂μ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      rw [← integral_indicator hA]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ A <;> simp [hχ, hx, hy]
    · simp [hχ, hx]
  refine ⟨?_, ?_⟩
  · rw [show countIn A = fun x : Fin n → Sph d ↦ ∑ i, χ (x i) from rfl,
      integral_sum_apply_determinantalEnsemble hφ ho h1, hmean, htr]
  · rw [show countIn A = fun x : Fin n → Sph d ↦ ∑ i, χ (x i) from rfl,
      variance_sum_apply_determinantalEnsemble hφ ho hχm.aestronglyMeasurable h2, hsq, hoff,
      Complex.ofReal_sub, htr, trace_mul_self_gramOn hφ]

/-- The generating function `𝔼 e^{t n_A} = det (1 + (e^t - 1) G)`. -/
private theorem mgf_countIn_eq_det {φ : Fin n → Sph d → ℂ}
    (hφ : ∀ i, MemLp (φ i) 2 (normSurface d))
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂normSurface d = if i = j then 1 else 0)
    {A : Set (Sph d)} (hA : MeasurableSet A) (t : ℝ) :
    ((mgf (countIn A) (determinantalEnsemble (normSurface d) φ) t : ℝ) : ℂ) =
      (1 + ((Real.exp t - 1 : ℝ) : ℂ) • gramOn φ A).det := by
  set c : ℂ := ((Real.exp t - 1 : ℝ) : ℂ)
  set g : Sph d → ℂ := A.indicator fun _ ↦ c with hg
  have hgi (i j : Fin n) :
      (fun x ↦ φ i x * (g x * star (φ j x))) =
        A.indicator fun x ↦ c * (φ i x * star (φ j x)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hg, hx, mul_left_comm]
  have hint (i j : Fin n) : Integrable (fun x ↦ φ i x * (g x * star (φ j x))) (normSurface d) := by
    rw [hgi]
    exact (((hφ i).integrable_mul (hφ j).star).const_mul c).indicator hA
  have hpt (x : Fin n → Sph d) :
      ((Real.exp (t * countIn A x) : ℝ) : ℂ) = ∏ j, (1 + g (x j)) := by
    rw [show countIn A x = ∑ i, A.indicator (fun _ ↦ (1 : ℝ)) (x i) from rfl, Finset.mul_sum,
      Real.exp_sum, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hx : x j ∈ A <;> simp [hg, c, hx]
  rw [mgf, ← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_prod_one_add_determinantalEnsemble hφ ho hint]
  congr 2
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, gramOn, smul_eq_mul, hgi]
  rw [integral_indicator hA, integral_const_mul]

/-- The sub-Gaussian bound for the number of points in a set. -/
private theorem mgf_countIn_le {φ : Fin n → Sph d → ℂ}
    (hφ : ∀ i, MemLp (φ i) 2 (normSurface d))
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂normSurface d = if i = j then 1 else 0)
    {A : Set (Sph d)} (hA : MeasurableSet A) {t : ℝ} (ht : |t| ≤ 1) :
    mgf (countIn A) (determinantalEnsemble (normSurface d) φ) t ≤
      Real.exp (t * ∫ x, countIn A x ∂determinantalEnsemble (normSurface d) φ +
        t ^ 2 * variance (countIn A) (determinantalEnsemble (normSurface d) φ)) := by
  have hG := posSemidef_gramOn hφ A
  have hG1 : (1 - gramOn φ A).PosSemidef := by
    have h : 1 - gramOn φ A = gramOn φ Aᶜ := by
      ext i j
      rw [Matrix.sub_apply, Matrix.one_apply, ← ho i j, sub_eq_iff_eq_add']
      exact (integral_add_compl hA ((hφ i).integrable_mul (hφ j).star)).symm
    rw [h]
    exact posSemidef_gramOn hφ _
  set p := hG.isHermitian.eigenvalues
  have hp (i : Fin n) : p i ∈ Icc (0 : ℝ) 1 := eigenvalues_mem_Icc hG hG1 i
  obtain ⟨hm, hv⟩ := integral_countIn_eq_trace hφ ho hA
  have htr : (gramOn φ A).trace = ∑ i, (p i : ℂ) := hG.isHermitian.trace_eq_sum_eigenvalues
  have hm' : ∫ x, countIn A x ∂determinantalEnsemble (normSurface d) φ = ∑ i, p i := by
    rw [← Complex.ofReal_inj, hm, htr, Complex.ofReal_sum]
  have hv' : variance (countIn A) (determinantalEnsemble (normSurface d) φ) =
      ∑ i, p i * (1 - p i) := by
    rw [← Complex.ofReal_inj, hv, htr, trace_mul_self_eq_sum hG.isHermitian,
      ← Finset.sum_sub_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [p]
    push_cast
    ring
  have hmgf : mgf (countIn A) (determinantalEnsemble (normSurface d) φ) t =
      ∏ i, (1 + (Real.exp t - 1) * p i) := by
    rw [← Complex.ofReal_inj, mgf_countIn_eq_det hφ ho hA,
      det_one_add_smul_eq_prod hG.isHermitian, Complex.ofReal_prod]
    simp [p]
  rw [hmgf, hm', hv', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦
    bernoulli_mgf_le (hp i).1 (hp i).2 ht
  have h1 : 1 + (Real.exp t - 1) * p i = (1 - p i) + p i * Real.exp t := by ring
  rw [h1]
  exact add_nonneg (sub_nonneg.2 (hp i).2) (mul_nonneg (hp i).1 (Real.exp_pos t).le)

/-- Chernoff's method: a sub-Gaussian bound of the moment generating function at `±t` gives a
two-sided tail bound. -/
private theorem measureReal_le_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {X : Ω → ℝ} {m V t : ℝ} (ht : 0 ≤ t)
    (hint : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * X ω)) ν)
    (hp : mgf X ν t ≤ Real.exp (t * m + t ^ 2 * V))
    (hn : mgf X ν (-t) ≤ Real.exp (-t * m + (-t) ^ 2 * V)) (u : ℝ) :
    ν.real {ω | u ≤ |X ω - m|} ≤ 2 * Real.exp (-(t * u) + t ^ 2 * V) := by
  have h1 : ν.real {ω | m + u ≤ X ω} ≤ Real.exp (-(t * u) + t ^ 2 * V) := by
    refine (measure_ge_le_exp_mul_mgf _ ht (hint t)).trans ?_
    refine (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf
  have h2 : ν.real {ω | X ω ≤ m - u} ≤ Real.exp (-(t * u) + t ^ 2 * V) := by
    refine (measure_le_le_exp_mul_mgf _ (neg_nonpos.2 ht) (hint (-t))).trans ?_
    refine (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf
  have hsub : {ω | u ≤ |X ω - m|} ⊆ {ω | m + u ≤ X ω} ∪ {ω | X ω ≤ m - u} := by
    intro ω (hω : u ≤ |X ω - m|)
    rcases le_abs.1 hω with h | h
    · exact Or.inl (show m + u ≤ X ω by linarith)
    · exact Or.inr (show X ω ≤ m - u by linarith)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- An inequality of Chernoff type for the number of points in a set, which is a sum of independent
Bernoulli variables. -/
theorem measure_le_abs_countIn_sub_le (hK : IsProjectionKernel K) (hn : HasTrace K n)
    {A : Set (Sph d)} (hA : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (u : ℝ) :
    dppMeasure K n {x | u ≤ |countIn A x - ∫ y, countIn A y ∂dppMeasure K n|} ≤
      ENNReal.ofReal
        (2 * Real.exp (-(t * u) + t ^ 2 * variance (countIn A) (dppMeasure K n))) := by
  have := isProbabilityMeasure_dppMeasure hK hn
  have hint (s : ℝ) : Integrable (fun x : Fin n → Sph d ↦ Real.exp (s * countIn A x))
      (dppMeasure K n) := by
    refine Integrable.of_bound ((measurable_countIn hA).const_mul s).exp.aestronglyMeasurable
      (Real.exp (|s| * n)) (.of_forall fun x ↦ ?_)
    have h0 : 0 ≤ countIn A x := by
      change 0 ≤ ∑ i, A.indicator (fun _ ↦ (1 : ℝ)) (x i)
      exact Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h1 : countIn A x ≤ n := by
      change ∑ i, A.indicator (fun _ ↦ (1 : ℝ)) (x i) ≤ n
      refine (Finset.sum_le_sum fun i _ ↦
        indicator_le_self' (s := A) (f := fun _ : Sph d ↦ (1 : ℝ))
          (fun _ _ ↦ zero_le_one) (x i)).trans_eq ?_
      simp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg s))
  have hmgf {s : ℝ} (hs : |s| ≤ 1) : mgf (countIn A) (dppMeasure K n) s ≤
      Real.exp (s * ∫ x, countIn A x ∂dppMeasure K n +
        s ^ 2 * variance (countIn A) (dppMeasure K n)) := by
    obtain ⟨φ, -, hφ, ho, rfl⟩ := exists_finiteRankKernel hK hn
    rw [dppMeasure_finiteRankKernel]
    exact mgf_countIn_le hφ ho hA hs
  have habs : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (measureReal_le_abs_sub_le ht hint (hmgf habs)
    (hmgf (by rwa [abs_neg])) u)

end HarmonicEnsemble
