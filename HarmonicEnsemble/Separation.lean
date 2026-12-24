/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Energy.Harmonic

/-!
# The separation distance of the harmonic ensemble

Proposition 4 and Corollary 6 of the paper. The paper has the condition `t ≤ (d+6)/((2L+d)L)`, which
is too strong for Corollary 6. For `d ≥ 2` the inequality holds for all `t`; for `d = 1` it needs
one more factor.

## The argument

`2 G(t, x) = ∑_{i ≠ j} 1_{|x_i - x_j| ≤ t}`, and `|x - y| ≤ t` is `⟨x, y⟩ ≥ 1 - t²/2`. So
`𝔼 G = (π_L² κ / 2) ∫_{[⟨,⟩ ≥ 1 - t²/2]} (1 - P_L(u)²/P_L(1)²) (1 - u²)^{d/2-1} du`. Then Lemma 4
bounds the first factor by `2 L (L+d) (1-u) / (d+2)`, and `(1 - u²)^{d/2-1} ≤ c (2(1-u))^{d/2-1}`,
with `c = 1` for `d ≥ 2` and `c = (1 - t²/4)^{-1/2}` for `d = 1`.

## Implementation notes

* The formula for the second intensity of the harmonic ensemble and the fact that the ensemble is a
  probability measure are proved here again, privately, from `HarmonicEnsemble.Dpp`.
* NOTEBOOK: the proof of Proposition 4 in the paper uses `(2s - s²)^{d/2-1} ≤ (2s)^{d/2-1}`, which
  is false for `d = 1`. For `d = 1`, `L = 1`, `t = 2` the inequality of the proposition is false.
* NOTEBOOK: the condition `t ≤ (d+6)/((2L+d)L)` of the paper is too strong for Corollary 6, where
  `t` is of order `L^{-2+2/(d+2)}`.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace HarmonicEnsemble

variable {d : ℕ}

/-! ### The expected number of close pairs -/

private theorem isProbabilityMeasure_ensemble (hd : 1 ≤ d) (L : ℕ) :
    IsProbabilityMeasure (harmonicEnsemble d L) :=
  isProbabilityMeasure_dppMeasure (isProjectionKernel_harmonicKernel hd L)
    (hasTrace_harmonicKernel d L)

private theorem intensityTwo_eq (d L : ℕ) (p : Sph d × Sph d) :
    intensityTwo (harmonicKernel d L) p = (dimPoly d L : ℝ) ^ 2 *
      (1 - (jacobiPoly d L).eval (sphInner p.1 p.2) ^ 2 / (jacobiPoly d L).eval 1 ^ 2) := by
  rw [intensityTwo, harmonicKernel_self, harmonicKernel_self, harmonicKernel, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.natCast_re]
  ring

private theorem closePairs_eq_sum {n : ℕ} (t : ℝ) (x : Fin n → Sph d) :
    (closePairs t x : ℝ) =
      ∑ i, ∑ j, if i < j ∧ dist (x i) (x j) ≤ t then (1 : ℝ) else 0 := by
  classical
  rw [closePairs, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter,
    Fintype.sum_prod_type]

private theorem two_mul_closePairs {n : ℕ} (t : ℝ) (x : Fin n → Sph d) :
    2 * (closePairs t x : ℝ) =
      ∑ i, ∑ j with j ≠ i, if dist (x i) (x j) ≤ t then (1 : ℝ) else 0 := by
  have h (i j : Fin n) :
      (if j ≠ i then (if dist (x i) (x j) ≤ t then (1 : ℝ) else 0) else 0) =
        (if i < j ∧ dist (x i) (x j) ≤ t then (1 : ℝ) else 0) +
          if j < i ∧ dist (x j) (x i) ≤ t then (1 : ℝ) else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne', h.not_gt]
    · simp
    · simp [h, h.ne, h.not_gt, dist_comm]
  simp_rw [Finset.sum_filter, h, Finset.sum_add_distrib]
  rw [two_mul, closePairs_eq_sum]
  congr 1
  exact Finset.sum_comm

private theorem measurable_closePairs {n : ℕ} (t : ℝ) :
    Measurable fun x : Fin n → Sph d ↦ (closePairs t x : ℝ) := by
  simp_rw [closePairs_eq_sum]
  refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases h : i < j
  · simp only [h, true_and]
    exact measurableSet_le (by fun_prop) measurable_const
  · simp [h]

private theorem integrable_closePairs (hd : 1 ≤ d) (L : ℕ) (t : ℝ) :
    Integrable (fun x ↦ (closePairs t x : ℝ)) (harmonicEnsemble d L) := by
  have := isProbabilityMeasure_ensemble hd L
  refine (integrable_const (∑ _i : Fin (dimPoly d L), ∑ _j : Fin (dimPoly d L), (1 : ℝ))).mono'
    (measurable_closePairs t).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), closePairs_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs <;> norm_num

private theorem dist_le_iff (x y : Sph d) {t : ℝ} (ht : 0 ≤ t) :
    dist x y ≤ t ↔ 1 - t ^ 2 / 2 ≤ sphInner x y := by
  rw [← sq_le_sq₀ dist_nonneg ht, dist_sq_eq]
  constructor <;> intro h <;> linarith

/-- The function of `u = ⟨x, y⟩` whose integral is `2 𝔼 G`. -/
private noncomputable def pairFun (d L : ℕ) (t u : ℝ) : ℝ :=
  if 1 - t ^ 2 / 2 ≤ u then
    (dimPoly d L : ℝ) ^ 2 * (1 - (jacobiPoly d L).eval u ^ 2 / (jacobiPoly d L).eval 1 ^ 2)
  else 0

private theorem measurable_pairFun (d L : ℕ) (t : ℝ) : Measurable (pairFun d L t) :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private theorem intensityTwo_mul_indicator (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (p : Sph d × Sph d) :
    intensityTwo (harmonicKernel d L) p * (if dist p.1 p.2 ≤ t then (1 : ℝ) else 0) =
      pairFun d L t (sphInner p.1 p.2) := by
  simp only [intensityTwo_eq, dist_le_iff _ _ ht, pairFun, mul_ite, mul_one, mul_zero]

private theorem integrable_intensityTwo_mul (hd : 1 ≤ d) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : Sph d × Sph d ↦
        intensityTwo (harmonicKernel d L) p * (if dist p.1 p.2 ≤ t then (1 : ℝ) else 0))
      ((normSurface d).prod (normSurface d)) := by
  have : IsProbabilityMeasure (normSurface d) := by
    have h : surface d univ ≠ 0 := fun h ↦ (sphereArea_pos d).ne' <| by
      rw [← surface_real_univ, measureReal_def, h, ENNReal.toReal_zero]
    exact ⟨by rw [normSurface, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩
  have hK := isProjectionKernel_harmonicKernel hd L
  have hm : Measurable fun p : Sph d × Sph d ↦ pairFun d L t (sphInner p.1 p.2) :=
    (measurable_pairFun d L t).comp continuous_sphInner.measurable
  simp_rw [intensityTwo_mul_indicator L ht]
  refine (integrable_const ((dimPoly d L : ℝ) ^ 2)).mono' hm.aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  have h0 : 0 ≤ intensityTwo (harmonicKernel d L) p :=
    sub_nonneg.2 (hK.norm_sq_le p.1 p.2)
  have h1 : intensityTwo (harmonicKernel d L) p ≤ (dimPoly d L : ℝ) ^ 2 := by
    rw [intensityTwo_eq]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [← intensityTwo_mul_indicator L ht, Real.norm_eq_abs]
  split_ifs
  · rwa [mul_one, abs_of_nonneg h0]
  · rw [mul_zero, abs_zero]
    exact sq_nonneg _

/-- `𝔼 G` as an integral on `(-1, 1)`, together with the integrability of the integrand. -/
private theorem integral_closePairs_eq (hd : 1 ≤ d) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u ↦ pairFun d L t u * (1 - u ^ 2) ^ ((d : ℝ) / 2 - 1)) (Ioo (-1) 1) ∧
      ∫ x, (closePairs t x : ℝ) ∂harmonicEnsemble d L =
        sphereArea (d - 1) / sphereArea d *
          (∫ u in Ioo (-1 : ℝ) 1, pairFun d L t u * (1 - u ^ 2) ^ ((d : ℝ) / 2 - 1)) / 2 := by
  have v : Sph d := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hint := integrable_intensityTwo_mul hd L ht
  have h2 := integral_sum_pairs_dppMeasure (isProjectionKernel_harmonicKernel hd L)
    (hasTrace_harmonicKernel d L)
    (f := fun p ↦ if dist p.1 p.2 ≤ t then (1 : ℝ) else 0) hint
  simp_rw [intensityTwo_mul_indicator L ht] at h2 hint
  rw [integrable_prod_sphInner_iff v (measurable_pairFun d L t),
    integrable_sphInner_iff hd v (measurable_pairFun d L t)] at hint
  refine ⟨hint, ?_⟩
  rw [← integral_sphInner hd v (measurable_pairFun d L t),
    ← integral_prod_sphInner v (measurable_pairFun d L t), ← h2, eq_div_iff two_ne_zero,
    mul_comm, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ two_mul_closePairs t x)

private theorem integral_one_sub_rpow {a T : ℝ} (ha : 0 ≤ a) :
    ∫ u in (1 - T)..1, (1 - u) ^ a = T ^ (a + 1) / (a + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ a), sub_self, sub_sub_cancel,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]

/-- The integral of the bound of `(1 - P_L²/P_L(1)²) w`. -/
private theorem integral_pairFun_le (hd : 1 ≤ d) (L : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hw : ∀ u ∈ Ioo (-1 : ℝ) 1, 1 - t ^ 2 / 2 ≤ u →
      (1 - u ^ 2) ^ ((d : ℝ) / 2 - 1) ≤ c * (2 * (1 - u)) ^ ((d : ℝ) / 2 - 1)) :
    ∫ u in Ioo (-1 : ℝ) 1, pairFun d L t u * (1 - u ^ 2) ^ ((d : ℝ) / 2 - 1) ≤
      c * (dimPoly d L : ℝ) ^ 2 * (L * (L + d)) / (d + 2) ^ 2 * t ^ (d + 2) := by
  set a : ℝ := (d : ℝ) / 2 with ha
  have ha0 : 0 ≤ a := by positivity
  set T : ℝ := t ^ 2 / 2 with hT
  have hT0 : 0 ≤ T := by positivity
  set M : ℝ := c * (dimPoly d L : ℝ) ^ 2 * (2 * (L ^ 2 + L * d) / (d + 2)) * 2 ^ (a - 1) with hM
  have hM0 : 0 ≤ M := by positivity
  set B : ℝ → ℝ := (Icc (1 - T) 1).indicator fun u ↦ M * (1 - u) ^ a with hB
  have hcont : Continuous fun u : ℝ ↦ M * (1 - u) ^ a :=
    continuous_const.mul ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr ha0)
  have hBint : Integrable B :=
    (integrable_indicator_iff measurableSet_Icc).2 hcont.integrableOn_Icc
  have hB0 : ∀ u, 0 ≤ B u := fun u ↦ indicator_nonneg
    (fun v (hv : v ∈ Icc (1 - T) 1) ↦ mul_nonneg hM0 (Real.rpow_nonneg (sub_nonneg.2 hv.2) _)) u
  have hle : ∀ u ∈ Ioo (-1 : ℝ) 1, pairFun d L t u * (1 - u ^ 2) ^ (a - 1) ≤ B u := by
    intro u hu
    by_cases h : 1 - T ≤ u
    swap
    · rw [pairFun, ite_eq_right (hT ▸ h), zero_mul]
      exact hB0 u
    have h1 : 0 < 1 - u := by linarith [hu.2]
    have hw0 : 0 ≤ (1 - u ^ 2) ^ (a - 1) :=
      Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
    have hJ := one_sub_sq_jacobiPoly_le hd L h1.le (by linarith [hu.1])
    rw [sub_sub_cancel] at hJ
    have hu1 : u ∈ Icc (1 - T) 1 := ⟨h, hu.2.le⟩
    rw [pairFun, ite_eq_left (hT ▸ h), hB, indicator_of_mem hu1]
    calc _ ≤ (dimPoly d L : ℝ) ^ 2 * (2 * (L ^ 2 + L * d) / (d + 2) * (1 - u)) *
          (c * (2 * (1 - u)) ^ (a - 1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hJ (sq_nonneg _)) (hw u hu h) hw0 ?_
          exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) h1.le)
      _ = M * (1 - u) ^ a := by
          have h3 : (1 - u) ^ a = (1 - u) ^ (a - 1) * (1 - u) := by
            conv_rhs => enter [2]; rw [← Real.rpow_one (1 - u)]
            rw [← Real.rpow_add h1, sub_add_cancel]
          rw [Real.mul_rpow two_pos.le h1.le, h3, hM]
          ring
  have hBI : ∫ u, B u = M * (T ^ (a + 1) / (a + 1)) := by
    rw [hB, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
      integral_one_sub_rpow ha0]
  have hTa : T ^ (a + 1) = t ^ (d + 2) / 2 ^ (a + 1) := by
    rw [hT, Real.div_rpow (sq_nonneg t) two_pos.le, ← Real.rpow_natCast_mul ht,
      ← Real.rpow_natCast t (d + 2)]
    congr 2
    rw [ha]
    push_cast
    ring
  have h2a : (2 : ℝ) ^ (a + 1) = 2 ^ (a - 1) * 4 := by
    rw [show a + 1 = a - 1 + (2 : ℕ) by push_cast; ring, Real.rpow_add_natCast two_ne_zero]
    norm_num
  calc _ ≤ ∫ u in Ioo (-1 : ℝ) 1, B u :=
        setIntegral_mono_on (integral_closePairs_eq hd L ht).1 hBint.integrableOn
          measurableSet_Ioo hle
    _ ≤ ∫ u, B u := setIntegral_le_integral hBint (.of_forall hB0)
    _ = _ := by
        have : (0 : ℝ) < 2 ^ (a - 1) := Real.rpow_pos_of_pos two_pos _
        have h4 : a + 1 = ((d : ℝ) + 2) / 2 := by rw [ha]; ring
        rw [hBI, hTa, h2a, h4, hM]
        field_simp
        ring

private theorem integral_closePairs_le_of_weight (hd : 1 ≤ d) (L : ℕ) {t c : ℝ} (ht : 0 ≤ t)
    (hc : 0 ≤ c) (hw : ∀ u ∈ Ioo (-1 : ℝ) 1, 1 - t ^ 2 / 2 ≤ u →
      (1 - u ^ 2) ^ ((d : ℝ) / 2 - 1) ≤ c * (2 * (1 - u)) ^ ((d : ℝ) / 2 - 1)) :
    ∫ x, (closePairs t x : ℝ) ∂harmonicEnsemble d L ≤
      c * (L * (L + d) * (dimPoly d L : ℝ) ^ 2 * sphereArea (d - 1) /
        (2 * ((d : ℝ) + 2) ^ 2 * sphereArea d) * t ^ (d + 2)) := by
  have hk : 0 ≤ sphereArea (d - 1) / sphereArea d :=
    (div_pos (sphereArea_pos _) (sphereArea_pos _)).le
  rw [(integral_closePairs_eq hd L ht).2]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (integral_pairFun_le hd L ht hc hw) hk) two_pos.le).trans_eq ?_
  have := (sphereArea_pos d).ne'
  field_simp

/-! ### Proposition 4 -/

/-- **Proposition 4** for `d ≥ 2`, for all `t ≥ 0`. -/
theorem integral_closePairs_le (hd : 2 ≤ d) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (closePairs t x : ℝ) ∂harmonicEnsemble d L ≤
      L * (L + d) * (dimPoly d L : ℝ) ^ 2 * sphereArea (d - 1) /
        (2 * ((d : ℝ) + 2) ^ 2 * sphereArea d) * t ^ (d + 2) := by
  refine (integral_closePairs_le_of_weight (by omega) L ht zero_le_one fun u hu _ ↦ ?_).trans_eq
    (one_mul _)
  have ha : (0 : ℝ) ≤ (d : ℝ) / 2 - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [one_mul]
  exact Real.rpow_le_rpow (by nlinarith [hu.1, hu.2]) (by nlinarith [sq_nonneg (1 - u)]) ha

/-- **Proposition 4** for `d = 1`, with the factor `(1 - t²/4)^{-1/2}`. -/
theorem integral_closePairs_le_one (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht2 : t < 2) :
    ∫ x, (closePairs t x : ℝ) ∂harmonicEnsemble 1 L ≤
      L * (L + 1) * (dimPoly 1 L : ℝ) ^ 2 * sphereArea 0 / (2 * 3 ^ 2 * sphereArea 1) * t ^ 3 /
        √(1 - t ^ 2 / 4) := by
  have h4 : 0 < 1 - t ^ 2 / 4 := by nlinarith
  have hw : ∀ u ∈ Ioo (-1 : ℝ) 1, 1 - t ^ 2 / 2 ≤ u →
      (1 - u ^ 2) ^ (((1 : ℕ) : ℝ) / 2 - 1) ≤
        (√(1 - t ^ 2 / 4))⁻¹ * (2 * (1 - u)) ^ (((1 : ℕ) : ℝ) / 2 - 1) := by
    intro u hu h
    have h1 : 0 < 2 * (1 - u) := by linarith [hu.2]
    have h2 : 2 * (1 - u) * (1 - t ^ 2 / 4) ≤ 1 - u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * (1 - t ^ 2 / 4) ≤ 1 + u by linarith)
        (show 0 ≤ 1 - u by linarith [hu.2])]
    rw [show ((1 : ℕ) : ℝ) / 2 - 1 = -(1 / 2) by norm_num]
    refine (Real.rpow_le_rpow_of_nonpos (mul_pos h1 h4) h2 (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow h1.le h4.le, Real.rpow_neg h4.le, ← Real.sqrt_eq_rpow, mul_comm]
  refine (integral_closePairs_le_of_weight le_rfl L ht (by positivity) hw).trans_eq ?_
  rw [inv_mul_eq_div]
  norm_num

/-- For `d = 1`, `L = 1` and `t = 2`, a value that the paper allows, the inequality of
**Proposition 4** is not true. For `d = 1` and `L ≥ 2` only the proof fails: no counterexample is
known. -/
theorem not_integral_closePairs_le_one :
    (2 : ℝ) ≤ (1 + 6) / ((2 * 1 + 1) * 1) ∧
      (1 : ℝ) * (1 + 1) * (dimPoly 1 1 : ℝ) ^ 2 * sphereArea 0 / (2 * 3 ^ 2 * sphereArea 1) *
        2 ^ 3 < ∫ x, (closePairs 2 x : ℝ) ∂harmonicEnsemble 1 1 := by
  refine ⟨by norm_num, ?_⟩
  have h3 : dimPoly 1 1 = 3 := by
    have h := dimPoly_eq (d := 1) le_rfl 1
    norm_num at h
    exact_mod_cast h
  have hG : ∀ n, n = 3 → ∀ x : Fin n → Sph 1, closePairs 2 x = 3 := by
    rintro n rfl x
    have h2 (i j : Fin 3) : dist (x i) (x j) ≤ 2 := by
      rw [dist_le_iff _ _ zero_le_two]
      linarith [(sphInner_mem_Icc (x i) (x j)).1]
    simp only [closePairs, h2, and_true, Nat.card_eq_fintype_card]
    decide
  have := isProbabilityMeasure_ensemble (d := 1) le_rfl 1
  have hI : ∫ x, (closePairs 2 x : ℝ) ∂harmonicEnsemble 1 1 = 3 := by
    simp_rw [hG _ h3]
    simp
  have h0 : sphereArea 0 = 2 := by
    have : (0 : ℝ) < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    rw [sphereArea, Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
    field_simp
  have h1 : sphereArea 1 = 2 * Real.pi := by
    rw [sphereArea]
    norm_num
  rw [hI, h3, h0, h1]
  have := Real.pi_gt_three
  have e : (1 : ℝ) * (1 + 1) * ((3 : ℕ) : ℝ) ^ 2 * 2 / (2 * 3 ^ 2 * (2 * Real.pi)) * 2 ^ 3 =
      8 / Real.pi := by
    push_cast
    field_simp
    ring
  rw [e, div_lt_iff₀ Real.pi_pos]
  linarith

/-- The constant `C_d` of Proposition 4. -/
@[expose] noncomputable def constSep (d : ℕ) : ℝ :=
  Real.Gamma (d + 1) ^ (2 / (d : ℝ)) * sphereArea (d - 1) /
    (2 ^ (1 + 2 / (d : ℝ)) * ((d : ℝ) + 2) ^ 2 * sphereArea d)

/-- **Proposition 4**, the asymptotic form of the bound. -/
theorem tendsto_constSep (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ L * (L + d) * (dimPoly d L : ℝ) ^ 2 * sphereArea (d - 1) /
        (2 * ((d : ℝ) + 2) ^ 2 * sphereArea d) / (dimPoly d L : ℝ) ^ (2 + 2 / (d : ℝ))) atTop
      (𝓝 (constSep d)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h2f : (0 : ℝ) < 2 / d.factorial := by positivity
  have h1 := (tendsto_dimPoly_div_pow hd).rpow_const (p := 2 / (d : ℝ)) (Or.inl h2f.ne')
  have h2 : Tendsto (fun L : ℕ ↦ 1 + (d : ℝ) / L) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).const_add 1
  have h3 := (h2.div h1 (Real.rpow_pos_of_pos h2f _).ne').mul_const
    (sphereArea (d - 1) / (2 * ((d : ℝ) + 2) ^ 2 * sphereArea d))
  have hlim : 1 / (2 / (d.factorial : ℝ)) ^ (2 / (d : ℝ)) *
      (sphereArea (d - 1) / (2 * ((d : ℝ) + 2) ^ 2 * sphereArea d)) = constSep d := by
    have hf : (0 : ℝ) < d.factorial := by positivity
    have := (Real.rpow_pos_of_pos hf (2 / (d : ℝ))).ne'
    have := (Real.rpow_pos_of_pos two_pos (2 / (d : ℝ))).ne'
    have := (sphereArea_pos d).ne'
    rw [constSep, Real.Gamma_nat_eq_factorial, Real.div_rpow two_pos.le hf.le,
      Real.rpow_add two_pos, Real.rpow_one]
    field_simp
  rw [hlim] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hn : (0 : ℝ) < dimPoly d L := by exact_mod_cast dimPoly_pos d L
  have hpow : ((dimPoly d L : ℝ) / (L : ℝ) ^ d) ^ (2 / (d : ℝ)) =
      (dimPoly d L : ℝ) ^ (2 / (d : ℝ)) / (L : ℝ) ^ 2 := by
    rw [Real.div_rpow hn.le (by positivity), ← Real.rpow_natCast_mul hL0.le,
      mul_div_cancel₀ _ hd0, Real.rpow_two]
  have hsplit : (dimPoly d L : ℝ) ^ (2 + 2 / (d : ℝ)) =
      (dimPoly d L : ℝ) ^ 2 * (dimPoly d L : ℝ) ^ (2 / (d : ℝ)) := by
    rw [Real.rpow_add hn, Real.rpow_two]
  have := (Real.rpow_pos_of_pos hn (2 / (d : ℝ))).ne'
  have := (sphereArea_pos d).ne'
  simp only [Pi.div_apply]
  rw [hpow, hsplit]
  field_simp

/-- **Corollary 6**, first inequality. -/
theorem measure_sepDist_le (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) (t : ℝ) :
    (harmonicEnsemble d L).real {x | sepDist x ≤ t} ≤
      ∫ x, (closePairs t x : ℝ) ∂harmonicEnsemble d L := by
  have := isProbabilityMeasure_ensemble hd L
  have hn : 2 ≤ dimPoly d L := by
    refine le_trans ?_ (dimPoly_mono d hL)
    have h := dimPoly_eq hd 1
    rw [Nat.add_sub_cancel, Nat.choose_one_right] at h
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hd0] at h
    have h' : dimPoly d 1 = d + 2 * 1 := by exact_mod_cast h
    omega
  have hsub : {x : Fin (dimPoly d L) → Sph d | sepDist x ≤ t} ⊆
      {x | (1 : ℝ) ≤ closePairs t x} := by
    intro x hx
    have : Nonempty {p : Fin (dimPoly d L) × Fin (dimPoly d L) // p.1 ≠ p.2} :=
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
    obtain ⟨⟨⟨i, j⟩, hij⟩, h⟩ := exists_eq_ciInf_of_finite
      (f := fun p : {p : Fin (dimPoly d L) × Fin (dimPoly d L) // p.1 ≠ p.2} ↦
        dist (x p.val.1) (x p.val.2))
    have hdist : dist (x i) (x j) ≤ t := h.le.trans hx
    have : Nonempty {p : Fin (dimPoly d L) × Fin (dimPoly d L) //
        p.1 < p.2 ∧ dist (x p.1) (x p.2) ≤ t} := by
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact ⟨⟨(i, j), h', hdist⟩⟩
      · exact ⟨⟨(j, i), h', by rwa [dist_comm]⟩⟩
    change (1 : ℝ) ≤ (closePairs t x : ℝ)
    exact Nat.one_le_cast.2 (show 0 < closePairs t x from Nat.card_pos)
  refine (measureReal_mono hsub).trans ?_
  simpa using mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun x : Fin (dimPoly d L) → Sph d ↦ Nat.cast_nonneg (α := ℝ) (closePairs t x))
    (integrable_closePairs hd L t) 1

private theorem tendsto_dimPoly_atTop (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (dimPoly d L : ℝ)) atTop atTop := by
  obtain ⟨c, C, hc, -, h⟩ := exists_dimPoly_bounds hd
  refine tendsto_atTop_mono (fun L ↦ le_trans ?_ (h L).1)
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg L)) (by omega))

/-- `t_L^{d+2} = α^{d+2} n^{-(2 + 2/d)}`. -/
private theorem scale_pow (hd : 1 ≤ d) (α : ℝ) {n : ℝ} (hn : 0 < n) :
    (α * n ^ (-((2 * d + 2) / ((d : ℝ) ^ 2 + 2 * d)))) ^ (d + 2) =
      α ^ (d + 2) / n ^ (2 + 2 / (d : ℝ)) := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [mul_pow, ← Real.rpow_mul_natCast hn.le, div_eq_mul_inv (α ^ (d + 2)), ← Real.rpow_neg hn.le]
  congr 2
  have : (d : ℝ) ^ 2 + 2 * d ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Corollary 6**, second inequality, for all `α > 0`:
`𝔼 G(α n^{-(2d+2)/(d²+2d)}, x) ≤ C_d α^{d+2} + o(1)`. -/
theorem integral_closePairs_asymptotic (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∫ x, (closePairs
        (α * (dimPoly d L : ℝ) ^ (-((2 * d + 2) / ((d : ℝ) ^ 2 + 2 * d)))) x : ℝ)
          ∂harmonicEnsemble d L ≤ constSep d * α ^ (d + 2) + ε := by
  set t : ℕ → ℝ := fun L ↦
    α * (dimPoly d L : ℝ) ^ (-((2 * d + 2) / ((d : ℝ) ^ 2 + 2 * d))) with ht
  have ht0 : ∀ L, 0 ≤ t L := fun L ↦ mul_nonneg hα.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have htlim : Tendsto t atTop (𝓝 0) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have he : (0 : ℝ) < (2 * d + 2) / ((d : ℝ) ^ 2 + 2 * d) := by positivity
    simpa using ((tendsto_rpow_neg_atTop he).comp (tendsto_dimPoly_atTop hd)).const_mul α
  -- the bound of Proposition 4 at `t L`, without the factor of the case `d = 1`
  set b : ℕ → ℝ := fun L ↦ L * (L + d) * (dimPoly d L : ℝ) ^ 2 * sphereArea (d - 1) /
    (2 * ((d : ℝ) + 2) ^ 2 * sphereArea d) * t L ^ (d + 2) with hb
  have hblim : Tendsto b atTop (𝓝 (constSep d * α ^ (d + 2))) := by
    refine ((tendsto_constSep hd).mul_const (α ^ (d + 2))).congr fun L ↦ ?_
    have hn : (0 : ℝ) < dimPoly d L := by exact_mod_cast dimPoly_pos d L
    simp only [hb, ht]
    rw [scale_pow hd α hn]
    ring
  obtain ⟨c, hc, hle⟩ : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧
      ∀ᶠ L in atTop, ∫ x, (closePairs (t L) x : ℝ) ∂harmonicEnsemble d L ≤ c L * b L := by
    rcases hd.eq_or_lt with rfl | hd2
    · refine ⟨fun L ↦ (√(1 - t L ^ 2 / 4))⁻¹, ?_, ?_⟩
      · have h := (((htlim.pow 2).div_const 4).const_sub 1).sqrt
        simpa using h.inv₀ (by norm_num)
      · filter_upwards [htlim.eventually_lt_const two_pos] with L hL
        refine (integral_closePairs_le_one L (ht0 L) hL).trans_eq ?_
        rw [inv_mul_eq_div]
        simp only [hb]
        norm_num
    · exact ⟨fun _ ↦ 1, tendsto_const_nhds, .of_forall fun L ↦
        (integral_closePairs_le hd2 L (ht0 L)).trans_eq (one_mul _).symm⟩
  have hlim := hc.mul hblim
  rw [one_mul] at hlim
  filter_upwards [hle, hlim.eventually_le_const (lt_add_of_pos_right _ hε)] with L h1 h2
  exact h1.trans h2

end HarmonicEnsemble
