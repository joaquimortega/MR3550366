/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Dpp
public import HarmonicEnsemble.Energy.Harmonic
public import HarmonicEnsemble.Special.JacobiBounds
import HarmonicEnsemble.Linear.Constant

/-!
# The variance of the number of points in a spherical cap

Proposition 2 of the paper.

## Implementation notes

The argument is that of the paper. The radii `θ` are used directly (the paper writes `θ = α_L / L`),
and the mean value of `u²` is the one of `integral_jacobiU_sq_div_sin_sq_le`, with an explicit
remainder.

NOTEBOOK: after "By rotation invariance" the paper writes an equality; it is an inequality `≤`,
because `Aᶜ` is only contained in `{y : d(x, y) ≥ θ - η}`. With `cos² ≤ 1` in (2) and the correct
primitive `-2 cot(θ/2)` of `1/sin²(θ/2)`, the argument of the paper gives twice the printed
constant; the printed constant is obtained from the mean value `1/2` of `cos²`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The constant of Proposition 2, without the factor `θ^{d-1}`. -/
@[expose] noncomputable def constVar (d : ℕ) : ℝ :=
  4 / (2 ^ d * Real.pi * Real.Gamma ((d : ℝ) / 2) ^ 2)

/-! ### The variance as a double integral -/

/-- `Var(n_A) = ∫_A ∫_{Aᶜ} |K_L(x, y)|²`. -/
private theorem variance_cap_eq (hd : 1 ≤ d) (L : ℕ) {A : Set (Sph d)} (hA : MeasurableSet A) :
    variance (countIn A) (harmonicEnsemble d L) =
      ∫ x in A, ∫ y in Aᶜ, ‖harmonicKernel d L x y‖ ^ 2 ∂normSurface d ∂normSurface d := by
  have : NeZero d := ⟨by omega⟩
  unfold harmonicEnsemble
  rw [variance_countIn_dppMeasure (isProjectionKernel_harmonicKernel hd L)
    (hasTrace_harmonicKernel d L) hA]
  have hc : Continuous fun p : Sph d × Sph d ↦ ‖harmonicKernel d L p.1 p.2‖ ^ 2 :=
    (continuous_harmonicKernel d L).norm.pow 2
  exact setIntegral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn

/-- `Var(n_A) ≤ 𝔼 n_A = π_L μ(A)`. -/
private theorem variance_cap_le_mul (hd : 1 ≤ d) (L : ℕ) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    variance (countIn A) (harmonicEnsemble d L) ≤ dimPoly d L * (normSurface d).real A := by
  have : NeZero d := ⟨by omega⟩
  have hK := isProjectionKernel_harmonicKernel hd L
  have hc : Continuous fun p : Sph d × Sph d ↦ ‖harmonicKernel d L p.1 p.2‖ ^ 2 :=
    (continuous_harmonicKernel d L).norm.pow 2
  -- `∫ |K(x, y)|² dμ(y) = K(x, x) = π_L`
  have htot (x : Sph d) : ∫ y, ‖harmonicKernel d L x y‖ ^ 2 ∂normSurface d = dimPoly d L := by
    have h := hK.integral_mul x x
    have e : ∀ y, harmonicKernel d L x y * harmonicKernel d L y x =
        ((‖harmonicKernel d L x y‖ ^ 2 : ℝ) : ℂ) := fun y ↦ by
      rw [← hK.conj_apply x y, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [e] at h
    rw [integral_complex_ofReal, harmonicKernel_self] at h
    exact_mod_cast h
  rw [variance_cap_eq hd L hA]
  calc ∫ x in A, ∫ y in Aᶜ, ‖harmonicKernel d L x y‖ ^ 2 ∂normSurface d ∂normSurface d
      ≤ ∫ _ in A, (dimPoly d L : ℝ) ∂normSurface d := by
        refine integral_mono_of_nonneg
          (.of_forall fun x ↦ integral_nonneg fun y ↦ sq_nonneg _) (integrable_const _) ?_
        refine .of_forall fun x ↦ (htot x) ▸ setIntegral_le_integral ?_
          (.of_forall fun y ↦ sq_nonneg _)
        exact (hc.comp (Continuous.prodMk_right x)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    _ = dimPoly d L * (normSurface d).real A := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

/-! ### The radial integrals -/

/-- `I(ρ) = ∫_ρ^π P_L(cos ϑ)² sin^{d-1} ϑ dϑ`. -/
private noncomputable def radialTail (d L : ℕ) (ρ : ℝ) : ℝ :=
  ∫ t in ρ..Real.pi, (jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1)

private theorem continuous_radialIntegrand (d L : ℕ) :
    Continuous fun t ↦ (jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1) :=
  (((jacobiPoly d L).continuous.comp Real.continuous_cos).pow 2).mul
    (Real.continuous_sin.pow _)

private theorem continuous_radialTail (d L : ℕ) : Continuous (radialTail d L) := by
  have h : radialTail d L = fun ρ ↦ -∫ t in Real.pi..ρ,
      (jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1) :=
    funext fun ρ ↦ intervalIntegral.integral_symm _ _
  rw [h]
  exact (intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_radialIntegrand d L).intervalIntegrable a b) _).neg

private theorem radialIntegrand_nonneg (d L : ℕ) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    0 ≤ (jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1) :=
  mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sin_nonneg_of_mem_Icc ht) _)

private theorem radialTail_nonneg (d L : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (hπ : ρ ≤ Real.pi) :
    0 ≤ radialTail d L ρ :=
  intervalIntegral.integral_nonneg hπ fun _ ht ↦
    radialIntegrand_nonneg d L ⟨h0.trans ht.1, ht.2⟩

/-- `∫_{d(x,y) ≥ ρ} |K_L(x, y)|² dμ(y) = (π_L / P_L(1))² κ I(ρ)`. -/
private theorem setIntegral_far (hd : 1 ≤ d) (L : ℕ) (x : Sph d) {ρ : ℝ} (h0 : 0 < ρ)
    (hπ : ρ ≤ Real.pi) :
    ∫ y in {y | ρ ≤ geoDist x y}, ‖harmonicKernel d L x y‖ ^ 2 ∂normSurface d =
      ((dimPoly d L : ℝ) / (jacobiPoly d L).eval 1) ^ 2 *
        (sphereArea (d - 1) / sphereArea d) * radialTail d L ρ := by
  set f : ℝ → ℝ := (Ici ρ).indicator fun t ↦ (jacobiPoly d L).eval (Real.cos t) ^ 2 with hf
  have hfm : Measurable f := (((jacobiPoly d L).continuous.comp
    Real.continuous_cos).pow 2).measurable.indicator measurableSet_Ici
  have hS : MeasurableSet {y : Sph d | ρ ≤ geoDist x y} :=
    measurableSet_le measurable_const (continuous_geoDist x).measurable
  have e : ∀ y, {y : Sph d | ρ ≤ geoDist x y}.indicator
      (fun y ↦ ‖harmonicKernel d L x y‖ ^ 2) y =
      ((dimPoly d L : ℝ) / (jacobiPoly d L).eval 1) ^ 2 * f (geoDist x y) := fun y ↦ by
    by_cases h : ρ ≤ geoDist x y
    · have hcos : Real.cos (geoDist x y) = sphInner x y := cos_geoDist x y
      rw [indicator_of_mem (show y ∈ {y : Sph d | ρ ≤ geoDist x y} from h), hf,
        indicator_of_mem (show geoDist x y ∈ Ici ρ from h), norm_sq_harmonicKernel, hcos]
    · rw [indicator_of_notMem (show y ∉ {y : Sph d | ρ ≤ geoDist x y} from h), hf,
        indicator_of_notMem (show geoDist x y ∉ Ici ρ from h), mul_zero]
  have e2 : ∫ t in Ioo 0 Real.pi, f t * Real.sin t ^ (d - 1) = radialTail d L ρ := by
    have : (fun t ↦ f t * Real.sin t ^ (d - 1)) = (Ici ρ).indicator
        fun t ↦ (jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1) := by
      funext t
      by_cases ht : t ∈ Ici ρ <;> simp [hf, ht]
    have hset : Ioo 0 Real.pi ∩ Ici ρ = Ico ρ Real.pi := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h0.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [this, setIntegral_indicator measurableSet_Ici, hset, radialTail,
      intervalIntegral.integral_of_le hπ, integral_Ico_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
  rw [← integral_indicator hS]
  simp_rw [e]
  rw [integral_const_mul, integral_geoDist hd x hfm, e2, mul_assoc]

/-- `Var(n_A) ≤ A_{d,L}² ∫_0^θ I(θ - η) sin^{d-1} η dη`, `A_{d,L} = κ π_L / P_L(1)`. -/
private theorem variance_cap_le_radial (hd : 1 ≤ d) (L : ℕ) (z : Sph d) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ ≤ Real.pi) :
    variance (countIn (cap z θ)) (harmonicEnsemble d L) ≤
      (sphereArea (d - 1) / sphereArea d *
        ((dimPoly d L : ℝ) / (jacobiPoly d L).eval 1)) ^ 2 *
        ∫ η in (0 : ℝ)..θ, radialTail d L (θ - η) * Real.sin η ^ (d - 1) := by
  set B : ℝ := (dimPoly d L : ℝ) / (jacobiPoly d L).eval 1
  set κ : ℝ := sphereArea (d - 1) / sphereArea d with hκ
  have : NeZero d := ⟨by omega⟩
  have hA : MeasurableSet (cap z θ) := (isOpen_cap z θ).measurableSet
  set g : ℝ → ℝ := (Iio θ).indicator fun η ↦ B ^ 2 * κ * radialTail d L (θ - η) with hg
  have hgm : Measurable g := (continuous_const.mul ((continuous_radialTail d L).comp
    (continuous_const.sub continuous_id))).measurable.indicator measurableSet_Iio
  have hgz : (fun x ↦ g (geoDist z x)) = (cap z θ).indicator
      fun x ↦ B ^ 2 * κ * radialTail d L (θ - geoDist z x) := rfl
  have hgint : Integrable (fun x ↦ g (geoDist z x)) (normSurface d) := by
    rw [hgz]
    refine Integrable.indicator (Continuous.integrable_of_hasCompactSupport ?_
      (.of_compactSpace _)) hA
    exact continuous_const.mul ((continuous_radialTail d L).comp
      (continuous_const.sub (continuous_geoDist z)))
  have e2 : ∫ t in Ioo 0 Real.pi, g t * Real.sin t ^ (d - 1) =
      B ^ 2 * κ * ∫ η in (0 : ℝ)..θ, radialTail d L (θ - η) * Real.sin η ^ (d - 1) := by
    have : (fun t ↦ g t * Real.sin t ^ (d - 1)) = (Iio θ).indicator
        fun η ↦ B ^ 2 * κ * (radialTail d L (θ - η) * Real.sin η ^ (d - 1)) := by
      funext t
      by_cases ht : t ∈ Iio θ <;> simp [hg, ht, mul_assoc]
    have hset : Ioo 0 Real.pi ∩ Iio θ = Ioo 0 θ := by
      rw [Ioo_inter_Iio, min_eq_right hπ]
    rw [this, setIntegral_indicator measurableSet_Iio, hset, integral_const_mul,
      intervalIntegral.integral_of_le h0.le, integral_Ioc_eq_integral_Ioo]
  calc variance (countIn (cap z θ)) (harmonicEnsemble d L)
      = ∫ x in cap z θ, ∫ y in (cap z θ)ᶜ, ‖harmonicKernel d L x y‖ ^ 2
          ∂normSurface d ∂normSurface d := variance_cap_eq hd L hA
    _ ≤ ∫ x, g (geoDist z x) ∂normSurface d := by
        rw [← integral_indicator hA]
        refine integral_mono_of_nonneg (.of_forall fun x ↦ indicator_nonneg
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) _) hgint (.of_forall fun x ↦ ?_)
        rw [hgz]
        refine indicator_le_indicator' fun hx ↦ ?_
        have hx' : geoDist z x < θ := hx
        have hρ : 0 < θ - geoDist z x := sub_pos.2 hx'
        have hρπ : θ - geoDist z x ≤ Real.pi := by linarith [geoDist_nonneg z x]
        rw [← setIntegral_far hd L x hρ hρπ]
        refine setIntegral_mono_set ?_ (.of_forall fun y ↦ sq_nonneg _)
          (.of_forall fun y (hy : y ∈ (cap z θ)ᶜ) ↦ ?_)
        · refine (Continuous.integrable_of_hasCompactSupport ?_
            (.of_compactSpace _)).integrableOn
          exact ((continuous_harmonicKernel d L).comp (Continuous.prodMk_right x)).norm.pow 2
        have hy' : θ ≤ geoDist z y := not_lt.1 hy
        have := geoDist_triangle z x y
        simp only [mem_ofPred_eq]
        linarith
    _ = _ := by
        rw [integral_geoDist hd z hgm, e2, ← hκ]
        ring

/-! ### Estimates of the radial integrals -/

/-- `sin^{d-1} ϑ P_L(cos ϑ)² = 2^{d-1} u(ϑ)² / sin²(ϑ/2)`. -/
private theorem radialIntegrand_eq (hd : 1 ≤ d) (L : ℕ) {t : ℝ} (h0 : 0 < t)
    (hπ : t ≤ Real.pi) :
    (jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1) =
      2 ^ (d - 1) * (jacobiU d L t ^ 2 / Real.sin (t / 2) ^ 2) := by
  have hs : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos (t / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have e : ∀ x : ℝ, 0 ≤ x → ∀ k : ℕ, (x ^ ((k : ℝ) / 2)) ^ 2 = x ^ k := fun x hx k ↦ by
    rw [← Real.rpow_mul_natCast hx, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_natCast]
  have e1 : ((d : ℝ) + 1) / 2 = ((d + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
  have e2 : ((d : ℝ) - 1) / 2 = ((d - 1 : ℕ) : ℝ) / 2 := by rw [Nat.cast_sub hd, Nat.cast_one]
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hpow : Real.sin (t / 2) ^ (d + 1) = Real.sin (t / 2) ^ (d - 1) * Real.sin (t / 2) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [jacobiU, mul_pow, mul_pow, e1, e2, e _ hs.le, e _ hc, hsin, mul_pow, mul_pow, hpow]
  have := hs.ne'
  field_simp

private theorem radialTail_eq_integral_jacobiU (hd : 1 ≤ d) (L : ℕ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ Real.pi) :
    ∫ t in a..b, (jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1) =
      2 ^ (d - 1) * ∫ t in a..b, jacobiU d L t ^ 2 / Real.sin (t / 2) ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  exact radialIntegrand_eq hd L (ha.trans_le ht.1) (ht.2.trans hb)

/-- The part of `I` next to `π`: `∫ u² / sin²(ϑ/2) ≤ C / L²`. -/
private theorem integral_end_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
    ∀ a : ℝ, Real.pi - 1 / L ≤ a → a ≤ Real.pi →
      ∫ t in a..Real.pi, jacobiU d L t ^ 2 / Real.sin (t / 2) ^ 2 ≤ C / (L : ℝ) ^ 2 := by
  obtain ⟨C, hC, hu⟩ := abs_jacobiU_le hd
  refine ⟨2 * C ^ 2, by positivity, fun L hL a ha haπ ↦ ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hinv : 1 / (L : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL'
  have hpi := Real.pi_gt_three
  have hbound : ∀ t ∈ uIoc a Real.pi,
      ‖jacobiU d L t ^ 2 / Real.sin (t / 2) ^ 2‖ ≤ 2 * C ^ 2 / L := by
    intro t ht
    rw [uIoc_of_le haπ] at ht
    have ht1 : Real.pi / 2 ≤ t := by linarith [ht.1]
    have hs : 1 / 2 ≤ Real.sin (t / 2) ^ 2 := by
      have hc : Real.cos t ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le ht1 (by linarith [ht.2])
      have := Real.sin_sq_eq_half_sub (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      linarith
    have hu2 : jacobiU d L t ^ 2 ≤ C ^ 2 / L := by
      have h := hu L (by omega) t ⟨by linarith, ht.2⟩
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs, div_pow, Real.sq_sqrt hL0.le] at this
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    have h2 : 0 ≤ 2 * C ^ 2 / L := by positivity
    have := mul_le_mul_of_nonneg_left hs h2
    have e : 2 * C ^ 2 / L * (1 / 2) = C ^ 2 / L := by ring
    linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  refine (le_abs_self _).trans (h.trans ?_)
  rw [abs_of_nonneg (sub_nonneg.2 haπ)]
  calc 2 * C ^ 2 / L * (Real.pi - a) ≤ 2 * C ^ 2 / L * (1 / L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * C ^ 2 / (L : ℝ) ^ 2 := by ring

/-- `cot (ρ/2) ≤ 2/ρ`. -/
private theorem cot_half_le {ρ : ℝ} (h0 : 0 < ρ) (hπ : ρ ≤ Real.pi) :
    Real.cos (ρ / 2) / Real.sin (ρ / 2) ≤ 2 / ρ := by
  have hs : 0 < Real.sin (ρ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [div_le_div_iff₀ hs h0]
  rcases eq_or_lt_of_le hπ with h | h
  · rw [h, Real.cos_pi_div_two, zero_mul]
    rw [h] at hs
    linarith
  · have hc : 0 < Real.cos (ρ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have ht := Real.le_tan (x := ρ / 2) (by linarith) (by linarith)
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    linarith

/-- `G(ρ) = 2/(πLρ) + C (1/(Lρ)² + log L/(L²ρ) + 1/L²)`, the bound of `2^{1-d} I(ρ)`. -/
private noncomputable def tailBound (C : ℝ) (L : ℕ) (ρ : ℝ) : ℝ :=
  2 / (Real.pi * L) * ρ⁻¹ + C * (1 / (L : ℝ) ^ 2 * (ρ ^ 2)⁻¹ +
    Real.log L / (L : ℝ) ^ 2 * ρ⁻¹ + 1 / (L : ℝ) ^ 2)

private theorem radialTail_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
    ∀ ρ ∈ Icc (1 / (L : ℝ)) Real.pi, radialTail d L ρ ≤ 2 ^ (d - 1) * tailBound C L ρ := by
  obtain ⟨C₁, hC₁, hF⟩ := integral_jacobiU_sq_div_sin_sq_le hd
  obtain ⟨C₂, hC₂, hE⟩ := integral_end_le hd
  refine ⟨C₁ + C₂, by positivity, fun L hL ρ hρ ↦ ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hρ0 : 0 < ρ := (one_div_pos.2 hL0).trans_le hρ.1
  have : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hinv : 1 / (L : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL'
  have hpi := Real.pi_gt_three
  have hcot2 : 1 / (Real.pi * L) * (Real.cos (ρ / 2) / Real.sin (ρ / 2)) ≤
      2 / (Real.pi * L) * ρ⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (cot_half_le hρ0 hρ.2) (by positivity)).trans_eq ?_
    ring
  rw [radialTail, radialTail_eq_integral_jacobiU hd L hρ0 hρ.2 le_rfl]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hX : 0 ≤ 1 / (L : ℝ) ^ 2 * (ρ ^ 2)⁻¹ + Real.log L / (L : ℝ) ^ 2 * ρ⁻¹ := by positivity
  have hY : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 2 := by positivity
  have eX : 1 / (L * ρ) ^ 2 + Real.log L / ((L : ℝ) ^ 2 * ρ) =
      1 / (L : ℝ) ^ 2 * (ρ ^ 2)⁻¹ + Real.log L / (L : ℝ) ^ 2 * ρ⁻¹ := by ring
  unfold tailBound
  by_cases h : ρ ≤ Real.pi - 1 / L
  · have hint : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ Real.pi → IntervalIntegrable
        (fun t ↦ jacobiU d L t ^ 2 / Real.sin (t / 2) ^ 2) volume a b := by
      intro a b ha hab hb
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      have hu : Continuous (jacobiU d L) := by
        unfold jacobiU
        have hp := (jacobiPoly d L).continuous.comp Real.continuous_cos
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
        exact ((((Real.continuous_sin.comp (continuous_id.div_const 2)).rpow_const
          fun _ ↦ .inr (by positivity)).mul
          ((Real.continuous_cos.comp (continuous_id.div_const 2)).rpow_const
          fun _ ↦ .inr (by linarith))).mul hp)
      refine (hu.pow 2).continuousOn.div (by fun_prop) fun t ht ↦ pow_ne_zero 2 ?_
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos])).ne'
    have hm : 0 < Real.pi - 1 / (L : ℝ) := by linarith
    have hmπ : Real.pi - 1 / (L : ℝ) ≤ Real.pi := by
      have : (0 : ℝ) ≤ 1 / L := by positivity
      linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ _ hρ0 h hmπ)
      (hint _ _ hm hmπ le_rfl)]
    have h1 := hF L hL ρ ⟨hρ.1, h⟩
    have h2 := hE L hL _ le_rfl hmπ
    rw [eX] at h1
    have e2 : C₂ / (L : ℝ) ^ 2 = C₂ * (1 / (L : ℝ) ^ 2) := by ring
    have := mul_nonneg hC₂.le hX
    have := mul_nonneg hC₁.le hY
    linarith
  · have h2 := hE L hL ρ (le_of_lt (not_le.1 h)) hρ.2
    have e2 : C₂ / (L : ℝ) ^ 2 = C₂ * (1 / (L : ℝ) ^ 2) := by ring
    have : 0 ≤ 2 / (Real.pi * L) * ρ⁻¹ := by positivity
    have := mul_nonneg hC₂.le hX
    have := mul_nonneg hC₁.le hX
    have := mul_nonneg hC₁.le hY
    linarith

/-- `∫_{1/L}^θ G ≤ (2/(πL)) log (Lθ) + C'/L`. -/
private theorem integral_tailBound_le {C : ℝ} (hC : 0 ≤ C) : ∃ C' : ℝ, 0 < C' ∧ ∀ L : ℕ, 2 ≤ L →
    ∀ θ ∈ Icc (1 / (L : ℝ)) Real.pi,
      IntervalIntegrable (tailBound C L) volume (1 / L) θ ∧
      ∫ ρ in (1 / (L : ℝ))..θ, tailBound C L ρ ≤
        2 / (Real.pi * L) * Real.log (L * θ) + C' / L := by
  have hpi := Real.pi_gt_three
  have hlogπ : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith)
  refine ⟨C * (1 + (4 + Real.log Real.pi) + Real.pi) + 1, by positivity, fun L hL θ hθ ↦ ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have ha : (0 : ℝ) < 1 / L := one_div_pos.2 hL0
  have hθ0 : 0 < θ := ha.trans_le hθ.1
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have h0 : (0 : ℝ) ∉ uIcc (1 / (L : ℝ)) θ := by
    rw [uIcc_of_le hθ.1]
    exact fun h ↦ absurd h.1 (not_le.2 ha)
  have hi1 : IntervalIntegrable (fun ρ : ℝ ↦ ρ⁻¹) volume (1 / L) θ :=
    intervalIntegral.intervalIntegrable_inv (fun x hx h ↦ h0 (h ▸ hx)) continuousOn_id
  have hi2 : IntervalIntegrable (fun ρ : ℝ ↦ (ρ ^ 2)⁻¹) volume (1 / L) θ :=
    intervalIntegral.intervalIntegrable_inv (fun x hx h ↦ h0 (pow_eq_zero_iff two_ne_zero
      |>.1 h ▸ hx)) (continuousOn_id.pow 2)
  have hi3 : IntervalIntegrable (fun _ : ℝ ↦ 1 / (L : ℝ) ^ 2) volume (1 / L) θ :=
    intervalIntegrable_const
  have hsum := ((hi2.const_mul (1 / (L : ℝ) ^ 2)).add
    (hi1.const_mul (Real.log L / (L : ℝ) ^ 2))).add hi3
  have h1 := (hi1.const_mul (2 / (Real.pi * L))).add (hsum.const_mul C)
  refine ⟨h1, ?_⟩
  have hinv : ∫ ρ in (1 / (L : ℝ))..θ, ρ⁻¹ = Real.log (L * θ) := by
    rw [integral_inv_of_pos ha hθ0, div_div_eq_mul_div, div_one, mul_comm]
  have hinv2 : ∫ ρ in (1 / (L : ℝ))..θ, (ρ ^ 2)⁻¹ = L - θ⁻¹ := by
    have h := integral_zpow (a := 1 / (L : ℝ)) (b := θ) (n := -2)
      (.inr ⟨by decide, h0⟩)
    simp only [zpow_neg, zpow_ofNat] at h
    rw [h]
    norm_num [zpow_neg_one]
    ring
  have hlogle : Real.log (L * θ) ≤ Real.log Real.pi + Real.log L := by
    rw [← Real.log_mul Real.pi_pos.ne' hL0.ne', mul_comm Real.pi]
    exact Real.log_le_log (mul_pos hL0 hθ0) (mul_le_mul_of_nonneg_left hθ.2 hL0.le)
  have hsq : Real.log L * Real.log L ≤ 4 * L := by
    have h : Real.log L ≤ 2 * √L := by
      have h := Real.log_le_self (Real.sqrt_nonneg (L : ℝ))
      rw [Real.log_sqrt hL0.le] at h
      linarith
    have := mul_le_mul h h hlog (by positivity)
    nlinarith [Real.mul_self_sqrt hL0.le]
  have hlogL : Real.log L ≤ L := Real.log_le_self hL0.le
  have e1 : 1 / (L : ℝ) ^ 2 * (L - θ⁻¹) ≤ 1 / L := by
    have : (0 : ℝ) ≤ θ⁻¹ := by positivity
    calc 1 / (L : ℝ) ^ 2 * (L - θ⁻¹) ≤ 1 / (L : ℝ) ^ 2 * L :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / L := by field_simp
  have e2 : Real.log L / (L : ℝ) ^ 2 * Real.log (L * θ) ≤ (4 + Real.log Real.pi) / L := by
    have h3 : Real.log L * Real.log (L * θ) ≤ (4 + Real.log Real.pi) * L := by
      refine (mul_le_mul_of_nonneg_left hlogle hlog).trans ?_
      have := mul_le_mul_of_nonneg_left hlogL hlogπ
      linarith
    calc Real.log L / (L : ℝ) ^ 2 * Real.log (L * θ)
        = Real.log L * Real.log (L * θ) / (L : ℝ) ^ 2 := by ring
      _ ≤ (4 + Real.log Real.pi) * L / (L : ℝ) ^ 2 := by gcongr
      _ = (4 + Real.log Real.pi) / L := by field_simp
  have e3 : (θ - 1 / L) * (1 / (L : ℝ) ^ 2) ≤ Real.pi / L := by
    have h4 : 1 / (L : ℝ) ^ 2 ≤ 1 / L :=
      one_div_le_one_div_of_le hL0 (by nlinarith)
    calc (θ - 1 / L) * (1 / (L : ℝ) ^ 2) ≤ Real.pi * (1 / L) :=
          mul_le_mul (by linarith [hθ.2]) h4 (by positivity) Real.pi_pos.le
      _ = Real.pi / L := by ring
  unfold tailBound
  rw [intervalIntegral.integral_add (hi1.const_mul _) (hsum.const_mul C),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi2.const_mul _).add (hi1.const_mul _)) hi3,
    intervalIntegral.integral_add (hi2.const_mul _) (hi1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, hinv, hinv2]
  have h5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 e2) e3) hC
  have e4 : C * (1 / L + (4 + Real.log Real.pi) / L + Real.pi / L) =
      C * (1 + (4 + Real.log Real.pi) + Real.pi) / L := by ring
  have e5 : (C * (1 + (4 + Real.log Real.pi) + Real.pi) + 1) / (L : ℝ) =
      C * (1 + (4 + Real.log Real.pi) + Real.pi) / L + 1 / L := by ring
  have : (0 : ℝ) ≤ 1 / L := by positivity
  linarith

/-- `I(ρ) ≤ K₀` for `0 ≤ ρ ≤ 1/L`. -/
private theorem radialTail_le_const (hd : 1 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, 2 ≤ L →
    ∀ ρ ∈ Icc 0 (1 / (L : ℝ)), radialTail d L ρ ≤ K := by
  obtain ⟨C, hC, hT⟩ := radialTail_le hd
  obtain ⟨C₁, hC₁, hP⟩ := abs_eval_jacobiPoly_le hd
  refine ⟨C₁ ^ 2 + 2 ^ (d - 1) * (1 + 3 * C), by positivity, fun L hL ρ hρ ↦ ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have ha : (0 : ℝ) < 1 / L := one_div_pos.2 hL0
  have hinv : 1 / (L : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL'
  have hpi := Real.pi_gt_three
  have haπ : 1 / (L : ℝ) ≤ Real.pi := by linarith
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t ↦
      (jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1)) volume a b :=
    fun a b ↦ (continuous_radialIntegrand d L).intervalIntegrable a b
  have h0 : radialTail d L ρ ≤ radialTail d L 0 := by
    have h := intervalIntegral.integral_add_adjacent_intervals (hint 0 ρ) (hint ρ Real.pi)
    have : 0 ≤ ∫ t in (0 : ℝ)..ρ,
        (jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1) :=
      intervalIntegral.integral_nonneg hρ.1 fun t ht ↦
        radialIntegrand_nonneg d L ⟨ht.1, ht.2.trans (hρ.2.trans haπ)⟩
    unfold radialTail
    linarith
  have hsplit : radialTail d L 0 = (∫ t in (0 : ℝ)..1 / L,
      (jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1)) + radialTail d L (1 / L) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hfirst : ∫ t in (0 : ℝ)..1 / L,
      (jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1) ≤ C₁ ^ 2 := by
    have hb : ∀ t ∈ uIoc (0 : ℝ) (1 / L),
        ‖(jacobiPoly d L).eval (Real.cos t) ^ 2 * Real.sin t ^ (d - 1)‖ ≤ C₁ ^ 2 * L := by
      intro t ht
      rw [uIoc_of_le ha.le] at ht
      have htπ : t ≤ Real.pi := ht.2.trans haπ
      rw [Real.norm_of_nonneg (radialIntegrand_nonneg d L ⟨ht.1.le, htπ⟩)]
      have h1 : (jacobiPoly d L).eval (Real.cos t) ^ 2 ≤ C₁ ^ 2 * (L : ℝ) ^ d := by
        have h := hP L (by omega) (Real.cos t) (Real.cos_mem_Icc t)
        have := pow_le_pow_left₀ (abs_nonneg _) h 2
        rwa [sq_abs, mul_pow, ← Real.rpow_mul_natCast hL0.le, Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast] at this
      have h2 : Real.sin t ^ (d - 1) ≤ (1 / (L : ℝ)) ^ (d - 1) :=
        pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le htπ)
          ((Real.sin_le ht.1.le).trans ht.2) _
      refine (mul_le_mul h1 h2 (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le htπ) _)
        (by positivity)).trans_eq ?_
      have hpow : (L : ℝ) ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
      rw [hpow, one_div, inv_pow]
      field_simp
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    refine (le_abs_self _).trans (h.trans_eq ?_)
    rw [sub_zero, abs_of_nonneg ha.le]
    field_simp
  have hsecond : radialTail d L (1 / L) ≤ 2 ^ (d - 1) * (1 + 3 * C) := by
    refine (hT L hL _ ⟨le_rfl, haπ⟩).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have e : tailBound C L (1 / L) =
        2 / Real.pi + C * (1 + Real.log L / L + 1 / (L : ℝ) ^ 2) := by
      unfold tailBound
      field_simp
    have h1 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith)
    have h2 : Real.log L / L ≤ 1 := (div_le_one hL0).2 (Real.log_le_self hL0.le)
    have h3 : 1 / (L : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    have h4 := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (le_refl (1 : ℝ)) h2) h3) hC.le
    rw [e]
    linarith
  linarith

/-- `∫_0^θ I(θ - η) sin^{d-1} η dη ≤ 2^d θ^{d-1} (log (Lθ) / (πL) + C / L)`. -/
private theorem integral_radialTail_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
    ∀ θ ∈ Icc (1 / (L : ℝ)) Real.pi,
      ∫ η in (0 : ℝ)..θ, radialTail d L (θ - η) * Real.sin η ^ (d - 1) ≤
        θ ^ (d - 1) * (2 ^ d * Real.log (L * θ) / (Real.pi * L) + C / L) := by
  obtain ⟨C₀, hC₀, hT⟩ := radialTail_le hd
  obtain ⟨C₁, hC₁, hI⟩ := integral_tailBound_le hC₀.le
  obtain ⟨K, hK, hS⟩ := radialTail_le_const hd
  refine ⟨K + 2 ^ (d - 1) * C₁, by positivity, fun L hL θ hθ ↦ ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have ha : (0 : ℝ) < 1 / L := one_div_pos.2 hL0
  have hθ0 : 0 < θ := ha.trans_le hθ.1
  have hc := continuous_radialTail d L
  have h1 : ∫ η in (0 : ℝ)..θ, radialTail d L (θ - η) * Real.sin η ^ (d - 1) ≤
      θ ^ (d - 1) * ∫ ρ in (0 : ℝ)..θ, radialTail d L ρ := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := θ) (radialTail d L) θ
    rw [sub_self, sub_zero] at h
    rw [← h, ← intervalIntegral.integral_const_mul]
    have hc' : Continuous fun η ↦ radialTail d L (θ - η) :=
      hc.comp (continuous_const.sub continuous_id)
    refine intervalIntegral.integral_mono_on hθ0.le
      ((hc'.mul (Real.continuous_sin.pow _)).intervalIntegrable _ _)
      ((continuous_const.mul hc').intervalIntegrable _ _) fun η hη ↦ ?_
    rw [mul_comm (θ ^ (d - 1))]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) ?_
    · exact Real.sin_nonneg_of_nonneg_of_le_pi hη.1 (hη.2.trans hθ.2)
    · exact (Real.sin_le hη.1).trans hη.2
    · exact radialTail_nonneg d L (by linarith [hη.2]) (by linarith [hη.1, hθ.2])
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h2 : ∫ ρ in (0 : ℝ)..1 / L, radialTail d L ρ ≤ K / L := by
    refine (intervalIntegral.integral_mono_on ha.le (hc.intervalIntegrable _ _)
      intervalIntegrable_const (hS L hL)).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  obtain ⟨hint, hle⟩ := hI L hL θ hθ
  have h3 : ∫ ρ in (1 / (L : ℝ))..θ, radialTail d L ρ ≤
      2 ^ (d - 1) * (2 / (Real.pi * L) * Real.log (L * θ) + C₁ / L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (by positivity))
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hθ.1 (hc.intervalIntegrable _ _)
      (hint.const_mul _) fun ρ hρ ↦ hT L hL ρ ⟨hρ.1, hρ.2.trans hθ.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / L))
    (hc.intervalIntegrable _ θ)]
  have e : (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have e' : 2 ^ d * Real.log (L * θ) / (Real.pi * L) + (K + 2 ^ (d - 1) * C₁) / L =
      K / L + 2 ^ (d - 1) * (2 / (Real.pi * L) * Real.log (L * θ) + C₁ / L) := by
    rw [e]
    ring
  rw [e']
  exact add_le_add h2 h3

/-- `A_{d,L}² ≤ (2^{2-2d} / Γ(d/2)²) L^d (1 + C/L)`. -/
private theorem sq_const_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    (sphereArea (d - 1) / sphereArea d * ((dimPoly d L : ℝ) / (jacobiPoly d L).eval 1)) ^ 2 ≤
      (L : ℝ) ^ d / ((2 ^ (d - 1)) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2) * (1 + C / L) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set r : ℕ → ℝ := fun L ↦ Real.Gamma (L + d) / Real.Gamma (L + (d : ℝ) / 2) /
    (L : ℝ) ^ ((d : ℝ) - (d : ℝ) / 2)
  have hO : (fun L : ℕ ↦ r L - 1) =O[atTop] fun L : ℕ ↦ (L : ℝ)⁻¹ :=
    (isBigO_Gamma_div_sub (d : ℝ) ((d : ℝ) / 2)).comp_tendsto tendsto_natCast_atTop_atTop
  have hO1 : (fun L : ℕ ↦ (L : ℝ) * (r L - 1)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine ((Asymptotics.isBigO_refl (fun L : ℕ ↦ (L : ℝ)) atTop).mul hO).trans ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have : (L : ℝ) ≠ 0 := by positivity
    rw [mul_inv_cancel₀ this, one_mul]
  obtain ⟨C, hC, h⟩ := Asymptotics.bound_of_isBigO_nat_atTop hO1
  refine ⟨2 * C + C ^ 2, by positivity, fun L hL ↦ ?_⟩
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hb : (L : ℝ) * |r L - 1| ≤ C := by
    have := h (x := L) one_ne_zero
    rwa [norm_one, mul_one, norm_mul, Real.norm_of_nonneg hL0.le, Real.norm_eq_abs] at this
  have hr0 : 0 ≤ r L :=
    div_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.Gamma_pos_of_pos (by linarith)).le) (Real.rpow_nonneg hL0.le _)
  have hr1 : r L ≤ 1 + C / L := by
    have h1 : |r L - 1| ≤ C / L := (le_div_iff₀' hL0).2 hb
    have := (le_abs_self _).trans h1
    linarith
  have hr2 : r L ^ 2 ≤ 1 + (2 * C + C ^ 2) / L := by
    refine (pow_le_pow_left₀ hr0 hr1 2).trans ?_
    have h1 : C ^ 2 / (L : ℝ) ^ 2 ≤ C ^ 2 / L :=
      div_le_div_of_nonneg_left (sq_nonneg _) hL0 (by nlinarith)
    have e : (1 + C / (L : ℝ)) ^ 2 = 1 + 2 * C / L + C ^ 2 / (L : ℝ) ^ 2 := by ring
    have e' : (2 * C + C ^ 2) / (L : ℝ) = 2 * C / L + C ^ 2 / L := by ring
    linarith
  have hrpow : ((L : ℝ) ^ ((d : ℝ) - (d : ℝ) / 2)) ^ 2 = (L : ℝ) ^ d := by
    rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hG : Real.Gamma (L + d) / Real.Gamma (L + (d : ℝ) / 2) =
      r L * (L : ℝ) ^ ((d : ℝ) - (d : ℝ) / 2) :=
    (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL0 _).ne').symm
  have eA : sphereArea (d - 1) / sphereArea d * ((dimPoly d L : ℝ) / (jacobiPoly d L).eval 1) =
      Real.Gamma (L + d) / Real.Gamma (L + (d : ℝ) / 2) /
        (2 ^ (d - 1) * Real.Gamma ((d : ℝ) / 2)) := by
    rw [sphereArea_div_mul_dimPoly_div hd, div_div, mul_comm (Real.Gamma (L + (d : ℝ) / 2))]
  rw [eA, hG, div_pow, mul_pow, mul_pow, hrpow]
  calc r L ^ 2 * (L : ℝ) ^ d / ((2 ^ (d - 1)) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2)
      = (L : ℝ) ^ d / ((2 ^ (d - 1)) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2) * r L ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr2 (by positivity)

/-- Proposition 2 for `L ≥ 2`. -/
private theorem variance_cap_le_of_two_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L → ∀ z : Sph d, ∀ θ ∈ Icc (1 / (L : ℝ)) Real.pi,
      variance (countIn (cap z θ)) (harmonicEnsemble d L) ≤
        constVar d * (L * θ) ^ (d - 1) * Real.log (L * θ) + C * (L * θ) ^ (d - 1) := by
  obtain ⟨C₁, hC₁, hA⟩ := sq_const_le hd
  obtain ⟨C₂, hC₂, hI⟩ := integral_radialTail_le hd
  set D : ℝ := (2 ^ (d - 1)) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2 with hD
  have : 0 < Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                              positivity)
  have hD0 : 0 < D := by positivity
  have hcv : constVar d = 2 ^ d / (Real.pi * D) := by
    have e : (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [constVar, hD, e]
    field_simp
    ring
  have hcv0 : 0 ≤ constVar d := by rw [hcv]; positivity
  refine ⟨constVar d * C₁ * Real.pi + (1 + C₁) * C₂ / D, by positivity,
    fun L hL z θ hθ ↦ ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hθ0 : 0 < θ := (one_div_pos.2 hL0).trans_le hθ.1
  have hLθ : 1 ≤ L * θ := (div_le_iff₀' hL0).1 hθ.1
  have hlog : 0 ≤ Real.log (L * θ) := Real.log_nonneg hLθ
  have hlogle : Real.log (L * θ) ≤ Real.pi * L := by
    refine (Real.log_le_self (by positivity)).trans ?_
    rw [mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_left hθ.2 hL0.le
  have h1 := variance_cap_le_radial hd L z hθ0 hθ.2
  have h2 := hI L hL θ hθ
  have h3 := hA L (by omega)
  have hJ0 : 0 ≤ ∫ η in (0 : ℝ)..θ, radialTail d L (θ - η) * Real.sin η ^ (d - 1) :=
    intervalIntegral.integral_nonneg hθ0.le fun η hη ↦
      mul_nonneg (radialTail_nonneg d L (by linarith [hη.2]) (by linarith [hη.1, hθ.2]))
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hη.1 (hη.2.trans hθ.2)) _)
  refine h1.trans ((mul_le_mul h3 h2 hJ0 (by positivity)).trans ?_)
  have hpow : (L : ℝ) ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have e : (L : ℝ) ^ d / D * (1 + C₁ / L) *
      (θ ^ (d - 1) * (2 ^ d * Real.log (L * θ) / (Real.pi * L) + C₂ / L)) =
      (L * θ) ^ (d - 1) * ((1 + C₁ / L) * (constVar d * Real.log (L * θ) + C₂ / D)) := by
    rw [hpow, mul_pow, hcv]
    field_simp
  rw [e]
  have h4 : (1 + C₁ / L) * (constVar d * Real.log (L * θ) + C₂ / D) ≤
      constVar d * Real.log (L * θ) + (constVar d * C₁ * Real.pi + (1 + C₁) * C₂ / D) := by
    have h5 : C₁ / L * (constVar d * Real.log (L * θ)) ≤ constVar d * C₁ * Real.pi := by
      calc C₁ / L * (constVar d * Real.log (L * θ))
          ≤ C₁ / L * (constVar d * (Real.pi * L)) := by gcongr
        _ = constVar d * C₁ * Real.pi := by field_simp
    have h6 : C₁ / L * (C₂ / D) ≤ C₁ * (C₂ / D) :=
      mul_le_mul_of_nonneg_right (div_le_self hC₁.le (by linarith)) (by positivity)
    have e1 : (1 + C₁) * C₂ / D = C₂ / D + C₁ * (C₂ / D) := by ring
    have : (1 + C₁ / L) * (constVar d * Real.log (L * θ) + C₂ / D) =
        constVar d * Real.log (L * θ) + C₂ / D + C₁ / L * (constVar d * Real.log (L * θ)) +
          C₁ / L * (C₂ / D) := by ring
    linarith
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  ring

/-- **Proposition 2**, uniformly in the radius `θ ∈ [1/L, π]`:
`Var(n_A) ≤ c_d (Lθ)^{d-1} log(Lθ) + C (Lθ)^{d-1}`, `c_d = 4 / (2^d π Γ(d/2)²)`. -/
theorem variance_countIn_cap_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ z : Sph d, ∀ θ ∈ Icc (1 / (L : ℝ)) Real.pi,
      variance (countIn (cap z θ)) (harmonicEnsemble d L) ≤
        constVar d * (L * θ) ^ (d - 1) * Real.log (L * θ) + C * (L * θ) ^ (d - 1) := by
  obtain ⟨C, hC, h⟩ := variance_cap_le_of_two_le hd
  have hcv : 0 ≤ constVar d := by
    unfold constVar
    positivity
  refine ⟨C + dimPoly d 1, by positivity, fun L hL z θ hθ ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLθ : 1 ≤ L * θ := (div_le_iff₀' hL0).1 hθ.1
  have hX : (1 : ℝ) ≤ (L * θ) ^ (d - 1) := one_le_pow₀ hLθ
  rcases hL.lt_or_eq with h2 | h1
  · refine (h L h2 z θ hθ).trans ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (dimPoly d 1)) (zero_le_one.trans hX)
    linarith
  subst h1
  have : NeZero d := ⟨by omega⟩
  have h3 := variance_cap_le_mul hd 1 (isOpen_cap z θ).measurableSet
  have h4 : (normSurface d).real (cap z θ) ≤ 1 := by
    have : IsProbabilityMeasure (normSurface d) := inferInstance
    exact measureReal_le_one
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (dimPoly d 1))
  have h6 := mul_le_mul_of_nonneg_left hX
    (add_nonneg hC.le (Nat.cast_nonneg (α := ℝ) (dimPoly d 1)))
  have h7 := mul_nonneg (mul_nonneg hcv (zero_le_one.trans hX)) (Real.log_nonneg hLθ)
  linarith

/-- A bound for all the caps. -/
theorem variance_countIn_cap_le_log (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
    ∀ (z : Sph d) (θ : ℝ), variance (countIn (cap z θ)) (harmonicEnsemble d L) ≤
      C * (L : ℝ) ^ (d - 1) * Real.log L := by
  obtain ⟨C₀, hC₀, h⟩ := variance_countIn_cap_le hd
  obtain ⟨c₁, C₁, -, hC₁, hdim⟩ := exists_dimPoly_bounds hd
  obtain ⟨c₂, C₂, -, hC₂, hcap⟩ := exists_normSurface_cap_bounds hd
  have hpi := Real.pi_gt_three
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogπ : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith)
  have hcv : 0 ≤ constVar d := by
    unfold constVar
    positivity
  set K₁ : ℝ := Real.pi ^ (d - 1) * (constVar d * (Real.log Real.pi / Real.log 2 + 1) +
    C₀ / Real.log 2) with hK₁
  set K₂ : ℝ := C₁ * C₂ * 2 ^ d / Real.log 2 with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂ + 1, by positivity, fun L hL z θ ↦ ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hlogL : Real.log 2 ≤ Real.log L := Real.log_le_log two_pos hL'
  have hX : (1 : ℝ) ≤ L ^ (d - 1) := one_le_pow₀ (by linarith)
  set Y : ℝ := (L : ℝ) ^ (d - 1) * Real.log L with hY
  have hY0 : 0 ≤ Y := mul_nonneg (by positivity) (hlog2.le.trans hlogL)
  have hlogY : Real.log 2 ≤ Y := hlogL.trans (le_mul_of_one_le_left (hlog2.le.trans hlogL) hX)
  have hgoal : (K₁ + K₂ + 1) * (L : ℝ) ^ (d - 1) * Real.log L = K₁ * Y + K₂ * Y + Y := by
    rw [hY]; ring
  rw [hgoal]
  have h1 := mul_nonneg hK₁0 hY0
  have h2 := mul_nonneg hK₂0 hY0
  have hA : MeasurableSet (cap z θ) := (isOpen_cap z θ).measurableSet
  have hsmall := variance_cap_le_mul hd L hA
  rcases lt_or_ge Real.pi θ with hθ | hθ
  · rw [cap_eq_univ z hθ, variance_cap_eq hd L .univ, compl_univ]
    simp only [Measure.restrict_empty, integral_zero_measure, integral_zero]
    linarith
  rcases lt_or_ge θ (1 / (L : ℝ)) with hθ' | hθ'
  · have hsub : (normSurface d).real (cap z θ) ≤ C₂ * (1 / (L : ℝ)) ^ d := by
      have ha : (0 : ℝ) < 1 / L := one_div_pos.2 hL0
      have : NeZero d := ⟨by omega⟩
      have ha4 : 1 / (L : ℝ) ≤ 4 :=
        (one_div_le_one_div_of_le two_pos hL').trans (by norm_num)
      refine le_trans (measureReal_mono ?_) (hcap z _ ha ha4).2
      intro w hw
      have hw' : geoDist z w < θ := hw
      exact hw'.trans hθ'
    have h3 : (dimPoly d L : ℝ) * (normSurface d).real (cap z θ) ≤ C₁ * C₂ * 2 ^ d := by
      refine (mul_le_mul (hdim L).2 hsub measureReal_nonneg (by positivity)).trans ?_
      have h4 : ((L : ℝ) + 1) * (1 / L) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ hL0]
        linarith
      have h5 := pow_le_pow_left₀ (by positivity) h4 d
      rw [mul_pow] at h5
      have := mul_le_mul_of_nonneg_left h5 (mul_nonneg hC₁.le hC₂.le)
      linarith
    have h6 : C₁ * C₂ * 2 ^ d ≤ K₂ * Y := by
      have := mul_le_mul_of_nonneg_left hlogY hK₂0
      have e : K₂ * Real.log 2 = C₁ * C₂ * 2 ^ d := by
        rw [hK₂]; field_simp
      linarith
    linarith
  · have h3 := h L (by omega) z θ ⟨hθ', hθ⟩
    have hθ0 : 0 < θ := (one_div_pos.2 hL0).trans_le hθ'
    have hLθ : 1 ≤ L * θ := (div_le_iff₀' hL0).1 hθ'
    have h4 : (L * θ) ^ (d - 1) ≤ Real.pi ^ (d - 1) * L ^ (d - 1) := by
      rw [← mul_pow, mul_comm Real.pi]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hθ hL0.le) _
    have h5 : Real.log (L * θ) ≤ (Real.log Real.pi / Real.log 2 + 1) * Real.log L := by
      have h6 : Real.log (L * θ) ≤ Real.log Real.pi + Real.log L := by
        rw [← Real.log_mul Real.pi_pos.ne' hL0.ne', mul_comm Real.pi]
        exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hθ hL0.le)
      have h7 : Real.log Real.pi ≤ Real.log Real.pi / Real.log 2 * Real.log L := by
        have := mul_le_mul_of_nonneg_left hlogL (div_nonneg hlogπ hlog2.le)
        rwa [div_mul_cancel₀ _ hlog2.ne'] at this
      linarith
    have h8 : C₀ ≤ C₀ / Real.log 2 * Real.log L := by
      have := mul_le_mul_of_nonneg_left hlogL (div_nonneg hC₀.le hlog2.le)
      rwa [div_mul_cancel₀ _ hlog2.ne'] at this
    have h9 : constVar d * Real.log (L * θ) + C₀ ≤
        (constVar d * (Real.log Real.pi / Real.log 2 + 1) + C₀ / Real.log 2) * Real.log L := by
      have := mul_le_mul_of_nonneg_left h5 hcv
      linarith
    have h10 : constVar d * (L * θ) ^ (d - 1) * Real.log (L * θ) + C₀ * (L * θ) ^ (d - 1) ≤
        K₁ * Y := by
      have h11 : 0 ≤ constVar d * Real.log (L * θ) + C₀ :=
        add_nonneg (mul_nonneg hcv (Real.log_nonneg hLθ)) hC₀.le
      have := mul_le_mul h4 h9 h11 (by positivity)
      rw [hK₁, hY]
      linarith
    linarith

/-- **Proposition 2**, as in the paper: if `θ_L → θ ∈ [0, π]` and `L θ_L → ∞`, then
`Var(n_A) ≤ (c_d θ^{d-1} + o(1)) L^{d-1} log L`. -/
theorem variance_countIn_cap_asymptotic (hd : 1 ≤ d) {θ : ℕ → ℝ} {θ₀ : ℝ}
    (hθ : ∀ L, θ L ∈ Ico 0 Real.pi) (hlim : Tendsto θ atTop (𝓝 θ₀))
    (hinf : Tendsto (fun L : ℕ ↦ L * θ L) atTop atTop)
    (z : ℕ → Sph d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, variance (countIn (cap (z L) (θ L))) (harmonicEnsemble d L) ≤
      (constVar d * θ₀ ^ (d - 1) + ε) * ((L : ℝ) ^ (d - 1) * Real.log L) := by
  obtain ⟨C, _, h⟩ := variance_countIn_cap_le hd
  have hcv : 0 ≤ constVar d := by
    unfold constVar
    positivity
  have hlog : Tendsto (fun L : ℕ ↦ Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim' : Tendsto (fun L : ℕ ↦ θ L ^ (d - 1) *
      (constVar d + (constVar d * Real.log Real.pi + C) / Real.log L)) atTop
      (𝓝 (θ₀ ^ (d - 1) * (constVar d + 0))) :=
    (hlim.pow _).mul (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog))
  have hev := hlim'.eventually_le_const
    (show θ₀ ^ (d - 1) * (constVar d + 0) < constVar d * θ₀ ^ (d - 1) + ε by
      rw [add_zero, mul_comm]
      linarith)
  filter_upwards [hev, hinf.eventually_ge_atTop 1, eventually_ge_atTop 2] with L hL hLθ hL2
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hL0 : (0 : ℝ) < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hθ0 : 0 < θ L := pos_of_mul_pos_right (zero_lt_one.trans_le hLθ) hL0.le
  have h1 := h L (by omega) (z L) (θ L) ⟨(div_le_iff₀' hL0).2 hLθ, (hθ L).2.le⟩
  have h2 : Real.log (L * θ L) ≤ Real.log Real.pi + Real.log L := by
    rw [← Real.log_mul Real.pi_pos.ne' hL0.ne', mul_comm Real.pi]
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (hθ L).2.le hL0.le)
  have h3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg hcv (pow_nonneg (zero_le_one.trans hLθ) (d - 1)))
  have h4 := mul_le_mul_of_nonneg_right hL
    (mul_nonneg (pow_nonneg hL0.le (d - 1)) hlogL.le)
  have e : θ L ^ (d - 1) * (constVar d + (constVar d * Real.log Real.pi + C) / Real.log L) *
      ((L : ℝ) ^ (d - 1) * Real.log L) =
      constVar d * (L * θ L) ^ (d - 1) * (Real.log Real.pi + Real.log L) +
        C * (L * θ L) ^ (d - 1) := by
    rw [mul_pow]
    field_simp
    ring
  linarith

end HarmonicEnsemble
