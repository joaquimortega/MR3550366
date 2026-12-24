/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Special.HypergeometricLimit
public import HarmonicEnsemble.Special.JacobiBounds
public import HarmonicEnsemble.Special.MehlerHeine

/-!
# The limit of the integral as an integral of Bessel functions

Proposition 6 of the paper. The first equality is proved with the formulas of Mehler–Heine near the
end points and with the bound of Szegő in the middle. The value of the limit comes from Corollary 7,
and the comparison of the two limits gives the integral `∫ J_{1+λ}(x)² x^{-1-s} dx` that the paper
takes from the tables.

## Implementation notes

* The splitting of the paper (near the end points, in the middle, and `c → ∞`) is replaced by one
  dominated convergence after `t = cos (x / L)`. The majorant has two pieces: the bound
  `|P_L| ≤ C L^{d/2}` for `x ≤ 1`, and the bound of Szegő for `1 < x < πL`. The inequality of
  Jordan `sin (θ/2) ≥ θ/π` holds on all of `(0, π)`, so no third piece is needed near `x = πL`.
-/

public section

open MeasureTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The integrand of the integral of Proposition 6 after the change of variables
`t = cos (x / L)`. -/
private noncomputable def gL (d L : ℕ) (s x : ℝ) : ℝ :=
  (Ioo 0 (Real.pi * L)).indicator (fun x ↦ (L : ℝ) ^ (-s - 1) *
    ((jacobiPoly d L).eval (Real.cos (x / L)) ^ 2 *
      (1 - Real.cos (x / L)) ^ ((d : ℝ) / 2 - 1 - s / 2) *
      (1 + Real.cos (x / L)) ^ ((d : ℝ) / 2 - 1) * Real.sin (x / L))) x

/-- The change of variables `t = cos (x / L)`. -/
private lemma integral_eq_integral_gL (d : ℕ) {L : ℕ} (hL : L ≠ 0) (s : ℝ) :
    1 / (L : ℝ) ^ s * ∫ t in Ioo (-1 : ℝ) 1,
        (jacobiPoly d L).eval t ^ 2 * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) *
          (1 + t) ^ ((d : ℝ) / 2 - 1) = ∫ x in Ioi (0 : ℝ), gL d L s x := by
  have hL' : (0 : ℝ) < L := by positivity
  have hmem : ∀ x ∈ Ioo (0 : ℝ) (Real.pi * L), x / L ∈ Ioo (0 : ℝ) Real.pi := fun x hx ↦
    ⟨div_pos hx.1 hL', (div_lt_iff₀ hL').2 hx.2⟩
  have himage : (fun x : ℝ ↦ Real.cos (x / L)) '' Ioo 0 (Real.pi * L) = Ioo (-1) 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h := hmem x hx
      have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ (Ioo_subset_Icc_self h) h.1
      have h2 := Real.strictAntiOn_cos (Ioo_subset_Icc_self h) ⟨Real.pi_pos.le, le_rfl⟩ h.2
      rw [Real.cos_zero] at h1
      rw [Real.cos_pi] at h2
      exact ⟨h2, h1⟩
    · intro ht
      have h1 : 0 < Real.arccos t := Real.arccos_pos.2 ht.2
      have h2 : Real.arccos t < Real.pi :=
        lt_of_le_of_ne (Real.arccos_le_pi t) fun h ↦
          (Real.arccos_eq_pi.1 h).not_gt ht.1
      refine ⟨Real.arccos t * L, ⟨mul_pos h1 hL', mul_lt_mul_of_pos_right h2 hL'⟩, ?_⟩
      simp only [mul_div_cancel_right₀ _ hL'.ne', Real.cos_arccos ht.1.le ht.2.le]
  have hinj : InjOn (fun x : ℝ ↦ Real.cos (x / L)) (Ioo 0 (Real.pi * L)) := by
    intro x hx y hy h
    have := Real.injOn_cos (Ioo_subset_Icc_self (hmem x hx)) (Ioo_subset_Icc_self (hmem y hy)) h
    exact (div_left_inj₀ hL'.ne').1 this
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) (Real.pi * L), HasDerivWithinAt
      (fun x : ℝ ↦ Real.cos (x / L)) (-Real.sin (x / L) * (1 / L)) (Ioo 0 (Real.pi * L)) x :=
    fun x _ ↦ by
      have h := ((hasDerivAt_id x).div_const (L : ℝ)).cos
      exact h.hasDerivWithinAt
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← integral_const_mul]
  unfold gL
  rw [setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hsin : 0 < Real.sin (x / L) :=
    Real.sin_pos_of_pos_of_lt_pi (hmem x hx).1 (hmem x hx).2
  have hpow : (L : ℝ) ^ (-s - 1) = 1 / (L : ℝ) ^ s * (1 / L) := by
    rw [Real.rpow_sub hL', Real.rpow_neg hL'.le, Real.rpow_one]
    ring
  simp only [smul_eq_mul, neg_mul, abs_neg,
    abs_of_pos (mul_pos hsin (one_div_pos.2 hL')), hpow]
  ring

/-- `g_L` in terms of the half angle. -/
private lemma gL_eq_half {d L : ℕ} {s x : ℝ} (hx : x ∈ Ioo 0 (Real.pi * L)) :
    gL d L s x = 2 ^ ((d : ℝ) - 1 - s / 2) * (L : ℝ) ^ (-s - 1) *
      (jacobiPoly d L).eval (Real.cos (x / L)) ^ 2 *
      Real.sin (x / L / 2) ^ ((d : ℝ) - 1 - s) * Real.cos (x / L / 2) ^ ((d : ℝ) - 1) := by
  have hL : (0 : ℝ) < L := by
    have := hx.1.trans hx.2
    exact pos_of_mul_pos_right this Real.pi_pos.le
  have hy0 : 0 < x / L := div_pos hx.1 hL
  have hyp : x / L < Real.pi := (div_lt_iff₀ hL).2 hx.2
  have hS : 0 < Real.sin (x / L / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos (x / L / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos : Real.cos (x / L) = 2 * Real.cos (x / L / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    ring_nf
  have h1 : 1 - Real.cos (x / L) = 2 * Real.sin (x / L / 2) ^ (2 : ℝ) := by
    rw [Real.rpow_two, Real.sin_sq, hcos]
    ring
  have h2 : 1 + Real.cos (x / L) = 2 * Real.cos (x / L / 2) ^ (2 : ℝ) := by
    rw [Real.rpow_two, hcos]
    ring
  have h3 : Real.sin (x / L) = 2 * Real.sin (x / L / 2) * Real.cos (x / L / 2) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have hSe : Real.sin (x / L / 2) ^ ((d : ℝ) - 1 - s) =
      Real.sin (x / L / 2) ^ (2 * ((d : ℝ) / 2 - 1 - s / 2)) * Real.sin (x / L / 2) := by
    rw [← Real.rpow_add_one hS.ne']
    ring_nf
  have hCe : Real.cos (x / L / 2) ^ ((d : ℝ) - 1) =
      Real.cos (x / L / 2) ^ (2 * ((d : ℝ) / 2 - 1)) * Real.cos (x / L / 2) := by
    rw [← Real.rpow_add_one hC.ne']
    ring_nf
  have h2e : (2 : ℝ) ^ ((d : ℝ) - 1 - s / 2) =
      2 ^ ((d : ℝ) / 2 - 1 - s / 2) * 2 ^ ((d : ℝ) / 2 - 1) * 2 := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add_one two_ne_zero]
    ring_nf
  rw [gL, indicator_of_mem hx, h1, h2, h3, hSe, hCe, h2e,
    Real.mul_rpow two_pos.le (Real.rpow_nonneg hS.le _),
    Real.mul_rpow two_pos.le (Real.rpow_nonneg hC.le _),
    ← Real.rpow_mul hS.le, ← Real.rpow_mul hC.le]
  ring

private lemma gL_nonneg (d L : ℕ) (s x : ℝ) : 0 ≤ gL d L s x := by
  by_cases hx : x ∈ Ioo 0 (Real.pi * L)
  · have hL : (0 : ℝ) < L := pos_of_mul_pos_right (hx.1.trans hx.2) Real.pi_pos.le
    have hy0 : 0 < x / L := div_pos hx.1 hL
    have hyp : x / L < Real.pi := (div_lt_iff₀ hL).2 hx.2
    have hS : 0 ≤ Real.sin (x / L / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hC : 0 ≤ Real.cos (x / L / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [gL_eq_half hx]
    have := Real.rpow_nonneg hS ((d : ℝ) - 1 - s)
    have := Real.rpow_nonneg hC ((d : ℝ) - 1)
    positivity
  · exact (indicator_of_notMem hx _).ge

/-- The bound near the origin. -/
private lemma gL_le_near {d : ℕ} (hd : 1 ≤ d) (s : ℝ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ L : ℕ, 1 ≤ L → ∀ x ∈ Ioo 0 (Real.pi * L), gL d L s x ≤ A * x ^ ((d : ℝ) - 1 - s) := by
  obtain ⟨C, hC0, hC⟩ := abs_eval_jacobiPoly_le hd
  set e : ℝ := (d : ℝ) - 1 - s with he
  set K : ℝ := max ((1 / 2) ^ e) ((1 / Real.pi) ^ e)
  have : 0 ≤ K := le_max_of_le_left (by positivity)
  refine ⟨2 ^ ((d : ℝ) - 1 - s / 2) * C ^ 2 * K, by positivity, fun L hL x hx ↦ ?_⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hy0 : 0 < x / L := div_pos hx.1 hL'
  have hyp : x / L < Real.pi := (div_lt_iff₀ hL').2 hx.2
  have hS : 0 < Real.sin (x / L / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hC1 : 0 ≤ Real.cos (x / L / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hSle : Real.sin (x / L / 2) ≤ 1 / 2 * (x / L) :=
    (Real.sin_le (by linarith)).trans_eq (by ring)
  have hSge : 1 / Real.pi * (x / L) ≤ Real.sin (x / L / 2) := by
    have h := Real.mul_le_sin (x := x / L / 2) (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) h
    have := Real.pi_ne_zero
    field_simp
  have hSe : Real.sin (x / L / 2) ^ e ≤ K * (x / L) ^ e := by
    rcases le_or_gt 0 e with h | h
    · refine (Real.rpow_le_rpow hS.le hSle h).trans ?_
      rw [Real.mul_rpow (by norm_num) hy0.le]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hpos : 0 < 1 / Real.pi * (x / L) := mul_pos (by positivity) hy0
      refine (Real.rpow_le_rpow_of_nonpos hpos hSge h.le).trans ?_
      rw [Real.mul_rpow (by positivity) hy0.le]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hP : (jacobiPoly d L).eval (Real.cos (x / L)) ^ 2 ≤ (C * (L : ℝ) ^ ((d : ℝ) / 2)) ^ 2 := by
    refine sq_le_sq' (abs_le.1 ?_).1 (abs_le.1 ?_).2 <;>
      exact hC L hL _ (Real.cos_mem_Icc _)
  have hCe : Real.cos (x / L / 2) ^ ((d : ℝ) - 1) ≤ 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.rpow_le_one hC1 (Real.cos_le_one _) (by linarith)
  have hpow : (L : ℝ) ^ (-s - 1) * ((L : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * (x / L) ^ e = x ^ e := by
    rw [Real.div_rpow hx.1.le hL'.le, sq, ← Real.rpow_add hL', ← Real.rpow_add hL',
      show -s - 1 + ((d : ℝ) / 2 + (d : ℝ) / 2) = e by rw [he]; ring,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hL' _).ne']
  rw [gL_eq_half hx]
  calc _ ≤ 2 ^ ((d : ℝ) - 1 - s / 2) * (L : ℝ) ^ (-s - 1) *
        (C * (L : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * (K * (x / L) ^ e) * 1 := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) hSe
          (by positivity) (by positivity)) hCe (Real.rpow_nonneg hC1 _) (by positivity)
    _ = 2 ^ ((d : ℝ) - 1 - s / 2) * C ^ 2 * K *
        ((L : ℝ) ^ (-s - 1) * ((L : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * (x / L) ^ e) := by ring
    _ = _ := by rw [hpow]

/-- The bound away from the origin, from the bound of Szegő. -/
private lemma gL_le_far {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ L : ℕ, 1 ≤ L → ∀ x ∈ Ioo 0 (Real.pi * L), gL d L s x ≤ B * x ^ (-2 - s) := by
  obtain ⟨C, hC0, hC⟩ := abs_jacobiU_le hd
  refine ⟨2 ^ ((d : ℝ) - 1 - s / 2) * C ^ 2 * (1 / Real.pi) ^ (-2 - s), by positivity,
    fun L hL x hx ↦ ?_⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hy0 : 0 < x / L := div_pos hx.1 hL'
  have hyp : x / L < Real.pi := (div_lt_iff₀ hL').2 hx.2
  have hS : 0 < Real.sin (x / L / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hC1 : 0 < Real.cos (x / L / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hSge : 1 / Real.pi * (x / L) ≤ Real.sin (x / L / 2) := by
    have h := Real.mul_le_sin (x := x / L / 2) (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) h
    have := Real.pi_ne_zero
    field_simp
  have hu : jacobiU d L (x / L) ^ 2 ≤ C ^ 2 / L := by
    have h := hC L hL (x / L) ⟨hy0.le, hyp.le⟩
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs, div_pow, Real.sq_sqrt hL'.le] at h'
  have hSe : Real.sin (x / L / 2) ^ (-2 - s) ≤ (1 / Real.pi * (x / L)) ^ (-2 - s) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) hy0) hSge (by linarith)
  have heq : gL d L s x = 2 ^ ((d : ℝ) - 1 - s / 2) * (L : ℝ) ^ (-s - 1) *
      (jacobiU d L (x / L) ^ 2 * Real.sin (x / L / 2) ^ (-2 - s)) := by
    have h1 : Real.sin (x / L / 2) ^ ((d : ℝ) - 1 - s) =
        (Real.sin (x / L / 2) ^ (((d : ℝ) + 1) / 2)) ^ 2 * Real.sin (x / L / 2) ^ (-2 - s) := by
      rw [sq, ← Real.rpow_add hS, ← Real.rpow_add hS]
      ring_nf
    have h2 : Real.cos (x / L / 2) ^ ((d : ℝ) - 1) =
        (Real.cos (x / L / 2) ^ (((d : ℝ) - 1) / 2)) ^ 2 := by
      rw [sq, ← Real.rpow_add hC1]
      ring_nf
    rw [gL_eq_half hx, jacobiU, h1, h2]
    ring
  have hpow : (L : ℝ) ^ (-s - 1) * (1 / L) * (x / L) ^ (-2 - s) = x ^ (-2 - s) := by
    rw [Real.div_rpow hx.1.le hL'.le, one_div, ← Real.rpow_neg_one (L : ℝ), ← Real.rpow_add hL',
      show -s - 1 + -1 = -2 - s by ring, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hL' _).ne']
  rw [heq]
  calc _ ≤ 2 ^ ((d : ℝ) - 1 - s / 2) * (L : ℝ) ^ (-s - 1) *
        (C ^ 2 / L * (1 / Real.pi * (x / L)) ^ (-2 - s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hSe (by positivity) (by positivity))
          (by positivity)
    _ = 2 ^ ((d : ℝ) - 1 - s / 2) * C ^ 2 * (1 / Real.pi) ^ (-2 - s) *
        ((L : ℝ) ^ (-s - 1) * (1 / L) * (x / L) ^ (-2 - s)) := by
        rw [Real.mul_rpow (by positivity) hy0.le]
        ring
    _ = _ := by rw [hpow]

/-- The integrable majorant of the functions `g_L`. -/
private lemma exists_bound_gL {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
      ∀ L : ℕ, 1 ≤ L → ∀ x ∈ Ioi (0 : ℝ), ‖gL d L s x‖ ≤ bound x := by
  obtain ⟨A, hA0, hA⟩ := gL_le_near hd s
  obtain ⟨B, hB0, hB⟩ := gL_le_far hd hs.le
  refine ⟨fun x ↦ if x ≤ 1 then A * x ^ ((d : ℝ) - 1 - s) else B * x ^ (-2 - s), ?_,
    fun L hL x hx ↦ ?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have h : IntegrableOn (fun x : ℝ ↦ x ^ ((d : ℝ) - 1 - s)) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      exact IntegrableOn.congr_fun (h.const_mul A) (fun x hx ↦ (ite_eq_left hx.2).symm)
        measurableSet_Ioc
    · have h : IntegrableOn (fun x : ℝ ↦ x ^ (-2 - s)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
      exact IntegrableOn.congr_fun (h.const_mul B)
        (fun x hx ↦ (ite_eq_right (not_le.2 hx)).symm) measurableSet_Ioi
  · have hx0 : (0 : ℝ) < x := hx
    rw [Real.norm_of_nonneg (gL_nonneg d L s x)]
    by_cases hmem : x ∈ Ioo 0 (Real.pi * L)
    · dsimp only
      split_ifs
      · exact hA L hL x hmem
      · exact hB L hL x hmem
    · rw [gL, indicator_of_notMem hmem]
      dsimp only
      split_ifs
      · exact mul_nonneg hA0 (Real.rpow_nonneg hx0.le _)
      · exact mul_nonneg hB0 (Real.rpow_nonneg hx0.le _)

private lemma tendsto_mul_sin_div {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) * Real.sin (c / L)) atTop (𝓝 c) := by
  have h0 : Tendsto (fun L : ℕ ↦ c / (L : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat c, ?_⟩
    filter_upwards [eventually_ne_atTop 0] with L hL using
      div_ne_zero hc (Nat.cast_ne_zero.2 hL)
  have h := ((Real.hasDerivAt_sin 0).tendsto_slope_zero.comp h0).const_mul c
  rw [Real.cos_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with L hL
  have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
  simp only [Function.comp_apply, zero_add, Real.sin_zero, sub_zero, smul_eq_mul]
  field_simp

/-- The pointwise limit of `g_L`, by the formula of Mehler–Heine. -/
private lemma tendsto_gL (d : ℕ) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L ↦ gL d L s x) atTop (𝓝 (2 ^ (s / 2 + d) *
      ((Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re ^ 2 / x ^ (1 + s)))) := by
  set J : ℝ := (Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re with hJ
  set e : ℝ := (d : ℝ) / 2 - 1 - s / 2 with he
  have hQ := tendsto_jacobiPoly_cos d hx
  rw [← hJ] at hQ
  have hm : Tendsto (fun L : ℕ ↦ 2 * ((L : ℝ) * Real.sin (x / 2 / L)) ^ 2) atTop
      (𝓝 (2 * (x / 2) ^ 2)) :=
    ((tendsto_mul_sin_div (by positivity)).pow 2).const_mul 2
  have hn := tendsto_mul_sin_div hx.ne'
  have hc : Tendsto (fun L : ℕ ↦ (1 + Real.cos (x / L)) ^ ((d : ℝ) / 2 - 1)) atTop
      (𝓝 ((1 + 1) ^ ((d : ℝ) / 2 - 1))) := by
    have h := (Real.continuous_cos.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat x)
    rw [Real.cos_zero] at h
    exact (h.const_add 1).rpow_const (Or.inl (by norm_num))
  have hm0 : (0 : ℝ) < 2 * (x / 2) ^ 2 := by positivity
  have h := (((hQ.pow 2).mul (hm.rpow_const (p := e) (Or.inl hm0.ne'))).mul hc).mul hn
  have hval : ((x / 2) ^ (-((d : ℝ) / 2)) * J) ^ 2 * (2 * (x / 2) ^ 2) ^ e *
      (1 + 1) ^ ((d : ℝ) / 2 - 1) * x = 2 ^ (s / 2 + d) * (J ^ 2 / x ^ (1 + s)) := by
    have hx2 : (0 : ℝ) < x / 2 := by positivity
    have h2 : x = 2 * (x / 2) := by ring
    rw [one_add_one_eq_two]
    generalize x / 2 = y at hx2 h2
    subst h2
    rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_natCast y 2,
      ← Real.rpow_mul hx2.le, Real.mul_rpow two_pos.le hx2.le]
    have e1 : (2 : ℝ) ^ (s / 2 + d) =
        2 ^ e * 2 ^ ((d : ℝ) / 2 - 1) * 2 * 2 ^ (1 + s) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add_one two_ne_zero, ← Real.rpow_add two_pos, he]
      ring_nf
    have e2 : (y ^ (-((d : ℝ) / 2))) ^ 2 * y ^ (((2 : ℕ) : ℝ) * e) * y * y ^ (1 + s) = 1 := by
      rw [sq, ← Real.rpow_add hx2, ← Real.rpow_add hx2, ← Real.rpow_add_one hx2.ne',
        ← Real.rpow_add hx2, he]
      push_cast
      ring_nf
      exact Real.rpow_zero y
    have h3 : (2 : ℝ) ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have h4 : y ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos hx2 _).ne'
    rw [e1]
    field_simp
    linear_combination J ^ 2 * e2
  rw [hval] at h
  refine h.congr' ?_
  have hev : ∀ᶠ L : ℕ in atTop, x < Real.pi * L :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos).eventually_gt_atTop x
  filter_upwards [hev, eventually_gt_atTop 0] with L hL hL0
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hy0 : 0 < x / L := div_pos hx hL'
  have hyp : x / L < Real.pi := (div_lt_iff₀ hL').2 hL
  have : 0 ≤ Real.sin (x / 2 / L) := by
    have : x / 2 / L = x / L / 2 := by ring
    rw [this]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h1 : 1 - Real.cos (x / L) = 2 * ((L : ℝ) * Real.sin (x / 2 / L)) ^ 2 / (L : ℝ) ^ 2 := by
    have : x / L = 2 * (x / 2 / L) := by ring
    rw [this, Real.cos_two_mul, Real.cos_sq']
    field_simp
    ring
  have hpow : (L : ℝ) ^ (-s - 1) =
      ((L : ℝ) ^ (-((d : ℝ) / 2))) ^ 2 * L / ((L : ℝ) ^ 2) ^ (-e) := by
    rw [Real.rpow_neg (sq_nonneg (L : ℝ)), div_inv_eq_mul, ← Real.rpow_natCast (L : ℝ) 2,
      ← Real.rpow_mul hL'.le, sq, ← Real.rpow_add hL', ← Real.rpow_add_one hL'.ne',
      ← Real.rpow_add hL', he]
    push_cast
    ring_nf
  rw [gL, indicator_of_mem (show x ∈ Ioo 0 (Real.pi * L) from ⟨hx, hL⟩), ← he, h1,
    Real.div_rpow (by positivity) (sq_nonneg (L : ℝ)), hpow,
    Real.rpow_neg (sq_nonneg (L : ℝ))]
  have hne : ((L : ℝ) ^ 2) ^ e ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp

private lemma measurable_gL (d L : ℕ) (s : ℝ) : Measurable (gL d L s) := by
  unfold gL
  refine Measurable.indicator ?_ measurableSet_Ioo
  have h : Measurable fun x : ℝ ↦ (jacobiPoly d L).eval (Real.cos (x / L)) :=
    ((jacobiPoly d L).continuous.comp (by fun_prop)).measurable
  fun_prop

/-- The limit of the functions `g_L` is integrable. -/
private lemma integrableOn_lim {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    IntegrableOn (fun x : ℝ ↦ 2 ^ (s / 2 + d) *
      ((Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re ^ 2 / x ^ (1 + s))) (Ioi 0) := by
  obtain ⟨bound, hbi, hb⟩ := exists_bound_gL hd hs hsd
  refine hbi.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun L ↦ (measurable_gL d L s).aestronglyMeasurable) ?_) ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ tendsto_gL d s hx)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ ?_)
    exact le_of_tendsto (tendsto_gL d s hx).norm
      ((eventually_ge_atTop 1).mono fun L hL ↦ hb L hL x hx)

private lemma one_le_of_pos_of_lt {d : ℕ} {s : ℝ} (hs : 0 < s) (hsd : s < d) : 1 ≤ d := by
  have h : (0 : ℝ) < d := hs.trans hsd
  exact_mod_cast h

/-- The integral in the limit is finite. -/
theorem integrableOn_besselJ_sq_div {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    IntegrableOn (fun x : ℝ ↦ (Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re ^ 2 / x ^ (1 + s))
      (Ioi 0) := by
  have h := (integrableOn_lim (one_le_of_pos_of_lt hs hsd) hs hsd).const_mul
    ((2 : ℝ) ^ (s / 2 + d))⁻¹
  refine IntegrableOn.congr_fun h (fun x _ ↦ ?_) measurableSet_Ioi
  exact inv_mul_cancel_left₀ (Real.rpow_pos_of_pos two_pos _).ne' _

/-- **Proposition 6**, first equality. -/
theorem tendsto_integral_jacobiPoly_sq_besselJ {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Tendsto (fun L : ℕ ↦ 1 / (L : ℝ) ^ s * ∫ t in Ioo (-1 : ℝ) 1,
        (jacobiPoly d L).eval t ^ 2 * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) *
          (1 + t) ^ ((d : ℝ) / 2 - 1)) atTop
      (𝓝 (2 ^ (s / 2 + d) *
        ∫ x in Ioi (0 : ℝ), (Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re ^ 2 / x ^ (1 + s))) := by
  obtain ⟨bound, hbi, hb⟩ := exists_bound_gL (one_le_of_pos_of_lt hs hsd) hs hsd
  have h : Tendsto (fun L ↦ ∫ x in Ioi (0 : ℝ), gL d L s x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), 2 ^ (s / 2 + d) *
        ((Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re ^ 2 / x ^ (1 + s)))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun L ↦ (measurable_gL d L s).aestronglyMeasurable) ?_ hbi ?_
    · filter_upwards [eventually_ge_atTop 1] with L hL
      exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (hb L hL))
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ tendsto_gL d s hx)
  rw [integral_const_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with L hL using (integral_eq_integral_gL d hL s).symm

/-- **Proposition 6**, the value of the limit. -/
theorem tendsto_integral_jacobiPoly_sq {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Tendsto (fun L : ℕ ↦ 1 / (L : ℝ) ^ s * ∫ t in Ioo (-1 : ℝ) 1,
        (jacobiPoly d L).eval t ^ 2 * (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) *
          (1 + t) ^ ((d : ℝ) / 2 - 1)) atTop
      (𝓝 (2 ^ (d + s / 2 - 1) * (Real.Gamma ((d - s) / 2) * Real.Gamma ((1 + s) / 2)) /
        (√Real.pi * Real.Gamma (1 + s / 2) * Real.Gamma (1 + (s + d) / 2)))) := by
  have hd := one_le_of_pos_of_lt hs hsd
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set c : ℝ := 2 ^ ((d : ℝ) - 1 - s / 2) * Real.Gamma ((d - s) / 2) /
    (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2)) with hc
  have h := ((tendsto_constL_div d s).mul (tendsto_hypF hs hsd)).const_mul c
  rw [one_mul, genHypergeometric_limit_eq d (by linarith)] at h
  have hval : c * (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s) /
        (Real.Gamma (1 + s / 2) * Real.Gamma (1 + (d + s) / 2))) =
      2 ^ (d + s / 2 - 1) * (Real.Gamma ((d - s) / 2) * Real.Gamma ((1 + s) / 2)) /
        (√Real.pi * Real.Gamma (1 + s / 2) * Real.Gamma (1 + (s + d) / 2)) := by
    have hdup := sqrt_pi_mul_Gamma (1 + s)
    rw [show 1 + s - 1 = s by ring, show (1 + s + 1) / 2 = 1 + s / 2 by ring] at hdup
    have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hΓ : Real.Gamma (1 + s) =
        2 ^ s * Real.Gamma (1 + s / 2) * Real.Gamma ((1 + s) / 2) / √Real.pi := by
      rw [eq_div_iff hπ, mul_comm, hdup]
    have h2 : (2 : ℝ) ^ ((d : ℝ) + s / 2 - 1) = 2 ^ ((d : ℝ) - 1 - s / 2) * 2 ^ s := by
      rw [← Real.rpow_add two_pos]
      ring_nf
    have : Real.Gamma (1 + (d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have : Real.Gamma (1 + s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have : Real.Gamma (1 + (s + d) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hc, hΓ, h2, add_comm (d : ℝ) s]
    field_simp
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with L hL
  rw [integral_jacobiPoly_sq hd L (by linarith) hsd, hc]
  have : (L : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  ring

/-- **Proposition 6**, third equality. -/
theorem genHypergeometric_besselJ_eq {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    2 ^ (s / 2 - 1) * Real.Gamma ((d - s) / 2) /
        (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2)) *
          genHypergeometric [((d : ℝ) - s) / 2, ((d : ℝ) + 1) / 2] [(d : ℝ) + 1] 1 =
      2 ^ (d + s / 2 - 1) * (Real.Gamma ((d - s) / 2) * Real.Gamma ((1 + s) / 2)) /
        (√Real.pi * Real.Gamma (1 + s / 2) * Real.Gamma (1 + (s + d) / 2)) := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [genHypergeometric_gauss (by linarith) (by linarith),
    show (d : ℝ) + 1 - (((d : ℝ) - s) / 2) - ((d : ℝ) + 1) / 2 = (1 + s) / 2 by ring,
    show (d : ℝ) + 1 - (((d : ℝ) - s) / 2) = 1 + (s + d) / 2 by ring,
    show (d : ℝ) + 1 - ((d : ℝ) + 1) / 2 = ((d : ℝ) + 1) / 2 by ring]
  have hdup := sqrt_pi_mul_Gamma ((d : ℝ) + 1)
  rw [show (d : ℝ) + 1 - 1 = d by ring,
    show ((d : ℝ) + 1 + 1) / 2 = 1 + (d : ℝ) / 2 by ring] at hdup
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hΓ : Real.Gamma ((d : ℝ) + 1) =
      2 ^ (d : ℝ) * Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) /
        √Real.pi := by
    rw [eq_div_iff hπ, mul_comm, hdup]
  have h2 : (2 : ℝ) ^ ((d : ℝ) + s / 2 - 1) = 2 ^ (s / 2 - 1) * 2 ^ (d : ℝ) := by
    rw [← Real.rpow_add two_pos]
    ring_nf
  have : Real.Gamma (1 + (d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h3 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have : Real.Gamma (1 + s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have : Real.Gamma (1 + (s + d) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hΓ, h2]
  field_simp

/-- **Proposition 6**, second equality: the integral of the tables. -/
theorem integral_besselJ_sq_div {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    2 ^ (s / 2 + d) *
        ∫ x in Ioi (0 : ℝ), (Complex.besselJ ((d : ℝ) / 2 : ℝ) x).re ^ 2 / x ^ (1 + s) =
      2 ^ (s / 2 - 1) * Real.Gamma ((d - s) / 2) /
        (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2)) *
          genHypergeometric [((d : ℝ) - s) / 2, ((d : ℝ) + 1) / 2] [(d : ℝ) + 1] 1 := by
  rw [genHypergeometric_besselJ_eq hs hsd]
  exact tendsto_nhds_unique (tendsto_integral_jacobiPoly_sq_besselJ hs hsd)
    (tendsto_integral_jacobiPoly_sq hs hsd)

end HarmonicEnsemble
