/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Energy.Asymptotic

/-!
# The Riesz energy for `s = d`

Theorem 4 and Corollary 4 of the paper, with the correct constant: in formula (12) the factor
`ω_{d-1}/ω_d` multiplies all the terms.

## Implementation notes

NOTEBOOK: erratum. The proof of the paper has the right formula `(ω_{d-1}/ω_d) π_L² U'(d)` for the
expected energy, but the last display loses the factor `ω_{d-1}/ω_d` in all the terms of `C_{d,d}`
except the first. The correct constant is `constSingular`. For `d = 2` it is `γ/2 - 1/8`, and the
printed one is `γ - 3/8`; see `not_isLittleO_printed_two`. For `d = 1, 2` the printed constant is
larger than the correct one, so the printed Corollary 4 is a true but weaker bound; for
`d = 3, 4, 5` it is smaller and the printed Corollary 4 does not follow from the proof.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The constant `C_{d,d}` of Theorem 4, formula (12) corrected. -/
@[expose] noncomputable def constSingular (d : ℕ) : ℝ :=
  sphereArea (d - 1) / sphereArea d *
    (1 / 2 * (Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1)) -
      Real.digamma ((d : ℝ) / 2) - 1 / d - 1 / d * Real.log (2 / d.factorial))

/-! ### The energy as `n² V_s (1 - U(s))` -/

/-- The quotient `(s/2+1)_L / (d-s/2)_L`. -/
private noncomputable def quotG (d L : ℕ) (s : ℝ) : ℝ :=
  (ascPochhammer ℝ L).eval (s / 2 + 1) / (ascPochhammer ℝ L).eval (d - s / 2)

/-- The function `U(s)` of the proof of Theorem 4. -/
private noncomputable def funU (d L : ℕ) (s : ℝ) : ℝ :=
  d / (2 * L + d) * (hypF d L s * quotG d L s)

/-- Theorem 1 and formula (5): `𝔼 E_s = n² V_s (1 - U(s))`. -/
private theorem integral_rieszEnergy_eq_mul (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∫ x, rieszEnergy s x ∂harmonicEnsemble d L =
      (dimPoly d L : ℝ) ^ 2 * (contEnergy d s * (1 - funU d L s)) := by
  have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have : (0 : ℝ) < d := by linarith
  have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hne : ∀ {x : ℝ}, 0 < x → ∀ m : ℕ, x ≠ -(m : ℝ) := fun hx m h ↦ by
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hs2 : 0 < s / 2 + 1 := by linarith
  have hds : 0 < (d : ℝ) - s / 2 := by linarith
  have e1 : Real.Gamma (L + s / 2 + 1) =
      (ascPochhammer ℝ L).eval (s / 2 + 1) * Real.Gamma (s / 2 + 1) := by
    rw [← Gamma_add_natCast (hne hs2)]
    ring_nf
  have e2 : Real.Gamma (L - s / 2 + d) =
      (ascPochhammer ℝ L).eval (d - s / 2) * Real.Gamma (d - s / 2) := by
    rw [← Gamma_add_natCast (hne hds)]
    ring_nf
  have e3 : Real.Gamma (L + (d : ℝ) / 2 + 1) = (L + d / 2) * Real.Gamma (L + (d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have e4 : Real.Gamma ((d : ℝ) / 2 + 1) = d / 2 * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have e5 : (2 : ℝ) ^ ((d : ℝ) - 1 - s) = 2 ^ ((d : ℝ) - s - 1) := by rw [sub_right_comm]
  rw [integral_rieszEnergy_harmonicEnsemble hd L (by linarith) hsd, funU, quotG,
    contEnergy_eq hd hsd, eval_one_jacobiPoly_eq, constL,
    show sphereArea (d - 1) = sphereArea (d - 1) / sphereArea d * sphereArea d by
      rw [div_mul_cancel₀ _ (sphereArea_pos d).ne'],
    sphereArea_div hd, show 1 + (d : ℝ) / 2 = d / 2 + 1 by ring,
    show 1 + s / 2 = s / 2 + 1 by ring, e1, e2, e3, e4, e5]
  have h1 := (sphereArea_pos d).ne'
  have h2 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < d / 2)).ne'
  have := (Real.Gamma_pos_of_pos hs2).ne'
  have := (Real.Gamma_pos_of_pos hds).ne'
  have := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < L + (d : ℝ) / 2)).ne'
  have h6 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (L : ℝ) + 1)).ne'
  have := (ascPochhammer_pos L _ hs2).ne'
  have := (ascPochhammer_pos L _ hds).ne'
  have h9 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have : (L : ℝ) + d / 2 ≠ 0 := by positivity
  have h11 : 2 * (L : ℝ) + d ≠ 0 := by positivity
  field_simp

/-- `(d/2+1)_L / (d/2)_L = (2L+d)/d`. -/
private theorem quotG_self (hd : 1 ≤ d) (L : ℕ) : quotG d L d = (2 * L + d) / d := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have h2 : (0 : ℝ) < d / 2 := by positivity
  have h := ascPochhammer_succ_eval (S := ℝ) L ((d : ℝ) / 2)
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h
  rw [quotG, sub_half, div_eq_div_iff (ascPochhammer_pos L _ h2).ne' hd0.ne']
  linear_combination 2 * h

private theorem funU_self (hd : 1 ≤ d) (L : ℕ) : funU d L d = 1 := by
  have : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have : 2 * (L : ℝ) + d ≠ 0 := by positivity
  rw [funU, hypF_self, quotG_self hd]
  field_simp

/-- The logarithmic derivative of `x ↦ (x)_L`. -/
private theorem hasDerivAt_ascPochhammer_comp {h : ℝ → ℝ} {c x y : ℝ} (L : ℕ)
    (hh : HasDerivAt h c x) (hy : h x = y) (hy0 : 0 < y) :
    HasDerivAt (fun s ↦ (ascPochhammer ℝ L).eval (h s))
      ((ascPochhammer ℝ L).eval y * ((Real.digamma (y + L) - Real.digamma y) * c)) x := by
  have hne : ∀ {z : ℝ}, 0 < z → ∀ m : ℕ, z ≠ -(m : ℝ) := fun hz m h ↦ by
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hyL : (0 : ℝ) < y + L := add_pos_of_pos_of_nonneg hy0 (Nat.cast_nonneg L)
  subst hy
  have h1 := (hasDerivAt_Gamma_digamma hyL).comp x (hh.add_const (L : ℝ))
  have h2 := (hasDerivAt_Gamma_digamma hy0).comp x hh
  have hΓ := (Real.Gamma_pos_of_pos hy0).ne'
  have e : (fun s ↦ (ascPochhammer ℝ L).eval (h s)) =ᶠ[𝓝 x]
      fun s ↦ Real.Gamma (h s + L) / Real.Gamma (h s) := by
    filter_upwards [hh.continuousAt.eventually (Ioi_mem_nhds hy0)] with s (hs : 0 < h s)
    rw [Gamma_add_natCast (hne hs), mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hs).ne']
  refine ((h1.div h2 hΓ).congr_of_eventuallyEq e).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [Gamma_add_natCast (hne hy0)]
  field_simp

private theorem hasDerivAt_funU_self (hd : 1 ≤ d) (L : ℕ) :
    HasDerivAt (funU d L) (deriv (hypF d L) d + (Real.digamma ((d : ℝ) / 2 + L) -
      Real.digamma ((d : ℝ) / 2) + 1 / (d + 2 * L) - 1 / d)) d := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have h2 : (0 : ℝ) < d / 2 := by positivity
  have h21 : (0 : ℝ) < d / 2 + 1 := by positivity
  have hF : HasDerivAt (hypF d L) (deriv (hypF d L) d) d :=
    (hasDerivAt_hypF_self hd L).differentiableAt.hasDerivAt
  have hA := hasDerivAt_ascPochhammer_comp (h := fun s : ℝ ↦ s / 2 + 1) (x := d)
    (y := (d : ℝ) / 2 + 1) L (((hasDerivAt_id (d : ℝ)).div_const 2).add_const 1) rfl h21
  have hB := hasDerivAt_ascPochhammer_comp (h := fun s : ℝ ↦ (d : ℝ) - s / 2) (x := d)
    (y := (d : ℝ) / 2) L (((hasDerivAt_id (d : ℝ)).div_const 2).const_sub (d : ℝ))
    (sub_half _) h2
  have hB0 : (ascPochhammer ℝ L).eval ((d : ℝ) - d / 2) ≠ 0 := by
    rw [sub_half]
    exact (ascPochhammer_pos L _ h2).ne'
  have h := (hF.mul (hA.div hB hB0)).const_mul ((d : ℝ) / (2 * L + d))
  refine h.congr_deriv ?_
  have hG := quotG_self hd L
  rw [quotG] at hG
  have hA0 : (ascPochhammer ℝ L).eval ((d : ℝ) / 2) ≠ 0 := (ascPochhammer_pos L _ h2).ne'
  have e1 : (ascPochhammer ℝ L).eval ((d : ℝ) / 2 + 1) =
      (2 * L + d) / d * (ascPochhammer ℝ L).eval ((d : ℝ) / 2) := by
    rw [sub_half, div_eq_iff hA0] at hG
    exact hG
  have : (d : ℝ) / 2 + L ≠ 0 := by positivity
  have p1 : Real.digamma ((d : ℝ) / 2 + 1 + L) =
      Real.digamma ((d : ℝ) / 2 + L) + 1 / (d / 2 + L) := by
    rw [add_right_comm, Real.digamma_apply_add_one]
    exact fun m h ↦ by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      linarith
  have p2 : Real.digamma ((d : ℝ) / 2 + 1) = Real.digamma ((d : ℝ) / 2) + 1 / (d / 2) := by
    rw [Real.digamma_apply_add_one]
    exact fun m h ↦ by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  have h3 : 2 * (L : ℝ) + d ≠ 0 := by positivity
  have h4 : (d : ℝ) + 2 * L ≠ 0 := by positivity
  have : (d : ℝ) + L * 2 ≠ 0 := by positivity
  simp only [Pi.div_apply, hypF_self, p1, p2, sub_half, e1]
  field_simp
  ring

/-- `𝔼 E_s → 𝔼 E_d` when `s → d` from the left. -/
private theorem tendsto_integral_rieszEnergy_self (hd : 1 ≤ d) (L : ℕ) :
    Tendsto (fun s ↦ ∫ x, rieszEnergy s x ∂harmonicEnsemble d L) (𝓝[<] (d : ℝ))
      (𝓝 (∫ x, rieszEnergy d x ∂harmonicEnsemble d L)) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have e : ∀ s : ℝ, ∫ x, rieszEnergy s x ∂harmonicEnsemble d L =
      ∫ p, intensityTwo (harmonicKernel d L) p / dist p.1 p.2 ^ s
        ∂(normSurface d).prod (normSurface d) := fun s ↦
    integral_rieszEnergy_dppMeasure (isProjectionKernel_harmonicKernel hd L)
      (hasTrace_harmonicKernel d L) s
  simp only [e]
  have hint : ∀ s : ℝ, s < d + 2 →
      Integrable (fun p ↦ intensityTwo (harmonicKernel d L) p / dist p.1 p.2 ^ s)
        ((normSurface d).prod (normSurface d)) := fun s hs ↦
    integrable_intensityTwo_harmonicKernel_div hd L hs
  have h0 : ∀ p : Sph d × Sph d, 0 ≤ intensityTwo (harmonicKernel d L) p := fun p ↦
    sub_nonneg.2 ((isProjectionKernel_harmonicKernel hd L).norm_sq_le p.1 p.2)
  have hdiag : ∀ p : Sph d × Sph d, dist p.1 p.2 = 0 →
      intensityTwo (harmonicKernel d L) p = 0 := fun p hp ↦ by
    have h1 : (jacobiPoly d L).eval 1 ≠ 0 := by
      rw [eval_one_jacobiPoly_eq]
      exact (div_pos (Real.Gamma_pos_of_pos (by positivity))
        (mul_pos (Real.Gamma_pos_of_pos (by positivity))
          (Real.Gamma_pos_of_pos (by positivity)))).ne'
    rw [intensityTwo_harmonicKernel, dist_eq_zero.1 hp, sphInner_self,
      div_self (pow_ne_zero 2 h1), sub_self, mul_zero]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p ↦ intensityTwo (harmonicKernel d L) p / dist p.1 p.2 ^ (d : ℝ) +
      intensityTwo (harmonicKernel d L) p / dist p.1 p.2 ^ (0 : ℝ)) ?_ ?_
    ((hint d (by linarith)).add (hint 0 (by linarith))) (.of_forall fun p ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < d)
    exact (hint s (by linarith)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT hd0] with s hs
    refine .of_forall fun p ↦ ?_
    have hρ := h0 p
    rw [Real.norm_of_nonneg (div_nonneg hρ (Real.rpow_nonneg dist_nonneg _))]
    rcases (dist_nonneg : 0 ≤ dist p.1 p.2).eq_or_lt with h | h
    · simp [hdiag p h.symm]
    rw [Real.rpow_zero, div_one, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg h.le,
      ← Real.rpow_neg h.le]
    have key : dist p.1 p.2 ^ (-s) ≤ dist p.1 p.2 ^ (-(d : ℝ)) + 1 := by
      rcases le_total (dist p.1 p.2) 1 with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_ge h h1 (neg_le_neg hs.2.le)).trans
          (le_add_of_nonneg_right zero_le_one)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hs.1.le)).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg h.le _))
    refine (mul_le_mul_of_nonneg_left key hρ).trans_eq ?_
    ring
  · rcases (dist_nonneg : 0 ≤ dist p.1 p.2).eq_or_lt with h | h
    · simp only [hdiag p h.symm, zero_div]
      exact tendsto_const_nhds
    exact (tendsto_const_nhds.div (Real.continuous_const_rpow h.ne').continuousAt
      (Real.rpow_pos_of_pos h _).ne').mono_left nhdsWithin_le_nhds

/-- The exact value of the expected energy for `s = d`, from the proof of Theorem 4. -/
theorem integral_rieszEnergy_self (hd : 1 ≤ d) (L : ℕ) :
    ∫ x, rieszEnergy d x ∂harmonicEnsemble d L =
      sphereArea (d - 1) / sphereArea d * (dimPoly d L : ℝ) ^ 2 *
        (deriv (hypF d L) d + (Real.digamma ((d : ℝ) / 2 + L) - Real.digamma ((d : ℝ) / 2) +
          1 / (d + 2 * L) - 1 / d)) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hslope := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_funU_self hd L)).mono_left
    (nhdsLT_le_nhdsNE (d : ℝ))
  have h := ((tendsto_contEnergy_mul_sub hd).mul hslope.neg).const_mul ((dimPoly d L : ℝ) ^ 2)
  have h' : Tendsto (fun s ↦ ∫ x, rieszEnergy s x ∂harmonicEnsemble d L) (𝓝[<] (d : ℝ))
      (𝓝 ((dimPoly d L : ℝ) ^ 2 * (-(sphereArea (d - 1) / sphereArea d) *
        -(deriv (hypF d L) d + (Real.digamma ((d : ℝ) / 2 + L) - Real.digamma ((d : ℝ) / 2) +
          1 / (d + 2 * L) - 1 / d))))) := by
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hd0] with s hs
    have hsd : s - d ≠ 0 := sub_ne_zero.2 hs.2.ne
    rw [integral_rieszEnergy_eq_mul hd L hs.1 hs.2, slope_def_field, funU_self hd]
    field_simp
    ring
  rw [tendsto_nhds_unique (tendsto_integral_rieszEnergy_self hd L) h']
  ring

/-- **Theorem 4**, corrected: `𝔼 E_d = ω_{d-1}/(d ω_d) n² log n + C_{d,d} n² + o(n²)`, `n = π_L`. -/
theorem isLittleO_integral_rieszEnergy_self (hd : 1 ≤ d) :
    (fun L : ℕ ↦ ∫ x, rieszEnergy d x ∂harmonicEnsemble d L -
      (sphereArea (d - 1) / (d * sphereArea d) *
          ((dimPoly d L : ℝ) ^ 2 * Real.log (dimPoly d L)) +
        constSingular d * (dimPoly d L : ℝ) ^ 2)) =o[atTop]
      fun L ↦ (dimPoly d L : ℝ) ^ 2 := by
  have : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  set κ : ℝ := sphereArea (d - 1) / sphereArea d with hκ
  set Δ : ℝ := Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1)
  set δ : ℕ → ℝ := fun L ↦ κ * ((deriv (hypF d L) d - 1 / 2 * Δ) +
    (Real.digamma (L + (d : ℝ) / 2) - Real.log L) -
    1 / d * (Real.log (dimPoly d L) - d * Real.log L - Real.log (2 / d.factorial)) +
    1 / (d + 2 * L)) with hδ
  have hlim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ ↦ (d : ℝ) + 2 * L) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h2 : Tendsto (fun L : ℕ ↦ 1 / ((d : ℝ) + 2 * L)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
    have h := ((((tendsto_deriv_hypF_self hd).sub_const (1 / 2 * Δ)).add
      (tendsto_digamma_natCast_add_sub_log ((d : ℝ) / 2))).sub
      (((tendsto_log_dimPoly_sub hd).sub_const (Real.log (2 / d.factorial))).const_mul
        (1 / (d : ℝ)))).add h2 |>.const_mul κ
    simpa only [Δ, sub_self, mul_zero, add_zero] using h
  have key := (isBigO_refl (fun L : ℕ ↦ (dimPoly d L : ℝ) ^ 2) atTop).mul_isLittleO
    ((isLittleO_one_iff ℝ).2 hlim)
  simp only [mul_one] at key
  refine key.congr_left fun L ↦ ?_
  have hC : constSingular d = κ * (1 / 2 * Δ - Real.digamma ((d : ℝ) / 2) - 1 / d -
      1 / d * Real.log (2 / d.factorial)) := rfl
  have e : sphereArea (d - 1) / (d * sphereArea d) = κ / d := by rw [hκ, div_div, mul_comm]
  rw [integral_rieszEnergy_self hd L, ← hκ, hC, e]
  simp only [hδ, add_comm (L : ℝ) ((d : ℝ) / 2)]
  field_simp
  ring

/-- `ω_1 / ω_2 = 1/2`. -/
private theorem sphereArea_one_div_two : sphereArea (2 - 1) / sphereArea 2 = 1 / 2 := by
  rw [sphereArea_div one_le_two,
    show (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.Gamma_one]
  have : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

/-- The constant for `d = 2`. The paper has `γ - 3/8`. -/
theorem constSingular_two : constSingular 2 = Real.eulerMascheroniConstant / 2 - 1 / 8 := by
  have h3 : Real.digamma 3 = 3 / 2 - Real.eulerMascheroniConstant := by
    have h := digamma_natCast_add_one 2
    norm_num [harmonic, Finset.sum_range_succ] at h
    linarith
  have h2 : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
    have h := digamma_natCast_add_one 1
    norm_num [harmonic] at h
    linarith
  rw [constSingular, sphereArea_one_div_two]
  norm_num [Nat.factorial, h3, h2, Real.digamma_one]
  ring

/-- The printed constant (12) is not correct for `d = 2`: with it the difference is not `o(n²)`. -/
theorem not_isLittleO_printed_two :
    ¬ (fun L : ℕ ↦ ∫ x, rieszEnergy 2 x ∂harmonicEnsemble 2 L -
      (1 / 4 * ((dimPoly 2 L : ℝ) ^ 2 * Real.log (dimPoly 2 L)) +
        (Real.eulerMascheroniConstant - 3 / 8) * (dimPoly 2 L : ℝ) ^ 2)) =o[atTop]
      fun L ↦ (dimPoly 2 L : ℝ) ^ 2 := by
  intro hp
  have hc := isLittleO_integral_rieszEnergy_self (d := 2) one_le_two
  have e : sphereArea (2 - 1) / (((2 : ℕ) : ℝ) * sphereArea 2) = 1 / 4 := by
    rw [mul_comm, ← div_div, sphereArea_one_div_two]
    norm_num
  rw [e, constSingular_two] at hc
  simp only [Nat.cast_ofNat] at hc
  set γ := Real.eulerMascheroniConstant
  have hdiff : (fun L : ℕ ↦ (γ / 2 - 1 / 4) * (dimPoly 2 L : ℝ) ^ 2) =o[atTop]
      fun L ↦ (dimPoly 2 L : ℝ) ^ 2 :=
    (hc.sub hp).congr_left fun L ↦ by ring
  have hne : ∀ L, (dimPoly 2 L : ℝ) ^ 2 ≠ 0 := fun L ↦
    pow_ne_zero 2 (Nat.cast_ne_zero.2 (dimPoly_pos 2 L).ne')
  have h := hdiff.tendsto_div_nhds_zero
  simp only [mul_div_cancel_right₀ _ (hne _)] at h
  have h0 := tendsto_nhds_unique h tendsto_const_nhds
  have := Real.one_half_lt_eulerMascheroniConstant
  linarith

/-- **Corollary 4**, with the correct constant. -/
theorem minRieszEnergy_self_le_asymptotic (hd : 1 ≤ d) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) ∧ ∀ n : ℕ, minRieszEnergy d d n ≤
      sphereArea (d - 1) / (d * sphereArea d) * ((n : ℝ) ^ 2 * Real.log n) +
        constSingular d * (n : ℝ) ^ 2 + r n := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  set A : ℝ := sphereArea (d - 1) / (d * sphereArea d)
  set B : ℝ := constSingular d
  have hA : 0 ≤ A :=
    div_nonneg (sphereArea_pos _).le (mul_nonneg hd0.le (sphereArea_pos _).le)
  have key := minRieszEnergy_le_of_le_dimPoly hd (d : ℝ) (p := 2) le_rfl
    (fun n ↦ A * ((n : ℝ) ^ 2 * Real.log n) + B * (n : ℝ) ^ 2) (fun ε hε ↦ ?_)
    fun m hm hlim ε hε ↦ ?_
  · simpa only [Real.rpow_two] using key
  · filter_upwards [(isLittleO_integral_rieszEnergy_self hd).def hε] with L hL
    rw [Real.norm_of_nonneg (sq_nonneg (dimPoly d L : ℝ))] at hL
    have h := (le_abs_self _).trans hL
    rw [Real.rpow_two]
    linarith [minRieszEnergy_le_integral hd L (s := (d : ℝ)) (by linarith)]
  · have hρ : Tendsto (fun n : ℕ ↦ A * Real.log ((m n : ℝ) / n) +
        B * (((n : ℝ) - 1) / n / (((m n : ℝ) - 1) / m n) - 1)) atTop (𝓝 0) := by
      have h1 := (hlim.log one_ne_zero).const_mul A
      have h2 := ((tendsto_quotient hm).sub_const 1).const_mul B
      simpa only [Real.log_one, sub_self, mul_zero, add_zero] using h1.add h2
    filter_upwards [hρ.eventually_le_const hε, eventually_ge_atTop 2] with n hn hn2
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hmn : (n : ℝ) ≤ m n := by exact_mod_cast hm n
    have hn0 : (0 : ℝ) < n := by linarith
    have hm0 : (0 : ℝ) < m n := by linarith
    have : (m n : ℝ) - 1 ≠ 0 := by
      have : (0 : ℝ) < (m n : ℝ) - 1 := by linarith
      exact this.ne'
    set q : ℝ := (n : ℝ) * (n - 1) / (m n * (m n - 1)) with hq
    have h3 : q * (m n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [hq, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hm0 (by linarith))]
      nlinarith [mul_nonneg (mul_nonneg hn0.le hm0.le) (sub_nonneg.2 hmn)]
    have h4 : q * (m n : ℝ) ^ 2 =
        (n : ℝ) ^ 2 * (((n : ℝ) - 1) / n / (((m n : ℝ) - 1) / m n)) := by
      rw [hq]
      field_simp
    have h5 : Real.log (m n) = Real.log n + Real.log ((m n : ℝ) / n) := by
      rw [Real.log_div hm0.ne' hn0.ne']
      ring
    have h6 : 0 ≤ Real.log (m n) := Real.log_nonneg (by linarith)
    have h7 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hA h6)
    have h8 := mul_le_mul_of_nonneg_left hn (sq_nonneg (n : ℝ))
    rw [Real.rpow_two]
    calc q * (A * ((m n : ℝ) ^ 2 * Real.log (m n)) + B * (m n : ℝ) ^ 2)
        = A * Real.log (m n) * (q * (m n : ℝ) ^ 2) + B * (q * (m n : ℝ) ^ 2) := by ring
      _ ≤ A * Real.log (m n) * (n : ℝ) ^ 2 + B * (q * (m n : ℝ) ^ 2) := by gcongr
      _ ≤ _ := by
        rw [h4, h5]
        linear_combination h8

end HarmonicEnsemble
