/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Energy.Harmonic
public import HarmonicEnsemble.Special.HypergeometricLimit
import HarmonicEnsemble.Energy.Asymptotic

/-!
# The logarithmic energy of the harmonic ensemble

Theorem 3 and Corollary 3 of the paper.

## Implementation notes

The constant in front of the second term of Theorem 3 is `π_L` because at `s = 0` every
configuration has the Riesz energy `n (n - 1)` and `V_0 = 1`; the duplication formula is not needed.

NOTEBOOK: in the derivative of `E_L(s)` at `s = 0` the paper writes `B(0)` for `E_L(0)`.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace HarmonicEnsemble

variable {d : ℕ}

/-! ### Logarithmic derivatives -/

private theorem hasDerivAt_mul_log {f g : ℝ → ℝ} {a b x : ℝ} (hf : HasDerivAt f (f x * a) x)
    (hg : HasDerivAt g (g x * b) x) :
    HasDerivAt (fun y ↦ f y * g y) (f x * g x * (a + b)) x :=
  (hf.mul hg).congr_deriv (by ring)

private theorem hasDerivAt_Gamma_comp {h : ℝ → ℝ} {c x y : ℝ} (hh : HasDerivAt h c x)
    (hy : h x = y) (hy0 : 0 < y) :
    HasDerivAt (fun s ↦ Real.Gamma (h s)) (Real.Gamma (h x) * (Real.digamma y * c)) x := by
  subst hy
  exact ((hasDerivAt_Gamma_digamma hy0).comp x hh).congr_deriv (by ring)

private theorem hasDerivAt_inv_Gamma_comp {h : ℝ → ℝ} {c x y : ℝ} (hh : HasDerivAt h c x)
    (hy : h x = y) (hy0 : 0 < y) :
    HasDerivAt (fun s ↦ (Real.Gamma (h s))⁻¹)
      ((Real.Gamma (h x))⁻¹ * (-(Real.digamma y * c))) x := by
  have hΓ : Real.Gamma (h x) ≠ 0 := (Real.Gamma_pos_of_pos (hy ▸ hy0)).ne'
  refine ((hasDerivAt_Gamma_comp hh hy hy0).fun_inv hΓ).congr_deriv ?_
  field_simp

/-- The second term of the formula of Theorem 1, as a function of `s`. -/
private noncomputable def energyTail (d L : ℕ) (s : ℝ) : ℝ :=
  2 ^ (d - 1 - s) * sphereArea (d - 1) * (dimPoly d L : ℝ) ^ 2 /
      ((jacobiPoly d L).eval 1 ^ 2 * sphereArea d) *
    (Real.Gamma ((d - s) / 2) /
      (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2))) *
    constL s d L * hypF d L s

/-- The logarithmic derivative of the second term at `s = 0`. -/
private theorem hasDerivAt_energyTail (hd : 1 ≤ d) (L : ℕ) :
    HasDerivAt (energyTail d L) (energyTail d L 0 *
      (-Real.log 2 - Real.digamma ((d : ℝ) / 2) / 2 - Real.digamma 1 / 2 +
        Real.digamma (L + 1) / 2 + Real.digamma (L + d) / 2 -
        (d : ℝ) / 2 * ∑ k ∈ Finset.Icc 1 L, 1 / ((k : ℝ) * (d + 2 * k)))) 0 := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have : (0 : ℝ) < d := by linarith
  have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set c : ℝ := sphereArea (d - 1) * (dimPoly d L : ℝ) ^ 2 /
      ((jacobiPoly d L).eval 1 ^ 2 * sphereArea d) / Real.Gamma (1 + (d : ℝ) / 2) *
    (Real.Gamma (L + (d : ℝ) / 2) * Real.Gamma (L + (d : ℝ) / 2 + 1) /
      Real.Gamma (L + 1) ^ 2) with hc
  have e : energyTail d L = fun s ↦ c * 2 ^ ((d : ℝ) - 1 - s) * Real.Gamma ((d - s) / 2) *
      (Real.Gamma (1 + s / 2))⁻¹ * Real.Gamma (L + s / 2 + 1) *
      (Real.Gamma (L - s / 2 + d))⁻¹ * hypF d L s := by
    funext s
    simp only [energyTail, constL, hc]
    ring
  have h0 : HasDerivAt (fun _ : ℝ ↦ c) (c * 0) 0 := by
    rw [mul_zero]
    exact hasDerivAt_const _ _
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ ((d : ℝ) - 1 - s))
      (2 ^ ((d : ℝ) - 1 - 0) * (-Real.log 2)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_sub ((d : ℝ) - 1)).const_rpow two_pos
    exact h.congr_deriv (by simp only [id]; ring)
  have h2 := hasDerivAt_Gamma_comp (h := fun s : ℝ ↦ ((d : ℝ) - s) / 2) (x := 0)
    (y := (d : ℝ) / 2) (((hasDerivAt_id (0 : ℝ)).const_sub (d : ℝ)).div_const 2)
    (by simp) (by positivity)
  have h3 := hasDerivAt_inv_Gamma_comp (h := fun s : ℝ ↦ 1 + s / 2) (x := 0) (y := 1)
    (((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1) (by simp) one_pos
  have h4 := hasDerivAt_Gamma_comp (h := fun s : ℝ ↦ (L : ℝ) + s / 2 + 1) (x := 0)
    (y := (L : ℝ) + 1) ((((hasDerivAt_id (0 : ℝ)).div_const 2).const_add (L : ℝ)).add_const 1)
    (by simp) (by positivity)
  have h5 := hasDerivAt_inv_Gamma_comp (h := fun s : ℝ ↦ (L : ℝ) - s / 2 + d) (x := 0)
    (y := (L : ℝ) + d) ((((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub (L : ℝ)).add_const (d : ℝ))
    (by simp) (by positivity)
  have h6 : HasDerivAt (hypF d L) (hypF d L 0 *
      (-((d : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 L, 1 / ((k : ℝ) * (d + 2 * k)))) 0 := by
    rw [hypF_zero, one_mul]
    exact hasDerivAt_hypF_zero hd L
  have key := hasDerivAt_mul_log (hasDerivAt_mul_log (hasDerivAt_mul_log (hasDerivAt_mul_log
    (hasDerivAt_mul_log (hasDerivAt_mul_log h0 h1) h2) h3) h4) h5) h6
  rw [e]
  refine key.congr_deriv ?_
  ring

private theorem rieszEnergy_zero {n : ℕ} (x : Fin n → Sph d) :
    rieszEnergy 0 x = (n : ℝ) * (n - 1) := by
  simp only [rieszEnergy, Real.rpow_zero, inv_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : ∀ i : Fin n, ((Finset.univ.filter fun j ↦ j ≠ i).card : ℝ) = n - 1 := fun i ↦ by
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h ↦ (h ▸ i).elim0
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub this, Nat.cast_one]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The second term at `s = 0` is the number of points: there the energy is `n (n - 1)`. -/
private theorem energyTail_zero (hd : 1 ≤ d) (L : ℕ) : energyTail d L 0 = dimPoly d L := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have h := integral_rieszEnergy_harmonicEnsemble hd L (s := 0) (by norm_num) hd0
  have hV : contEnergy d 0 = 1 := by simp [contEnergy]
  simp only [rieszEnergy_zero, integral_const, probReal_univ, one_smul, hV] at h
  unfold energyTail
  linear_combination h

/-- **Theorem 3.** -/
theorem integral_logEnergy_harmonicEnsemble (hd : 1 ≤ d) (L : ℕ) :
    ∫ x, logEnergy x ∂harmonicEnsemble d L =
      (dimPoly d L : ℝ) ^ 2 * contLogEnergy d - dimPoly d L / 2 *
        (∑ k ∈ Finset.Icc 1 L, 1 / ((d : ℝ) / 2 + k) + harmonic (L + d - 1) + Real.digamma (1 / 2) -
          Real.digamma ((d : ℝ) / 2)) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hd0 : (0 : ℝ) < d := by linarith
  -- the derivative at `0` of the expected Riesz energy
  have hE : HasDerivAt (fun s ↦ ∫ x, rieszEnergy s x ∂harmonicEnsemble d L)
      (∫ x, logEnergy x ∂harmonicEnsemble d L) 0 :=
    hasDerivAt_integral_rieszEnergy (isProjectionKernel_harmonicKernel hd L)
      (hasTrace_harmonicKernel d L) (s₀ := 1 / 2) (by norm_num)
      (integrable_intensityTwo_harmonicKernel_div hd L (by linarith))
  have hF : (fun s ↦ ∫ x, rieszEnergy s x ∂harmonicEnsemble d L) =ᶠ[𝓝 0]
      fun s ↦ (dimPoly d L : ℝ) ^ 2 * contEnergy d s - energyTail d L s := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0) hd0] with s hs
    exact integral_rieszEnergy_harmonicEnsemble hd L hs.1 hs.2
  have h := ((hasDerivAt_contEnergy hd).const_mul ((dimPoly d L : ℝ) ^ 2)).sub
    (hasDerivAt_energyTail hd L)
  rw [(hE.congr_of_eventuallyEq hF.symm).unique h, energyTail_zero hd L]
  -- the values of `ψ`
  have hH : ∑ k ∈ Finset.Icc 1 L, 1 / ((d : ℝ) / 2 + k) =
      harmonic L - d * ∑ k ∈ Finset.Icc 1 L, 1 / ((k : ℝ) * (d + 2 * k)) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Finset.mem_Icc.1 hk).1
    have h1 : (d : ℝ) + 2 * k ≠ 0 := by positivity
    have : (d : ℝ) / 2 + k ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hLd : (L : ℝ) + d = ((L + d - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h12 : Real.digamma (1 / 2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
    rw [Real.digamma_one_half]
  rw [hH, hLd, digamma_natCast_add_one, digamma_natCast_add_one, Real.digamma_one, h12]
  ring

/-- The constant `C_d` of Corollary 3. -/
@[expose] noncomputable def constLog (d : ℕ) : ℝ :=
  1 / d * Real.log (2 / d.factorial) + Real.log 2 + Real.digamma ((d : ℝ) / 2) + 1 / d

/-- **Corollary 3.** `𝔼 E₀ = V_log n² - (1/d) n log n + C_d n + o(n)`, `n = π_L`. -/
theorem isLittleO_integral_logEnergy (hd : 1 ≤ d) :
    (fun L : ℕ ↦ ∫ x, logEnergy x ∂harmonicEnsemble d L -
      ((dimPoly d L : ℝ) ^ 2 * contLogEnergy d -
        1 / d * (dimPoly d L * Real.log (dimPoly d L)) + constLog d * dimPoly d L)) =o[atTop]
      fun L ↦ (dimPoly d L : ℝ) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have : (0 : ℝ) < d := by linarith
  set δ : ℕ → ℝ := fun L ↦ -(1 / 2 * (Real.digamma (L + ((d : ℝ) / 2 + 1)) - Real.log L) +
    1 / 2 * (Real.digamma (L + d) - Real.log L) -
    1 / d * (Real.log (dimPoly d L) - d * Real.log L - Real.log (2 / d.factorial))) with hδ
  have hlim : Tendsto δ atTop (𝓝 0) := by
    have h := (((tendsto_digamma_natCast_add_sub_log ((d : ℝ) / 2 + 1)).const_mul (1 / 2)).add
      ((tendsto_digamma_natCast_add_sub_log (d : ℝ)).const_mul (1 / 2))).sub
      (((tendsto_log_dimPoly_sub hd).sub_const (Real.log (2 / d.factorial))).const_mul
        (1 / (d : ℝ))) |>.neg
    simpa only [sub_self, mul_zero, add_zero, neg_zero] using h
  have key := (isBigO_refl (fun L : ℕ ↦ (dimPoly d L : ℝ)) atTop).mul_isLittleO
    ((isLittleO_one_iff ℝ).2 hlim)
  simp only [mul_one] at key
  refine key.congr_left fun L ↦ ?_
  have hsum : ∑ k ∈ Finset.Icc 1 L, 1 / ((d : ℝ) / 2 + k) =
      Real.digamma (L + ((d : ℝ) / 2 + 1)) - Real.digamma ((d : ℝ) / 2) - 2 / d := by
    have hne : ∀ m : ℕ, (d : ℝ) / 2 + 1 ≠ -(m : ℝ) := fun m h ↦ by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hne' : ∀ m : ℕ, (d : ℝ) / 2 ≠ -(m : ℝ) := fun m h ↦ by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h1 := Real.digamma_apply_add_nat hne L
    have h2 := Real.digamma_apply_add_one hne'
    have h3 : ∑ k ∈ Finset.Icc 1 L, 1 / ((d : ℝ) / 2 + k) =
        ∑ k ∈ Finset.range L, ((d : ℝ) / 2 + 1 + k)⁻¹ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_div]
      push_cast
      ring_nf
    rw [h3, add_comm (L : ℝ), h1, h2, one_div_div]
    ring
  have hH : (harmonic (L + d - 1) : ℝ) =
      Real.digamma (L + d) + Real.eulerMascheroniConstant := by
    have hLd : (L : ℝ) + d = ((L + d - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hLd, digamma_natCast_add_one]
    ring
  have h12 : Real.digamma (1 / 2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
    rw [Real.digamma_one_half]
  rw [integral_logEnergy_harmonicEnsemble hd L, hsum, hH, h12]
  simp only [hδ, constLog]
  field_simp
  ring

/-- **Corollary 3** for `d = 2`: `C_2 = 1/2 + log 2 - γ`. -/
theorem constLog_two : constLog 2 = 1 / 2 + Real.log 2 - Real.eulerMascheroniConstant := by
  norm_num [constLog, Nat.factorial, Real.digamma_one]
  ring

/-- **Corollary 3** for `d = 1`: `C_1 = 1 - γ`. -/
theorem constLog_one : constLog 1 = 1 - Real.eulerMascheroniConstant := by
  have h12 : Real.digamma (1 / 2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
    rw [Real.digamma_one_half]
  rw [constLog, Nat.factorial_one, Nat.cast_one, div_one, div_one, h12]
  ring

end HarmonicEnsemble
