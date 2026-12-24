/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Special.JacobiU
public import HarmonicEnsemble.Sphere.Jacobi.Sonin

/-!
# The differential equation of `u`, for all `d ≥ 1`

`u'' + (N² + q) u = 0` with `N = L + d/2`, written with natural powers only: `u² = G v²` and
`u u' = G v z`, where `v = P_L(cos t)`, `v' = z - W v` and `G' = 2 W G`.
-/

public section

open Set

namespace HarmonicEnsemble.JacobiMean

/-- `G = sin(t/2)^{d+1} cos(t/2)^{d-1}`. -/
@[expose] noncomputable def meanG (d : ℕ) (t : ℝ) : ℝ :=
  Real.sin (t / 2) ^ (d + 1) * Real.cos (t / 2) ^ (d - 1)

/-- `v = P_L(cos t)`. -/
@[expose] noncomputable def meanV (d L : ℕ) (t : ℝ) : ℝ := (jacobiPoly d L).eval (Real.cos t)

/-- `W`, the logarithmic derivative of `√G`. -/
@[expose] noncomputable def meanW (d : ℕ) (t : ℝ) : ℝ :=
  (((d : ℝ) + 1) / 2 * Real.cos (t / 2) / Real.sin (t / 2) -
    ((d : ℝ) - 1) / 2 * Real.sin (t / 2) / Real.cos (t / 2)) / 2

/-- `z = u' / √G`. -/
@[expose] noncomputable def meanZ (d L : ℕ) (t : ℝ) : ℝ :=
  -Real.sin t * (jacobiPoly d L).derivative.eval (Real.cos t) + meanW d t * meanV d L t

/-- The potential `q` of the equation `u'' + (N² + q) u = 0`. -/
@[expose] noncomputable def meanQ (d : ℕ) (t : ℝ) : ℝ :=
  (1 / 4 - ((d : ℝ) / 2) ^ 2) / (4 * Real.sin (t / 2) ^ 2) +
    (1 / 4 - ((d : ℝ) / 2 - 1) ^ 2) / (4 * Real.cos (t / 2) ^ 2)

/-- `N = L + d/2`. -/
@[expose] noncomputable def meanN (d L : ℕ) : ℝ := L + (d : ℝ) / 2

/-- The energy `E = u² + u'²/N²`. -/
@[expose] noncomputable def meanE (d L : ℕ) (t : ℝ) : ℝ :=
  meanG d t * (meanV d L t ^ 2 + meanZ d L t ^ 2 / meanN d L ^ 2)

/-- `sin(t/2)` and `cos(t/2)` are positive on `(0, π)`. -/
lemma sin_cos_half_pos {t : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) :
    0 < Real.sin (t / 2) ∧ 0 < Real.cos (t / 2) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩⟩

variable {d L : ℕ} {t : ℝ}

/-- `N` is positive. -/
lemma meanN_pos (hd : 1 ≤ d) : 0 < meanN d L := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (0 : ℝ) ≤ L := L.cast_nonneg
  rw [meanN]
  linarith

/-- `u² = G v²`. -/
lemma jacobiU_sq (hd : 1 ≤ d) (h0 : 0 ≤ t) (hπ : t ≤ Real.pi) :
    jacobiU d L t ^ 2 = meanG d t * meanV d L t ^ 2 := by
  have hs : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos (t / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have e : ∀ x : ℝ, 0 ≤ x → ∀ k : ℕ, (x ^ ((k : ℝ) / 2)) ^ 2 = x ^ k := fun x hx k => by
    rw [← Real.rpow_mul_natCast hx, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_natCast]
  have e1 : ((d : ℝ) + 1) / 2 = ((d + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
  have e2 : ((d : ℝ) - 1) / 2 = ((d - 1 : ℕ) : ℝ) / 2 := by rw [Nat.cast_sub hd, Nat.cast_one]
  rw [jacobiU, mul_pow, mul_pow, e1, e2, e _ hs, e _ hc, meanG, meanV]

/-- `G' = 2 W G`. -/
lemma hasDerivAt_meanG (hd : 1 ≤ d) (hs : Real.sin (t / 2) ≠ 0) (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (meanG d) (2 * meanW d t * meanG d t) t := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hG : meanG (m + 1) = fun t => Real.sin (t / 2) ^ (m + 2) * Real.cos (t / 2) ^ m := by
    funext t
    rw [meanG, Nat.add_sub_cancel]
  rw [hG]
  refine (((hasDerivAt_sin_half t).pow (m + 2)).mul
    ((hasDerivAt_cos_half t).pow m)).congr_deriv ?_
  rcases m with _ | m
  · simp only [meanW, Pi.pow_apply, pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero,
      add_zero, zero_add]
    push_cast
    field_simp
    ring
  · simp only [meanW, Pi.pow_apply, show m + 1 + 2 - 1 = m + 2 from rfl, Nat.add_sub_cancel,
      pow_succ]
    push_cast
    field_simp
    ring

/-- `v' = z - W v`. -/
lemma hasDerivAt_meanV : HasDerivAt (meanV d L) (meanZ d L t - meanW d t * meanV d L t) t :=
  (hasDerivAt_eval_cos _ t).congr_deriv (by rw [meanZ, meanV]; ring)

/-- The derivative of `W`. -/
lemma hasDerivAt_meanW (hs : Real.sin (t / 2) ≠ 0) (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (meanW d) (-(1 / 4) * (((d : ℝ) + 1) / 2 / Real.sin (t / 2) ^ 2 +
      ((d : ℝ) - 1) / 2 / Real.cos (t / 2) ^ 2)) t := by
  refine (((((hasDerivAt_cos_half t).const_mul (((d : ℝ) + 1) / 2)).div
    (hasDerivAt_sin_half t) hs).sub (((hasDerivAt_sin_half t).const_mul
    (((d : ℝ) - 1) / 2)).div (hasDerivAt_cos_half t) hk)).div_const 2).congr_deriv ?_
  have h1 := Real.sin_sq_add_cos_sq (t / 2)
  field_simp
  linear_combination (-(4 * ((d : ℝ) + 1) * Real.cos (t / 2) ^ 2) -
    4 * ((d : ℝ) - 1) * Real.sin (t / 2) ^ 2) * h1

/-- `N² + q = L (L + d) - W' - W²` in closed form (copied from the private lemma
`potential_identity` of `HarmonicEnsemble.Sphere.Jacobi.Sonin`). -/
private lemma potential_identity' (n d A B s k : ℝ) (hs : s ≠ 0) (hk : k ≠ 0)
    (h1 : s ^ 2 + k ^ 2 = 1) (hA : A = (d + 1) / 2) (hB : B = (d - 1) / 2) :
    n * (n + d) - (-(1 / 4) * (A / s ^ 2 + B / k ^ 2)) - ((A * k / s - B * s / k) / 2) ^ 2 =
      (n + d / 2) ^ 2 - (A ^ 2 - A) / 4 / s ^ 2 - (B ^ 2 - B) / 4 / k ^ 2 := by
  have h2 : (A * k / s - B * s / k) ^ 2 = A ^ 2 / s ^ 2 + B ^ 2 / k ^ 2 - (A + B) ^ 2 := by
    field_simp
    linear_combination (A ^ 2 * k ^ 2 + B ^ 2 * s ^ 2) * h1
  rw [div_pow, h2, hA, hB]
  ring

/-- The equation `u'' + (N² + q) u = 0`, written for `z`. -/
lemma hasDerivAt_meanZ (hs : Real.sin (t / 2) ≠ 0) (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (meanZ d L) (-meanW d t * meanZ d L t -
      (meanN d L ^ 2 + meanQ d t) * meanV d L t) t := by
  set p := jacobiPoly d L with hp
  have hz : meanZ d L = fun t => -Real.sin t * p.derivative.eval (Real.cos t) +
      meanW d t * p.eval (Real.cos t) := rfl
  rw [hz]
  refine (((Real.hasDerivAt_sin t).neg.mul (hasDerivAt_eval_cos p.derivative t)).add
    ((hasDerivAt_meanW hs hk).mul (hasDerivAt_eval_cos p t))).congr_deriv ?_
  obtain ⟨hsin, hcos, h1⟩ := sin_cos_eq_half_angle t
  have hS : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  have hwS : 2 * meanW d t * Real.sin t = 1 + (d : ℝ) * Real.cos t := by
    have h2 : 2 * meanW d t * (2 * Real.sin (t / 2) * Real.cos (t / 2)) =
        (d + 1) * Real.cos (t / 2) ^ 2 - (d - 1) * Real.sin (t / 2) ^ 2 := by
      rw [meanW]
      field_simp
    rw [hsin, h2, hcos]
    linear_combination h1
  have ode := jacobiPoly_ode d L (Real.cos t)
  rw [← hp] at ode
  have hpot : meanN d L ^ 2 + meanQ d t = L * (L + d) -
      (-(1 / 4) * (((d : ℝ) + 1) / 2 / Real.sin (t / 2) ^ 2 +
        ((d : ℝ) - 1) / 2 / Real.cos (t / 2) ^ 2)) - meanW d t ^ 2 := by
    have h := potential_identity' L d _ _ _ _ hs hk h1 (rfl : ((d : ℝ) + 1) / 2 = _)
      (rfl : ((d : ℝ) - 1) / 2 = _)
    rw [meanW, h, meanN, meanQ]
    field_simp
    ring
  rw [hpot]
  simp only [meanV, ← hp, Pi.neg_apply]
  linear_combination ode + p.derivative.derivative.eval (Real.cos t) * hS -
    p.derivative.eval (Real.cos t) * hwS

/-- `E' = -2 q G v z / N²`. -/
lemma hasDerivAt_meanE (hd : 1 ≤ d) (hs : Real.sin (t / 2) ≠ 0) (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (meanE d L)
      (-2 * meanQ d t * (meanG d t * meanV d L t * meanZ d L t) / meanN d L ^ 2) t := by
  have hN : meanN d L ≠ 0 := (meanN_pos hd).ne'
  refine ((hasDerivAt_meanG hd hs hk).mul (((hasDerivAt_meanV (d := d) (L := L)).pow 2).add
    (((hasDerivAt_meanZ hs hk).pow 2).div_const (meanN d L ^ 2)))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- `(G v z)' = G (z² - (N² + q) v²)`. -/
lemma hasDerivAt_meanGVZ (hd : 1 ≤ d) (hs : Real.sin (t / 2) ≠ 0)
    (hk : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (fun t => meanG d t * meanV d L t * meanZ d L t)
      (meanG d t * (meanZ d L t ^ 2 - (meanN d L ^ 2 + meanQ d t) * meanV d L t ^ 2)) t := by
  refine (((hasDerivAt_meanG hd hs hk).mul (hasDerivAt_meanV (d := d) (L := L))).mul
    (hasDerivAt_meanZ hs hk)).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

end HarmonicEnsemble.JacobiMean
