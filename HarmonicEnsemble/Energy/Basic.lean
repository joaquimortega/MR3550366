/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Sphere.Dimension
public import HarmonicEnsemble.Sphere.Geodesic
public import HarmonicEnsemble.Zonal

/-!
# Auxiliary facts for the energies and the linear statistics

Facts used by several of the files on the energies, the linear statistics and the separation: the
size of `π_L = dimPoly d L`, and the points of the sphere with a given scalar product with a fixed
point.
-/

public section

open MeasureTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- A positive real number is not the opposite of a natural number: the side condition of the
formulas for `Γ` and `ψ`. -/
theorem ne_neg_natCast_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) :=
  ((neg_nonpos.2 (Nat.cast_nonneg m)).trans_lt hx).ne'

/-- `c L^d ≤ π_L ≤ C L^d` for `L ≥ 1`. -/
theorem exists_dimPoly_bounds_pow (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    c * (L : ℝ) ^ d ≤ dimPoly d L ∧ (dimPoly d L : ℝ) ≤ C * (L : ℝ) ^ d := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_dimPoly_bounds hd
  refine ⟨c, C * 2 ^ d, hc, by positivity, fun L hL ↦ ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (h L).1
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg L) (le_add_of_nonneg_right zero_le_one) d) hc.le
  · have hL' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
    refine (h L).2.trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hC.le

/-- The number of points `π_L` tends to infinity with `L`. -/
theorem tendsto_dimPoly_atTop (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (dimPoly d L : ℝ)) atTop atTop := by
  obtain ⟨c, C, hc, -, h⟩ := exists_dimPoly_bounds_pow hd
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop 1] with L hL
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (Nat.one_le_cast.2 hL) (by omega)) hc.le) (h L hL).1

/-- There are at least two points if `L ≥ 1`. -/
theorem two_le_dimPoly (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) : 2 ≤ dimPoly d L := by
  refine le_trans ?_ (dimPoly_mono d hL)
  have h := dimPoly_eq hd 1
  rw [Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_one, mul_one,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))] at h
  have h' : dimPoly d 1 = d + 2 := by exact_mod_cast h
  omega

/-- For `d ≥ 1` and a point `e` of the sphere there is a continuous curve `γ` on the sphere with
`⟨γ t, e⟩ = t` for all `t ∈ [-1, 1]`. In particular each such `t` is a scalar product. -/
theorem exists_continuous_sphInner_eq (hd : 1 ≤ d) (e : Sph d) :
    ∃ γ : ℝ → Sph d, Continuous γ ∧ ∀ t ∈ Icc (-1 : ℝ) 1, sphInner (γ t) e = t := by
  obtain ⟨f, ⟨he, hf, hef⟩, -⟩ := exists_isONPair hd e e
  set τ : ℝ → ℝ := fun t ↦ (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ) with hτ
  have hτc : Continuous τ := continuous_subtypeVal.comp continuous_projIcc
  set v : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun t ↦
    τ t • (e : EuclideanSpace ℝ (Fin (d + 1))) + √(1 - τ t ^ 2) • f with hv
  have hτ1 : ∀ t, τ t ^ 2 ≤ 1 := fun t ↦ by
    have := (projIcc (-1 : ℝ) 1 (by norm_num) t).property
    exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 this)
  have hvn : ∀ t, ‖v t‖ = 1 := fun t ↦ by
    have h : ‖v t‖ ^ 2 = 1 := by
      rw [hv, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hef, norm_smul,
        norm_smul, he, hf, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sq_sqrt (sub_nonneg.2 (hτ1 t))]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  refine ⟨fun t ↦ ⟨v t, mem_sphere_zero_iff_norm.2 (hvn t)⟩, ?_, fun t ht ↦ ?_⟩
  · exact Continuous.subtype_mk ((hτc.smul continuous_const).add
      ((continuous_const.sub (hτc.pow 2)).sqrt.smul continuous_const)) _
  have h1 : τ t = t := by
    rw [hτ]
    exact congrArg Subtype.val (projIcc_of_mem _ ht)
  change inner ℝ (v t) (e : EuclideanSpace ℝ (Fin (d + 1))) = t
  rw [hv]
  dsimp only
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    he, real_inner_comm, hef, h1]
  ring

end HarmonicEnsemble
