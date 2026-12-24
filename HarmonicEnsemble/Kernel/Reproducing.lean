/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Zonal
public import HarmonicEnsemble.Sphere.Dimension
public import HarmonicEnsemble.Sphere.Peak
public import TauCeti.Analysis.OrthogonalPolynomials.Jacobi

/-!
# The reproducing kernels of `ℋ_ℓ` and of `Π_L`

Section 1.3 of the paper: the dimension `h_ℓ` of `ℋ_ℓ`, the zonal harmonic
`Z_ℓ(x, y) = (2ℓ+d-1)/(d-1) C_ℓ^{(d-1)/2}(⟨x, y⟩)`, and the kernel `K_L` in terms of the Jacobi
polynomial `P_L^{(1+λ, λ)}`.
-/

public section

open MeasureTheory Set Filter Topology Module Polynomial

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The dimension of the space of spherical harmonics of degree `ℓ`. For `d = 1`, `ℓ = 0` the
formula has no meaning. -/
theorem finrank_harmonicSpace_eq (hd : 1 ≤ d) (l : ℕ) (h : 2 ≤ d + l) :
    (finrank ℂ (harmonicSpace d l) : ℝ) =
      (2 * l + d - 1) / (l + d - 1) * ((l + d - 1).choose l : ℝ) := by
  cases l with
  | zero =>
    have h0 : finrank ℂ (harmonicSpace d 0) = 1 := by
      have := dimPoly_eq_sum hd 0
      rw [dimPoly_zero, Finset.sum_range_one] at this
      exact this.symm
    have : (d : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      linarith
    simp [h0, this]
  | succ m =>
    have h1 := dimPoly_eq_sum hd (m + 1)
    rw [Finset.sum_range_succ, ← dimPoly_eq_sum hd m] at h1
    have h2 : (finrank ℂ (harmonicSpace d (m + 1)) : ℝ) = dimPoly d (m + 1) - dimPoly d m := by
      rw [h1]
      push_cast
      ring
    have e1 : d + (m + 1) - 1 = d + m := by omega
    have e2 : m + 1 + d - 1 = d + m := by omega
    have h3 := Nat.add_one_mul_choose_eq (d + m - 1) m
    rw [show d + m - 1 + 1 = d + m by omega] at h3
    have h4 : ((d + m).choose (m + 1) : ℝ) =
        (d + m) * (d + m - 1).choose m / (m + 1) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast h3.symm
    rw [h2, dimPoly_eq hd, dimPoly_eq hd, e1, e2, h4]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (d : ℝ) ≠ 0 := by positivity
    have : (m : ℝ) + 1 + d - 1 ≠ 0 := by
      have : (0 : ℝ) < m + 1 + d - 1 := by linarith
      positivity
    push_cast
    field_simp
    ring

/-- `h_ℓ = (2 / Γ(d)) ℓ^{d-1} + o(ℓ^{d-1})`. -/
theorem tendsto_finrank_harmonicSpace (hd : 1 ≤ d) :
    Tendsto (fun l : ℕ ↦ (finrank ℂ (harmonicSpace d l) : ℝ) / (l : ℝ) ^ (d - 1)) atTop
      (𝓝 (2 / Real.Gamma d)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h0 : ∀ a : ℝ, Tendsto (fun l : ℕ ↦ a / (l : ℝ)) atTop (𝓝 0) :=
    fun a ↦ tendsto_const_div_atTop_nhds_zero_nat a
  have h1 : Tendsto (fun l : ℕ ↦ (2 + (e : ℝ) / l) / (1 + (e : ℝ) / l)) atTop
      (𝓝 ((2 + 0) / (1 + 0))) :=
    ((h0 _).const_add 2).div ((h0 _).const_add 1) (by norm_num)
  have h2 : Tendsto (fun l : ℕ ↦ ∏ i ∈ Finset.range e, (1 + (1 + (i : ℝ)) / l)) atTop
      (𝓝 (∏ _i ∈ Finset.range e, (1 + 0))) :=
    tendsto_finsetProd _ fun i _ ↦ (h0 _).const_add 1
  have h3 := h1.mul (h2.div_const (e.factorial : ℝ))
  have h4 : (2 + 0) / (1 + 0) * ((∏ _i ∈ Finset.range e, (1 + (0 : ℝ))) / e.factorial) =
      2 / Real.Gamma ((e + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
    simp only [add_zero, div_one, Finset.prod_const_one, mul_one_div]
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with l hl
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have hp : ∏ i ∈ Finset.range e, (1 + (1 + (i : ℝ)) / l) =
      (∏ i ∈ Finset.range e, ((l : ℝ) + 1 + i)) / (l : ℝ) ^ e := by
    have : (l : ℝ) ^ e = ∏ _i ∈ Finset.range e, (l : ℝ) := by simp
    rw [this, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  have hc : ∏ i ∈ Finset.range e, ((l : ℝ) + 1 + i) = e.factorial * (e + l).choose l := by
    have h : (l + 1).ascFactorial e = e.factorial * (e + l).choose l := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose, add_comm l e, Nat.choose_symm_add]
    rw [Nat.ascFactorial_eq_prod_range] at h
    exact_mod_cast h
  rw [finrank_harmonicSpace_eq hd l (by omega), hp, hc, show l + (e + 1) - 1 = e + l by omega,
    Nat.add_sub_cancel]
  have : (l : ℝ) + e ≠ 0 := by positivity
  have : (l : ℝ) + ((e : ℝ) + 1) - 1 ≠ 0 := by
    rwa [show (l : ℝ) + ((e : ℝ) + 1) - 1 = l + e by ring]
  push_cast
  field_simp
  ring

/-- `P_L^{(1+λ, λ)}(1) = Γ(L + d/2 + 1) / (Γ(L + 1) Γ(d/2 + 1))`. -/
theorem eval_one_jacobiPoly_eq (d L : ℕ) : (jacobiPoly d L).eval 1 =
    Real.Gamma (L + (d : ℝ) / 2 + 1) / (Real.Gamma (L + 1) * Real.Gamma ((d : ℝ) / 2 + 1)) := by
  have hG : ∀ n : ℕ, Real.Gamma (n + (d : ℝ) / 2 + 1) =
      (ascPochhammer ℝ n).eval ((d : ℝ) / 2 + 1) * Real.Gamma ((d : ℝ) / 2 + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) + (d : ℝ) / 2 + 1 = (n + (d : ℝ) / 2 + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity), ih, ascPochhammer_succ_eval]
      ring
  have : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hG, Real.Gamma_nat_eq_factorial, jacobiPoly, Polynomial.eval_one_jacobi,
    ← Polynomial.eval_eq_smeval, Rat.smul_def]
  push_cast
  field_simp

/-- `C_k^{(d-1)/2}(1) = binom(d+k-2, k)`. -/
theorem eval_one_gegenbauerPoly (hd : 2 ≤ d) (k : ℕ) :
    (gegenbauerPoly d k).eval 1 = ((d + k - 2).choose k : ℝ) := by
  have h2 : 2 * (((d : ℝ) - 1) / 2) = ((d - 2 + 1 : ℕ) : ℝ) := by
    rw [show d - 2 + 1 = d - 1 by omega, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [gegenbauerPoly, Polynomial.eval_one_gegenbauer, ← Polynomial.eval_eq_smeval, h2,
    ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose, show d - 2 + k = d + k - 2 by omega, Rat.smul_def]
  push_cast
  field_simp

/-- The value at `1` of the Jacobi polynomial, with the rising factorial evaluated. -/
private theorem eval_one_jacobi_real (α β : ℝ) (k : ℕ) :
    (Polynomial.jacobi α β k).eval 1 = (ascPochhammer ℝ k).eval (α + 1) / k.factorial := by
  rw [Polynomial.eval_one_jacobi, ← Polynomial.eval_eq_smeval, Rat.smul_def]
  push_cast
  ring

/-- The value at `1` of the Gegenbauer polynomial, with the rising factorial evaluated. -/
private theorem eval_one_gegenbauer_real (lam : ℝ) (k : ℕ) :
    (Polynomial.gegenbauer lam k).eval 1 = (ascPochhammer ℝ k).eval (2 * lam) / k.factorial := by
  rw [Polynomial.eval_one_gegenbauer, ← Polynomial.eval_eq_smeval, Rat.smul_def]
  push_cast
  ring

/-- `C_k^λ = (2λ)_k / (λ+1/2)_k · P_k^{(λ-1/2, λ-1/2)}` for `λ > -1/2`. -/
private theorem gegenbauer_eq_jacobi (k : ℕ) : ∀ lam : ℝ, -(1 / 2) < lam →
    Polynomial.gegenbauer lam k =
      Polynomial.C ((ascPochhammer ℝ k).eval (2 * lam) /
          (ascPochhammer ℝ k).eval (lam + 1 / 2)) *
        Polynomial.jacobi (lam - 1 / 2) (lam - 1 / 2) k := by
  induction k with
  | zero =>
    intro lam _
    simp
  | succ k ih =>
    intro lam hlam
    have hpos : ∀ n, 0 < (ascPochhammer ℝ n).eval (lam + 1 / 2) := fun n ↦
      ascPochhammer_pos n _ (by linarith)
    set c := (ascPochhammer ℝ (k + 1)).eval (2 * lam) /
      (ascPochhammer ℝ (k + 1)).eval (lam + 1 / 2) with hc
    have hsucc : ∀ x : ℝ, (ascPochhammer ℝ (k + 1)).eval x =
        x * (ascPochhammer ℝ k).eval (x + 1) := fun x ↦ by
      simp [ascPochhammer_succ_left, Polynomial.eval_comp]
    have hkey : (ascPochhammer ℝ (k + 1)).eval (2 * lam) * (2 * lam + k + 1) =
        2 * lam * (2 * lam + 1) * (ascPochhammer ℝ k).eval (2 * lam + 2) := by
      have h1 := ascPochhammer_succ_eval k (2 * lam + 1)
      rw [hsucc (2 * lam + 1), show 2 * lam + 1 + 1 = 2 * lam + 2 by ring] at h1
      rw [hsucc (2 * lam)]
      linear_combination (-2 * lam) * h1
    have hcoef : 2 * lam * ((ascPochhammer ℝ k).eval (2 * (lam + 1)) /
        (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2)) = c * (((k : ℝ) + 2 * lam + 1) / 2) := by
      have h1 : (ascPochhammer ℝ (k + 1)).eval (lam + 1 / 2) =
          (lam + 1 / 2) * (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2) := by
        rw [hsucc, show lam + 1 / 2 + 1 = lam + 1 + 1 / 2 by ring]
      have h2 : (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2) ≠ 0 :=
        (ascPochhammer_pos k _ (by linarith)).ne'
      have h3 : lam + 1 / 2 ≠ 0 := by linarith
      have : lam * 2 + 1 ≠ 0 := by linarith
      rw [hc, h1, show 2 * (lam + 1) = 2 * lam + 2 by ring]
      generalize (ascPochhammer ℝ (k + 1)).eval (2 * lam) = A at hkey ⊢
      generalize (ascPochhammer ℝ k).eval (2 * lam + 2) = P at hkey ⊢
      generalize (ascPochhammer ℝ k).eval (lam + 1 + 1 / 2) = R at h2 ⊢
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h3 h2)] at *
      field_simp
      linear_combination (-1 : ℝ) * hkey
    have hder : Polynomial.derivative (Polynomial.gegenbauer lam (k + 1) -
        Polynomial.C c * Polynomial.jacobi (lam - 1 / 2) (lam - 1 / 2) (k + 1)) = 0 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_gegenbauer,
        Polynomial.derivative_jacobi, ih (lam + 1) (by linarith),
        show lam - 1 / 2 + 1 = lam + 1 - 1 / 2 by ring, Algebra.smul_def, sub_eq_zero]
      have h2 : algebraMap ℚ ℝ[X] (1 / 2) = Polynomial.C (1 / 2 : ℝ) := by
        rw [Polynomial.algebraMap_apply]
        norm_num
      rw [h2, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
        ← Polynomial.C_mul, hcoef]
      congr 2
      ring
    have hC := Polynomial.eq_C_of_derivative_eq_zero hder
    have h1 : (Polynomial.gegenbauer lam (k + 1) -
        Polynomial.C c * Polynomial.jacobi (lam - 1 / 2) (lam - 1 / 2) (k + 1)).eval 1 = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_C_mul, eval_one_gegenbauer_real,
        eval_one_jacobi_real, show lam - 1 / 2 + 1 = lam + 1 / 2 by ring, hc]
      rw [div_mul_div_cancel₀ (hpos (k + 1)).ne', sub_self]
    rw [hC, Polynomial.eval_C] at h1
    rw [h1, map_zero, sub_eq_zero] at hC
    exact hC

/-- `C_k^{(d-1)/2} = (d-1)_k / (d/2)_k · P_k^{(d/2-1, d/2-1)}`. -/
theorem gegenbauerPoly_eq_jacobi (hd : 1 ≤ d) (k : ℕ) : gegenbauerPoly d k =
    Polynomial.C ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2)) *
      Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) k := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [gegenbauerPoly, gegenbauer_eq_jacobi k _ (by linarith),
    show 2 * (((d : ℝ) - 1) / 2) = d - 1 by ring,
    show ((d : ℝ) - 1) / 2 + 1 / 2 = d / 2 by ring,
    show ((d : ℝ) - 1) / 2 - 1 / 2 = d / 2 - 1 by ring]

/-- The coefficient of `X^m` in `C_{m+2j}^λ`. -/
private theorem coeff_gegenbauer_add (lam : ℝ) {n m j : ℕ} (h : n = m + 2 * j) :
    (Polynomial.gegenbauer lam n).coeff m =
      (-1) ^ j * 2 ^ m * (ascPochhammer ℝ (m + j)).eval lam / (j.factorial * m.factorial) := by
  have hm : n - 2 * j = m := by omega
  have hmj : n - j = m + j := by omega
  have := Polynomial.coeff_gegenbauer lam (n := n) (k := j) (by omega)
  rw [hm, hmj, ← Polynomial.eval_eq_smeval, Rat.smul_def] at this
  rw [this]
  push_cast
  ring

/-- The three-term recurrence of `C_n^λ`, coefficient by coefficient. -/
private theorem coeff_gegenbauer_succ_succ (lam : ℝ) (k m : ℕ) :
    ((k : ℝ) + 2) * (Polynomial.gegenbauer lam (k + 2)).coeff m =
      2 * (k + 1 + lam) * (Polynomial.X * Polynomial.gegenbauer lam (k + 1)).coeff m -
        (k + 2 * lam) * (Polynomial.gegenbauer lam k).coeff m := by
  by_cases h : ∃ j, k + 2 = m + 2 * j
  · obtain ⟨j, hj⟩ := h
    cases m with
    | zero =>
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Polynomial.coeff_X_mul_zero, coeff_gegenbauer_add lam hj,
        coeff_gegenbauer_add lam (show k = 0 + 2 * i by omega),
        show 0 + (i + 1) = 0 + i + 1 by omega, ascPochhammer_succ_eval, Nat.factorial_succ,
        show (k : ℝ) = 2 * i by exact_mod_cast (show k = 2 * i by omega)]
      push_cast
      field_simp
      ring
    | succ m =>
      rw [Polynomial.coeff_X_mul]
      cases j with
      | zero =>
        have hk : m = k + 1 := by omega
        subst hk
        rw [coeff_gegenbauer_add lam (show k + 2 = k + 1 + 1 + 2 * 0 by omega),
          coeff_gegenbauer_add lam (show k + 1 = k + 1 + 2 * 0 by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            ((Polynomial.natDegree_gegenbauer_le lam k).trans_lt (by omega : k < k + 1 + 1)),
          show k + 1 + 1 + 0 = k + 1 + 0 + 1 by omega, ascPochhammer_succ_eval,
          Nat.factorial_succ (k + 1), pow_succ 2 (k + 1)]
        push_cast
        field_simp
        ring
      | succ i =>
        have hk : (k : ℝ) = m + 2 * i + 1 := by
          exact_mod_cast (show k = m + 2 * i + 1 by omega)
        rw [coeff_gegenbauer_add lam hj,
          coeff_gegenbauer_add lam (show k + 1 = m + 2 * (i + 1) by omega),
          coeff_gegenbauer_add lam (show k = m + 1 + 2 * i by omega),
          show m + 1 + (i + 1) = m + i + 1 + 1 by omega,
          show m + (i + 1) = m + i + 1 by omega, show m + 1 + i = m + i + 1 by omega,
          ascPochhammer_succ_eval (m + i + 1), Nat.factorial_succ i, Nat.factorial_succ m,
          pow_succ 2 m, hk]
        push_cast
        field_simp
        ring
  · have h0 : ∀ n, (n = k + 2 ∨ n = k) → (Polynomial.gegenbauer lam n).coeff m = 0 := by
      intro n hn
      by_cases hm : n < m
      · exact Polynomial.coeff_gegenbauer_of_lt lam hm
      refine Polynomial.coeff_gegenbauer_eq_zero_of_mod_two_ne lam fun hmod ↦ h ?_
      rcases hn with rfl | rfl
      · exact ⟨(k + 2 - m) / 2, by omega⟩
      · exact ⟨(n - m) / 2 + 1, by omega⟩
    have h1 : (Polynomial.X * Polynomial.gegenbauer lam (k + 1)).coeff m = 0 := by
      cases m with
      | zero => exact Polynomial.coeff_X_mul_zero _
      | succ m =>
        rw [Polynomial.coeff_X_mul]
        by_cases hm : k + 1 < m
        · exact Polynomial.coeff_gegenbauer_of_lt lam hm
        refine Polynomial.coeff_gegenbauer_eq_zero_of_mod_two_ne lam fun hmod ↦ h ?_
        exact ⟨(k + 1 - m) / 2, by omega⟩
    rw [h0 _ (Or.inl rfl), h0 _ (Or.inr rfl), h1]
    ring

/-- The three-term recurrence of the Gegenbauer polynomials. -/
theorem gegenbauerPoly_succ_succ (d k : ℕ) :
    Polynomial.C ((k : ℝ) + 2) * gegenbauerPoly d (k + 2) =
      Polynomial.C (2 * (k : ℝ) + d + 1) * Polynomial.X * gegenbauerPoly d (k + 1) -
        Polynomial.C ((k : ℝ) + d - 1) * gegenbauerPoly d k := by
  ext m
  have h := coeff_gegenbauer_succ_succ (((d : ℝ) - 1) / 2) k m
  rw [show 2 * ((k : ℝ) + 1 + ((d : ℝ) - 1) / 2) = 2 * k + d + 1 by ring,
    show (k : ℝ) + 2 * (((d : ℝ) - 1) / 2) = k + d - 1 by ring] at h
  simpa only [gegenbauerPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc] using h

/-- Two points of the sphere can be exchanged by an isometry that fixes all the points at the same
distance from both. -/
theorem exists_isometry_swap (x y : Sph d) :
    ∃ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      sphMap T x = y ∧ sphMap T y = x ∧
        ∀ e : Sph d, sphInner x e = sphInner y e → sphMap T e = e := by
  set T := (ℝ ∙ ((x : EuclideanSpace ℝ (Fin (d + 1))) - y))ᗮ.reflection with hT
  have h1 : T x = (y : EuclideanSpace ℝ (Fin (d + 1))) := Submodule.reflection_sub (by simp)
  refine ⟨T, Subtype.ext h1, Subtype.ext ?_, fun e he ↦ Subtype.ext ?_⟩
  · change T y = (x : EuclideanSpace ℝ (Fin (d + 1)))
    rw [← h1, hT, Submodule.reflection_reflection]
  · refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, sub_eq_zero]
    exact he

/-- The reproducing kernel of a space of functions on the sphere is unique. -/
theorem IsReproducingKernel.unique {V : Submodule ℂ C(Sph d, ℂ)} {K K' : Sph d → Sph d → ℂ}
    (h : IsReproducingKernel V K) (h' : IsReproducingKernel V K') : K = K' := by
  have key : ∀ {K K' : Sph d → Sph d → ℂ}, IsReproducingKernel V K → IsReproducingKernel V K' →
      ∀ x y, K x y = ∫ z, K' x z * K z y ∂normSurface d := by
    intro K K' h h' x y
    obtain ⟨Q, hQ, hQK⟩ := h.2.1 y
    rw [← hQK, h'.2.2 Q hQ x]
    simp only [hQK]
  funext x y
  have h1 : K y x = K' y x := by
    rw [← h.1 x y, key h h', ← integral_conj, key h' h y x]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change (starRingEnd ℂ) (K' x z * K z y) = K y z * K' z x
    rw [map_mul, h'.1, h.1, mul_comm]
  rw [← h.1 y x, h1, h'.1]

/-- The normalized surface measure charges the open sets. -/
private theorem isOpenPosMeasure_normSurface (d : ℕ) : (normSurface d).IsOpenPosMeasure :=
  Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))

/-- A finite-dimensional space of functions has a reproducing kernel, whose trace is the
dimension. -/
private theorem exists_reproducingKernel (V : Submodule ℂ C(Sph d, ℂ)) [FiniteDimensional ℂ V] :
    ∃ k : Sph d → Sph d → ℂ, IsReproducingKernel V k ∧
      ∫ x, k x x ∂normSurface d = finrank ℂ V := by
  have := isOpenPosMeasure_normSurface d
  set ι : C(Sph d, ℂ) →ₗ[ℂ] Lp ℂ 2 (normSurface d) :=
    (ContinuousMap.toLp 2 (normSurface d) ℂ).toLinearMap
  have hinj : Function.Injective ι := ContinuousMap.toLp_injective _
  set b := stdOrthonormalBasis ℂ (V.map ι)
  have hfb : ∀ i, ∃ g ∈ V, ι g = (b i : Lp ℂ 2 (normSurface d)) := fun i ↦
    Submodule.mem_map.1 (b i).property
  choose f hfV hb using hfb
  have hinner : ∀ (i) (P : C(Sph d, ℂ)), inner ℂ (b i : Lp ℂ 2 (normSurface d)) (ι P) =
      ∫ x, P x * (starRingEnd ℂ) (f i x) ∂normSurface d := fun i P ↦ by
    rw [← hb]
    exact ContinuousMap.inner_toLp (𝕜 := ℂ) (normSurface d) (f i) P
  have hint : ∀ g : C(Sph d, ℂ), Integrable g (normSurface d) := fun g ↦
    (map_continuous g).integrable_of_compactSpace (μ := normSurface d)
  refine ⟨fun x y ↦ ∑ i, f i x * (starRingEnd ℂ) (f i y), ⟨fun x y ↦ ?_, fun y ↦ ?_,
    fun P hP x ↦ ?_⟩, ?_⟩
  · simp only [map_sum, map_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · refine ⟨∑ i, (starRingEnd ℂ) (f i y) • f i,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hfV i), fun x ↦ ?_⟩
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_apply, smul_eq_mul, mul_comm]
  · have h3 : ∀ i, inner ℂ (b i) (⟨ι P, Submodule.mem_map_of_mem hP⟩ : V.map ι) =
        ∫ y, P y * (starRingEnd ℂ) (f i y) ∂normSurface d := fun i ↦ by
      rw [← hinner]
      rfl
    have h1 : P = ∑ i, inner ℂ (b i) (⟨ι P, Submodule.mem_map_of_mem hP⟩ : V.map ι) • f i := by
      refine hinj ?_
      have h := congrArg (fun w : V.map ι ↦ (w : Lp ℂ 2 (normSurface d)))
        (b.sum_repr' (⟨ι P, Submodule.mem_map_of_mem hP⟩ : V.map ι))
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
      rw [map_sum]
      simp only [map_smul, hb]
      exact h.symm
    have h2 := congrArg (fun g : C(Sph d, ℂ) ↦ g x) h1
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] at h2
    rw [h2]
    have hi : ∀ i, Integrable (fun y ↦ f i x * (starRingEnd ℂ) (f i y) * P y)
        (normSurface d) := fun i ↦ (hint (f i x • (star (f i) * P))).congr
      (Eventually.of_forall fun y ↦ by simp [mul_assoc])
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ ↦ hi i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h3, mul_comm, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  · have hrank : finrank ℂ (V.map ι) = finrank ℂ V :=
      (Submodule.equivMapOfInjective ι hinj V).finrank_eq.symm
    have hi : ∀ i, Integrable (fun x ↦ f i x * (starRingEnd ℂ) (f i x)) (normSurface d) :=
      fun i ↦ (hint (f i * star (f i))).congr (Eventually.of_forall fun y ↦ by simp)
    have hone : ∀ i, ∫ x, f i x * (starRingEnd ℂ) (f i x) ∂normSurface d = 1 := fun i ↦ by
      rw [← hinner, hb, ← Submodule.coe_inner, b.inner_eq_ite, ite_eq_left rfl]
    rw [integral_finsetSum _ fun i _ ↦ hi i]
    simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hrank, nsmul_eq_mul,
      mul_one]

/-- The reproducing kernel of an invariant space is invariant under the isometries. -/
private theorem IsReproducingKernel.apply_sphMap {V : Submodule ℂ C(Sph d, ℂ)}
    {k : Sph d → Sph d → ℂ} (hk : IsReproducingKernel V k)
    (hV : ∀ T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      ∀ Q ∈ V, ∃ R ∈ V, ∀ u, R u = Q (sphMap T u))
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (x y : Sph d) :
    k (sphMap T x) (sphMap T y) = k x y := by
  have h : IsReproducingKernel V fun x y ↦ k (sphMap T x) (sphMap T y) := by
    refine ⟨fun x y ↦ hk.1 _ _, fun y ↦ ?_, fun P hP x ↦ ?_⟩
    · obtain ⟨Q, hQ, hQk⟩ := hk.2.1 (sphMap T y)
      obtain ⟨R, hR, hRQ⟩ := hV T Q hQ
      exact ⟨R, hR, fun u ↦ (hRQ u).trans (hQk _)⟩
    · obtain ⟨R, hR, hRP⟩ := hV T.symm P hP
      have hmp : MeasurePreserving (sphMap T) (normSurface d) (normSurface d) :=
        (measurePreserving_sphMap T).smul_measure _
      have hRT : ∀ u, R (sphMap T u) = P u := fun u ↦ by rw [hRP, sphMap_symm_sphMap]
      have hcont : Continuous fun y ↦ k (sphMap T x) y := by
        obtain ⟨Q, -, hQk⟩ := hk.2.1 (sphMap T x)
        have : (fun y ↦ k (sphMap T x) y) = fun y ↦ (starRingEnd ℂ) (Q y) :=
          funext fun y ↦ by rw [hQk, hk.1]
        rw [this]
        exact Complex.continuous_conj.comp (map_continuous Q)
      rw [← hRT, hk.2.2 R hR]
      conv_lhs => rw [← hmp.map_eq]
      have hm : AEStronglyMeasurable (fun y ↦ k (sphMap T x) y * R y)
          (Measure.map (sphMap T) (normSurface d)) :=
        (hcont.mul (map_continuous R)).aestronglyMeasurable
      rw [integral_map hmp.measurable.aemeasurable hm]
      simp only [hRT]
  exact congrFun (congrFun (h.unique hk) x) y

/-- `(t, s) ↦ φ t s` is, on the circle `s² = 1 - t²`, of the form `A(t) + s B(t)` with degree
at most `n`. -/
private def CircleRep (n : ℕ) (φ : ℝ → ℝ → ℂ) : Prop :=
  ∃ A B : ℂ[X], A.natDegree ≤ n ∧ (Polynomial.X * B).natDegree ≤ n ∧
    ∀ t s : ℝ, s ^ 2 = 1 - t ^ 2 → φ t s = A.eval (t : ℂ) + s * B.eval (t : ℂ)

private theorem circleRep_const (n : ℕ) (c : ℂ) : CircleRep n fun _ _ ↦ c :=
  ⟨Polynomial.C c, 0, by simp, by simp, by simp⟩

private theorem CircleRep.mono {n m : ℕ} {φ : ℝ → ℝ → ℂ} (h : CircleRep n φ) (hnm : n ≤ m) :
    CircleRep m φ := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  exact ⟨A, B, hA.trans hnm, hB.trans hnm, h⟩

private theorem CircleRep.add {n : ℕ} {φ ψ : ℝ → ℝ → ℂ} (h : CircleRep n φ) (h' : CircleRep n ψ) :
    CircleRep n fun t s ↦ φ t s + ψ t s := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  obtain ⟨A', B', hA', hB', h'⟩ := h'
  refine ⟨A + A', B + B', Polynomial.natDegree_add_le_of_degree_le hA hA', ?_, fun t s hs ↦ ?_⟩
  · rw [mul_add]
    exact Polynomial.natDegree_add_le_of_degree_le hB hB'
  · simp only [h t s hs, h' t s hs, Polynomial.eval_add]
    ring

private theorem CircleRep.mul {n m : ℕ} {φ ψ : ℝ → ℝ → ℂ} (h : CircleRep n φ)
    (h' : CircleRep m ψ) : CircleRep (n + m) fun t s ↦ φ t s * ψ t s := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  obtain ⟨A', B', hA', hB', h'⟩ := h'
  have hBB : ((1 - Polynomial.X ^ 2) * (B * B')).natDegree ≤ n + m := by
    by_cases h0 : B = 0
    · simp [h0]
    by_cases h0' : B' = 0
    · simp [h0']
    rw [Polynomial.natDegree_X_mul h0] at hB
    rw [Polynomial.natDegree_X_mul h0'] at hB'
    have h2 : (1 - Polynomial.X ^ 2 : ℂ[X]).natDegree ≤ 2 := by compute_degree
    have h3 := Polynomial.natDegree_mul_le_of_le h2 (Polynomial.natDegree_mul_le (p := B) (q := B'))
    omega
  refine ⟨A * A' + (1 - Polynomial.X ^ 2) * (B * B'), A * B' + B * A',
    Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_mul_le_of_le hA hA') hBB,
    ?_, fun t s hs ↦ ?_⟩
  · rw [mul_add, mul_left_comm, ← mul_assoc Polynomial.X B]
    exact Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_mul_le_of_le hA hB')
      (Polynomial.natDegree_mul_le_of_le hB hA')
  · have hs' : (s : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast hs
    simp only [h t s hs, h' t s hs, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (B.eval (t : ℂ) * B'.eval (t : ℂ)) * hs'

private theorem CircleRep.pow {n : ℕ} {φ : ℝ → ℝ → ℂ} (h : CircleRep n φ) (k : ℕ) :
    CircleRep (k * n) fun t s ↦ φ t s ^ k := by
  induction k with
  | zero => simpa using circleRep_const 0 1
  | succ k ih =>
    rw [add_one_mul]
    simpa only [pow_succ] using ih.mul h

private theorem circleRep_prod {ι : Type*} (s : Finset ι) {n : ι → ℕ} {F : ι → ℝ → ℝ → ℂ}
    (h : ∀ i ∈ s, CircleRep (n i) (F i)) :
    CircleRep (∑ i ∈ s, n i) fun t u ↦ ∏ i ∈ s, F i t u := by
  induction s using Finset.cons_induction with
  | empty => simpa using circleRep_const 0 1
  | cons a s ha ih =>
    simp only [Finset.sum_cons, Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

private theorem circleRep_sum {ι : Type*} (s : Finset ι) {n : ℕ} {F : ι → ℝ → ℝ → ℂ}
    (h : ∀ i ∈ s, CircleRep n (F i)) : CircleRep n fun t u ↦ ∑ i ∈ s, F i t u := by
  induction s using Finset.cons_induction with
  | empty => simpa using circleRep_const n 0
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- A polynomial of degree at most `L` along the circle `t a + s b` has the form `A(t) + s B(t)`. -/
private theorem circleRep_eval {L : ℕ} {q : MvPolynomial (Fin (d + 1)) ℂ} (hq : q.totalDegree ≤ L)
    (a b : Fin (d + 1) → ℝ) :
    CircleRep L fun t s ↦ MvPolynomial.eval (fun i ↦ ((t * a i + s * b i : ℝ) : ℂ)) q := by
  have hlin : ∀ i, CircleRep 1 fun t s ↦ ((t * a i + s * b i : ℝ) : ℂ) := fun i ↦ by
    refine ⟨Polynomial.C (a i : ℂ) * Polynomial.X, Polynomial.C (b i : ℂ), ?_, ?_,
      fun t s _ ↦ ?_⟩
    · exact Polynomial.natDegree_C_mul_X_pow_le (a i : ℂ) 1 |>.trans_eq' (by rw [pow_one])
    · rw [mul_comm]
      exact Polynomial.natDegree_C_mul_X_pow_le (b i : ℂ) 1 |>.trans_eq' (by rw [pow_one])
    · push_cast
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  simp only [MvPolynomial.eval_eq']
  refine circleRep_sum _ fun m hm ↦ ?_
  have hmon := circleRep_prod Finset.univ (n := fun i ↦ m i * 1)
    (F := fun i t s ↦ ((t * a i + s * b i : ℝ) : ℂ) ^ m i) fun i _ ↦ (hlin i).pow (m i)
  have hdeg : ∑ i, m i * 1 ≤ L := by
    refine le_trans (le_of_eq ?_) ((MvPolynomial.le_totalDegree hm).trans hq)
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    simp
  have := (circleRep_const 0 (q.coeff m)).mul (hmon.mono hdeg)
  rwa [zero_add] at this

/-- The points `t e ± √(1-t²) f` of the great circle through `e` and `f ⟂ e`. -/
private theorem exists_greatCircle (hd : 1 ≤ d) (e : Sph d) :
    ∃ f : EuclideanSpace ℝ (Fin (d + 1)), ∀ t s : ℝ, s ^ 2 = 1 - t ^ 2 →
      ∃ x : Sph d, (x : EuclideanSpace ℝ (Fin (d + 1))) =
        t • (e : EuclideanSpace ℝ (Fin (d + 1))) + s • f ∧ sphInner x e = t := by
  obtain ⟨f, hf, -⟩ := exists_isONPair hd e e
  obtain ⟨he, hf1, hef⟩ := hf
  refine ⟨f, fun t s hs ↦ ?_⟩
  have hn : ‖t • (e : EuclideanSpace ℝ (Fin (d + 1))) + s • f‖ = 1 := by
    have h : ‖t • (e : EuclideanSpace ℝ (Fin (d + 1))) + s • f‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hef, norm_smul,
        norm_smul, he, hf1, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      linear_combination hs
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, rfl, ?_⟩
  change inner ℝ (t • (e : EuclideanSpace ℝ (Fin (d + 1))) + s • f)
    (e : EuclideanSpace ℝ (Fin (d + 1))) = t
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
    real_inner_comm, hef]
  ring

/-- A real element of `Π_L` that depends only on `⟨x, e⟩` is a polynomial of degree at most `L`
in `⟨x, e⟩`. -/
private theorem exists_polynomial_of_zonal (hd : 1 ≤ d) (e : Sph d) {L : ℕ} {Q : C(Sph d, ℂ)}
    (hQ : Q ∈ polySpace d L) (hz : ∀ x x', sphInner x e = sphInner x' e → Q x = Q x')
    (hr : ∀ x, (starRingEnd ℂ) (Q x) = Q x) :
    ∃ g : ℝ[X], g.natDegree ≤ L ∧ ∀ x, Q x = ((g.eval (sphInner x e) : ℝ) : ℂ) := by
  obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
  obtain ⟨f, hf⟩ := exists_greatCircle hd e
  obtain ⟨A, B, hA, -, h⟩ := circleRep_eval hq
    (fun i ↦ (e : EuclideanSpace ℝ (Fin (d + 1))) i) (fun i ↦ f i)
  refine ⟨∑ k ∈ Finset.range (L + 1), Polynomial.C (A.coeff k).re * Polynomial.X ^ k,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), fun x ↦ ?_⟩
  set t := sphInner x e with ht
  have htI := sphInner_mem_Icc x e
  set s := √(1 - t ^ 2)
  have hs : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [htI.1, htI.2])
  have key : ∀ s' : ℝ, s' ^ 2 = 1 - t ^ 2 →
      evalSph d q x = A.eval (t : ℂ) + s' * B.eval (t : ℂ) := by
    intro s' hs'
    obtain ⟨y, hy, hye⟩ := hf t s' hs'
    rw [hz x y (ht.symm.trans hye.symm), evalSph_apply, ← h t s' hs']
    have hfun : (fun i ↦ (((y : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ)) =
        fun i ↦ ((t * (e : EuclideanSpace ℝ (Fin (d + 1))) i + s' * f i : ℝ) : ℂ) := by
      funext i
      rw [hy]
      simp
    rw [hfun]
  have hQA : evalSph d q x = A.eval (t : ℂ) := by
    have h1 := key s hs
    have h2 := key (-s) (by rw [neg_sq]; exact hs)
    push_cast at h2
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
  have hre : (evalSph d q x).re = evalSph d q x := Complex.conj_eq_iff_re.1 (hr x)
  rw [← hre, hQA, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hA), Polynomial.eval_finsetSum]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_C_mul, Polynomial.eval_pow, Polynomial.eval_X, ← Complex.ofReal_pow,
    Complex.re_mul_ofReal]

/-- A polynomial of degree at most `n` orthogonal to all polynomials of degree less than `n` is a
multiple of the Jacobi polynomial. -/
private theorem eq_C_mul_jacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} {g : ℝ[X]}
    (hg : g.natDegree ≤ n)
    (ho : ∀ r : ℝ[X], r.degree < n → ∫ t, g.eval t * r.eval t ∂Polynomial.jacobiMeasure α β = 0) :
    ∃ c : ℝ, g = Polynomial.C c * Polynomial.jacobi α β n := by
  have hne : (Polynomial.jacobi α β n).coeff n ≠ 0 := Polynomial.coeff_jacobi_self_ne_zero
    (Polynomial.ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) n)
  set c := g.coeff n / (Polynomial.jacobi α β n).coeff n with hc
  refine ⟨c, ?_⟩
  set h := g - Polynomial.C c * Polynomial.jacobi α β n with hh
  have hdeg : h.degree < n := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rcases hm.eq_or_lt with rfl | hm
    · rw [hh, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hc, div_mul_cancel₀ _ hne, sub_self]
    · rw [hh, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt hm),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_jacobi_le α β n).trans_lt hm), mul_zero, sub_self]
  have hint := Polynomial.integrable_eval_jacobiMeasure (α := α) (β := β) hα hβ
  have h2 : ∫ t, h.eval t * h.eval t ∂Polynomial.jacobiMeasure α β = 0 := by
    have e : ∀ t, h.eval t * h.eval t =
        g.eval t * h.eval t - c * (h.eval t * (Polynomial.jacobi α β n).eval t) := fun t ↦ by
      conv_lhs => arg 1; rw [hh]
      rw [Polynomial.eval_sub, Polynomial.eval_C_mul]
      ring
    simp only [e]
    rw [integral_sub, integral_const_mul, ho h hdeg,
      Polynomial.integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt hα hβ hdeg]
    · ring
    · simpa only [Polynomial.eval_mul] using hint (g * h)
    · exact (by simpa only [Polynomial.eval_mul] using hint (h * Polynomial.jacobi α β n) :
        Integrable _ _).const_mul c
  have h3 : ∀ᵐ t ∂Polynomial.jacobiMeasure α β, h.eval t = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun t ↦ mul_self_nonneg (h.eval t))
      (by simpa only [Polynomial.eval_mul] using hint (h * h))).1 h2
    filter_upwards [this] with t ht
    exact mul_self_eq_zero.1 ht
  have h4 : h = 0 := by
    by_contra h0
    have hfin : {t | h.eval t = 0}.Finite := Polynomial.finite_setOfPred_isRoot h0
    have h5 : ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)), h.eval t = 0 := by
      rw [Polynomial.jacobiMeasure_def,
        ae_withDensity_iff' (by fun_prop)] at h3
      filter_upwards [h3, ae_restrict_mem measurableSet_Ioo] with t ht htI
      refine ht (ENNReal.ofReal_pos.2 ?_).ne'
      exact mul_pos (Real.rpow_pos_of_pos (by linarith [htI.2]) _)
        (Real.rpow_pos_of_pos (by linarith [htI.1]) _)
    rw [ae_restrict_iff' measurableSet_Ioo] at h5
    have h6 : volume (Ioo (-1 : ℝ) 1) = 0 := by
      refine measure_mono_null (t := {t | h.eval t = 0} ∪ {t | ¬(t ∈ Ioo (-1 : ℝ) 1 →
        h.eval t = 0)}) (fun t ht ↦ ?_) (measure_union_null (hfin.measure_zero _) (ae_iff.1 h5))
      by_cases h0 : h.eval t = 0
      · exact Or.inl h0
      · exact Or.inr fun h ↦ h0 (h ht)
    norm_num at h6
  rw [hh, sub_eq_zero] at h4
  exact h4

/-- Lemma 1 for a polynomial in `⟨u, e⟩`. -/
private theorem integral_eval_sphInner (hd : 1 ≤ d) (e : Sph d) (p : ℝ[X]) :
    ∫ u, p.eval (sphInner u e) ∂normSurface d = sphereArea (d - 1) / sphereArea d *
      ∫ t, p.eval t ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) := by
  have hm : Measurable fun u : Sph d ↦ sphInner u e := by
    unfold sphInner
    fun_prop
  have hk : 0 ≤ sphereArea (d - 1) / sphereArea d :=
    (div_pos (sphereArea_pos _) (sphereArea_pos _)).le
  rw [← integral_map hm.aemeasurable p.continuous.aestronglyMeasurable,
    map_sphInner_normSurface hd e, integral_smul_measure, ENNReal.toReal_ofReal hk, smul_eq_mul]

/-- The polynomial of the kernel `K_L`. -/
private noncomputable def kernelPoly (d L : ℕ) : ℝ[X] :=
  Polynomial.C (dimPoly d L / (jacobiPoly d L).eval 1) * jacobiPoly d L

private theorem harmonicKernel_eq_eval (L : ℕ) (x y : Sph d) :
    harmonicKernel d L x y = (((kernelPoly d L).eval (sphInner x y) : ℝ) : ℂ) := by
  rw [kernelPoly, Polynomial.eval_C_mul, harmonicKernel]

private theorem natDegree_kernelPoly_le (d L : ℕ) : (kernelPoly d L).natDegree ≤ L :=
  (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_jacobi_le _ _ _)

/-- `K_L` is the reproducing kernel of `Π_L`. -/
private theorem isReproducingKernel_harmonicKernel (hd : 1 ≤ d) (L : ℕ) :
    IsReproducingKernel (polySpace d L) (harmonicKernel d L) := by
  obtain ⟨k, hk, htr⟩ := exists_reproducingKernel (polySpace d L)
  suffices k = harmonicKernel d L from this ▸ hk
  have hinv := hk.apply_sphMap fun T Q hQ ↦ exists_mem_polySpace_sphMap T hQ
  have hreal : ∀ x y, (starRingEnd ℂ) (k x y) = k x y := fun x y ↦ by
    obtain ⟨T, h1, h2, -⟩ := exists_isometry_swap x y
    rw [hk.1, ← hinv T, h1, h2]
  funext x e
  have hdiag : k e e = dimPoly d L := by
    have h : ∀ x, k x x = k e e := fun x ↦ by
      obtain ⟨T, hT⟩ := exists_sphMap_eq x e
      rw [← hinv T, hT]
    unfold dimPoly
    simpa only [h, integral_const, probReal_univ, one_smul] using htr
  obtain ⟨Q, hQ, hQk⟩ := hk.2.1 e
  obtain ⟨g, hg, hQg⟩ := exists_polynomial_of_zonal hd e hQ
    (fun x x' h ↦ by
      obtain ⟨T, h1, -, h3⟩ := exists_isometry_swap x x'
      rw [hQk, hQk, ← hinv T x e, h1, h3 e h])
    fun x ↦ by rw [hQk, hreal]
  have hkg : ∀ y, k y e = ((g.eval (sphInner y e) : ℝ) : ℂ) := fun y ↦ by rw [← hQk, hQg]
  have hkg' : ∀ y, k e y = ((g.eval (sphInner y e) : ℝ) : ℂ) := fun y ↦ by
    rw [← hk.1 y e, hreal, hkg]
  have hg1 : g.eval 1 = dimPoly d L := by
    have h := hkg e
    rw [hdiag, sphInner_self] at h
    exact_mod_cast h.symm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (-1 : ℝ) < (d : ℝ) / 2 := by linarith
  have hb : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by linarith
  have horth : ∀ r : ℝ[X], r.degree < L →
      ∫ t, g.eval t * r.eval t ∂Polynomial.jacobiMeasure ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) = 0 := by
    intro r hr
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hrL : r.natDegree < L := (Polynomial.natDegree_lt_iff_degree_lt hr0).2 hr
    set q := (1 - Polynomial.X) * r with hq
    have hqL : q.natDegree ≤ L := by
      have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by compute_degree
      have := Polynomial.natDegree_mul_le_of_le h1 (le_refl r.natDegree)
      rw [← hq] at this
      omega
    obtain ⟨R, hR, hRq⟩ := exists_zonal_mem_polySpace e hqL
    have h := hk.2.2 R hR e
    have h0 : R e = 0 := by
      rw [hRq]
      change ((q.eval (sphInner e e) : ℝ) : ℂ) = 0
      simp [sphInner_self, hq]
    have h1 : ∀ y, k e y * R y = (((g * q).eval (sphInner y e) : ℝ) : ℂ) := fun y ↦ by
      rw [hkg', hRq, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal Polynomial.eval_mul.symm
    simp only [h0, h1, integral_complex_ofReal] at h
    have h2 := integral_eval_sphInner hd e (g * q)
    rw [show ∫ u, (g * q).eval (sphInner u e) ∂normSurface d = 0 by exact_mod_cast h.symm] at h2
    have h3 := (mul_eq_zero.1 h2.symm).resolve_left
      (div_pos (sphereArea_pos _) (sphereArea_pos _)).ne'
    rw [Polynomial.integral_jacobiMeasure] at h3 ⊢
    rw [← h3]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hpow : (1 - t) ^ ((d : ℝ) / 2) = (1 - t) ^ ((d : ℝ) / 2 - 1) * (1 - t) := by
      nth_rewrite 3 [← Real.rpow_one (1 - t)]
      rw [← Real.rpow_add h1t, sub_add_cancel]
    simp only [hq, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, hpow]
    ring
  obtain ⟨c, hc⟩ := eq_C_mul_jacobi ha hb hg horth
  have hP : (jacobiPoly d L).eval 1 ≠ 0 := (eval_one_jacobiPoly_pos d L).ne'
  have hcv : c = dimPoly d L / (jacobiPoly d L).eval 1 := by
    rw [eq_div_iff hP, ← hg1, hc, Polynomial.eval_C_mul]
    rfl
  rw [hkg, harmonicKernel_eq_eval, kernelPoly, ← hcv, hc]
  rfl

/-- The reproducing kernel of `Π_L` is `K_L(x, y) = π_L / binom(L+d/2, L) P_L^{(1+λ,λ)}(⟨x, y⟩)`. -/
theorem isReproducingKernel_polySpace_iff (hd : 1 ≤ d) (L : ℕ) {K : Sph d → Sph d → ℂ} :
    IsReproducingKernel (polySpace d L) K ↔ K = harmonicKernel d L := by
  refine ⟨fun h ↦ h.unique (isReproducingKernel_harmonicKernel hd L), fun h ↦ ?_⟩
  exact h ▸ isReproducingKernel_harmonicKernel hd L

/-- `ℋ_ℓ` is orthogonal to `Π_m` for `m < ℓ`. -/
private theorem integral_mul_eq_zero_of_lt (hd : 1 ≤ d) {l m : ℕ} (hml : m < l)
    {Q R : C(Sph d, ℂ)} (hQ : Q ∈ harmonicSpace d l) (hR : R ∈ polySpace d m) :
    ∫ u, Q u * R u ∂normSurface d = 0 := by
  have hint : ∀ g : C(Sph d, ℂ), Integrable g (surface d) := fun g ↦
    (map_continuous g).integrable_of_compactSpace (μ := surface d)
  let φ : C(Sph d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun P ↦ ∫ u, (Q * P) u ∂(surface d)
      map_add' := fun P P' ↦ by
        rw [mul_add]
        exact integral_add (hint _) (hint _)
      map_smul' := fun c P ↦ by
        rw [mul_smul_comm]
        exact integral_smul c _ }
  have hle : polySpace d m ≤ LinearMap.ker φ := by
    rw [polySpace_eq_iSup]
    refine iSup₂_le fun j hj P hP ↦ ?_
    rw [harmonicSpace_eq_map] at hP hQ
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hP
    obtain ⟨q, hq, hqQ⟩ := Submodule.mem_map.1 hQ
    have h := HarmonicEnsemble.integral_mul_eq_zero hd (show l ≠ j by omega) hq hp
    rw [map_mul] at h
    change ∫ u, (Q * evalSph d p) u ∂(surface d) = 0
    rw [← hqQ]
    exact h
  have h0 : ∫ u, (Q * R) u ∂(surface d) = 0 := hle hR
  rw [normSurface, integral_smul_measure]
  simp only [mul_apply] at h0
  rw [h0, smul_zero]

/-- `Π_{m+1} = Π_m ⊔ ℋ_{m+1}`. -/
private theorem polySpace_succ (d m : ℕ) :
    polySpace d (m + 1) = polySpace d m ⊔ harmonicSpace d (m + 1) := by
  rw [polySpace_eq_iSup, polySpace_eq_iSup, Nat.iSup_le_succ]

/-- `K_{m+1} - K_m` is the reproducing kernel of `ℋ_{m+1}`. -/
private theorem isReproducingKernel_sub (hd : 1 ≤ d) (m : ℕ) :
    IsReproducingKernel (harmonicSpace d (m + 1))
      (fun x y ↦ harmonicKernel d (m + 1) x y - harmonicKernel d m x y) := by
  have := finiteDimensional_harmonicSpace d (m + 1)
  obtain ⟨k, hk, -⟩ := exists_reproducingKernel (harmonicSpace d (m + 1))
  have hKm := isReproducingKernel_harmonicKernel hd m
  have hsum : IsReproducingKernel (polySpace d (m + 1))
      (fun x y ↦ k x y + harmonicKernel d m x y) := by
    refine ⟨fun x y ↦ by rw [map_add, hk.1, hKm.1], fun y ↦ ?_, fun P hP x ↦ ?_⟩
    · obtain ⟨Q, hQ, hQk⟩ := hk.2.1 y
      obtain ⟨R, hR, hRk⟩ := hKm.2.1 y
      rw [polySpace_succ]
      exact ⟨R + Q, Submodule.add_mem_sup hR hQ, fun x ↦ by simp [hQk, hRk, add_comm]⟩
    · rw [polySpace_succ] at hP
      obtain ⟨P1, hP1, P2, hP2, rfl⟩ := Submodule.mem_sup.1 hP
      obtain ⟨Q, hQ, hQk⟩ := hk.2.1 x
      obtain ⟨R, hR, hRk⟩ := hKm.2.1 x
      have hkx : ∀ y, k x y = (star Q) y := fun y ↦ by
        rw [ContinuousMap.star_apply, hQk, ← hk.1 y x, starRingEnd_apply]
      have hKx : ∀ y, harmonicKernel d m x y = R y := fun y ↦ by
        rw [hRk, harmonicKernel_eq_eval, harmonicKernel_eq_eval, sphInner_comm]
      have hi : ∀ A B : C(Sph d, ℂ), Integrable (fun y ↦ A y * B y) (normSurface d) := fun A B ↦
        (map_continuous (A * B)).integrable_of_compactSpace (μ := normSurface d)
      have h1 := hk.2.2 P2 hP2 x
      have h2 := hKm.2.2 P1 hP1 x
      simp only [hkx] at h1
      simp only [hKx] at h2
      have h3 : ∫ y, (star Q) y * P1 y ∂normSurface d = 0 :=
        integral_mul_eq_zero_of_lt hd (Nat.lt_succ_self m) (star_mem_harmonicSpace hQ) hP1
      have h4 : ∫ y, R y * P2 y ∂normSurface d = 0 := by
        simp only [mul_comm (R _)]
        exact integral_mul_eq_zero_of_lt hd (Nat.lt_succ_self m) hP2 hR
      have e : ∀ y, (k x y + harmonicKernel d m x y) * (P1 + P2) y =
          ((star Q) y * P1 y + (star Q) y * P2 y) + (R y * P1 y + R y * P2 y) := fun y ↦ by
        rw [hkx, hKx, add_apply]
        ring
      simp only [e]
      rw [integral_add ((hi _ _).fun_add (hi _ _)) ((hi _ _).fun_add (hi _ _)),
        integral_add (hi _ _) (hi _ _), integral_add (hi _ _) (hi _ _), h3, h4, ← h1, ← h2,
        add_apply]
      ring
  have h := hsum.unique (isReproducingKernel_harmonicKernel hd (m + 1))
  have hk' : k = fun x y ↦ harmonicKernel d (m + 1) x y - harmonicKernel d m x y := by
    funext x y
    exact eq_sub_of_add_eq (congrFun (congrFun h x) y)
  exact hk' ▸ hk

/-- `Z_{m+1} = K_{m+1} - K_m`, as polynomials. -/
private theorem C_mul_gegenbauerPoly_eq_sub (hd : 2 ≤ d) (m : ℕ) :
    Polynomial.C ((2 * ((m + 1 : ℕ) : ℝ) + d - 1) / (d - 1)) * gegenbauerPoly d (m + 1) =
      kernelPoly d (m + 1) - kernelPoly d m := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by linarith
  set g := kernelPoly d (m + 1) - kernelPoly d m with hg
  obtain ⟨e⟩ := nonempty_sph d
  have hker := isReproducingKernel_sub hd1 m
  have hgk : ∀ y, harmonicKernel d (m + 1) y e - harmonicKernel d m y e =
      ((g.eval (sphInner y e) : ℝ) : ℂ) := fun y ↦ by
    rw [harmonicKernel_eq_eval, harmonicKernel_eq_eval, hg, Polynomial.eval_sub,
      Complex.ofReal_sub]
  have hdeg : g.natDegree ≤ m + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_kernelPoly_le _ _)
      ((natDegree_kernelPoly_le _ _).trans (Nat.le_succ m)))
  have horth : ∀ r : ℝ[X], r.degree < (m + 1 : ℕ) → ∫ t, g.eval t * r.eval t
      ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) = 0 := by
    intro r hr
    have hrm : r.natDegree ≤ m := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      exact Nat.lt_succ_iff.1 ((Polynomial.natDegree_lt_iff_degree_lt hr0).2 hr)
    obtain ⟨R, hR, hRr⟩ := exists_zonal_mem_polySpace e hrm
    obtain ⟨Q, hQ, hQk⟩ := hker.2.1 e
    have h := integral_mul_eq_zero_of_lt hd1 (Nat.lt_succ_self m) hQ hR
    have h1 : ∀ y, Q y * R y = (((g * r).eval (sphInner y e) : ℝ) : ℂ) := fun y ↦ by
      dsimp only at hQk
      rw [hQk, hgk, hRr, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal Polynomial.eval_mul.symm
    simp only [h1, integral_complex_ofReal] at h
    have h2 := integral_eval_sphInner hd1 e (g * r)
    rw [show ∫ u, (g * r).eval (sphInner u e) ∂normSurface d = 0 by exact_mod_cast h] at h2
    have h3 := (mul_eq_zero.1 h2.symm).resolve_left
      (div_pos (sphereArea_pos _) (sphereArea_pos _)).ne'
    simpa only [Polynomial.eval_mul] using h3
  obtain ⟨c, hc⟩ := eq_C_mul_jacobi hb hb hdeg horth
  set q := (ascPochhammer ℝ (m + 1)).eval ((d : ℝ) - 1) /
    (ascPochhammer ℝ (m + 1)).eval ((d : ℝ) / 2) with hq
  have hq0 : q ≠ 0 := (div_pos (ascPochhammer_pos _ _ (by linarith))
    (ascPochhammer_pos _ _ (by linarith))).ne'
  have hgC : g = Polynomial.C (c / q) * gegenbauerPoly d (m + 1) := by
    rw [gegenbauerPoly_eq_jacobi hd1, ← hq, ← mul_assoc, ← Polynomial.C_mul,
      div_mul_cancel₀ _ hq0]
    exact hc
  have hP : ∀ L, (kernelPoly d L).eval 1 = dimPoly d L := fun L ↦ by
    rw [kernelPoly, Polynomial.eval_C_mul, div_mul_cancel₀ _ (eval_one_jacobiPoly_pos d L).ne']
  have h1 : g.eval 1 = finrank ℂ (harmonicSpace d (m + 1)) := by
    have h := dimPoly_eq_sum hd1 (m + 1)
    rw [Finset.sum_range_succ, ← dimPoly_eq_sum hd1 m] at h
    rw [hg, Polynomial.eval_sub, hP, hP, h]
    push_cast
    ring
  have hch : ((m + 1 + d - 1).choose (m + 1) : ℝ) =
      (m + 1 + d - 1) / (d - 1) * ((d + (m + 1) - 2).choose (m + 1) : ℝ) := by
    have h := Nat.choose_mul_succ_eq (d + m - 1) (m + 1)
    rw [show d + m - 1 + 1 = d + m by omega, show d + m - (m + 1) = d - 1 by omega] at h
    rw [show m + 1 + d - 1 = d + m by omega, show d + (m + 1) - 2 = d + m - 1 by omega,
      div_mul_eq_mul_div, eq_div_iff (by linarith : (d : ℝ) - 1 ≠ 0)]
    have h' := congrArg (fun n : ℕ ↦ (n : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_add, Nat.cast_one] at h'
    linear_combination (-1 : ℝ) * h'
  have hC1 : (0 : ℝ) < ((d + (m + 1) - 2).choose (m + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hcq : c / q = (2 * ((m + 1 : ℕ) : ℝ) + d - 1) / (d - 1) := by
    rw [hgC, Polynomial.eval_C_mul, eval_one_gegenbauerPoly hd,
      finrank_harmonicSpace_eq hd1 _ (by omega), hch] at h1
    have h2 : ((m + 1 : ℕ) : ℝ) + d - 1 ≠ 0 := by
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + d - 1 := by
        have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      positivity
    have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
    refine mul_right_cancel₀ hC1.ne' (h1.trans ?_)
    push_cast at h2 ⊢
    field_simp
  rw [← hcq, ← hgC]

/-- The reproducing kernel of `ℋ_ℓ` is `Z_ℓ(x, y) = (2ℓ+d-1)/(d-1) C_ℓ^{(d-1)/2}(⟨x, y⟩)`. -/
theorem isReproducingKernel_harmonicSpace_iff (hd : 2 ≤ d) (l : ℕ) {K : Sph d → Sph d → ℂ} :
    IsReproducingKernel (harmonicSpace d l) K ↔ K = fun x y ↦
      (((2 * l + d - 1) / (d - 1) * (gegenbauerPoly d l).eval (sphInner x y) : ℝ) : ℂ) := by
  have hd1 : 1 ≤ d := by omega
  have hZ : IsReproducingKernel (harmonicSpace d l) fun x y ↦
      (((2 * l + d - 1) / (d - 1) * (gegenbauerPoly d l).eval (sphInner x y) : ℝ) : ℂ) := by
    cases l with
    | zero =>
      have h0 : harmonicSpace d 0 = polySpace d 0 := by
        rw [polySpace_eq_iSup]
        simp
      have hK : (fun x y : Sph d ↦ (((2 * ((0 : ℕ) : ℝ) + d - 1) / (d - 1) *
          (gegenbauerPoly d 0).eval (sphInner x y) : ℝ) : ℂ)) = harmonicKernel d 0 := by
        have h1 : (d : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ d := by exact_mod_cast hd
          linarith
        have h2 : jacobiPoly d 0 = 1 := by
          have hdeg : (jacobiPoly d 0).natDegree ≤ 0 := Polynomial.natDegree_jacobi_le _ _ 0
          rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, jacobiPoly, Polynomial.coeff_jacobi_self]
          simp
        funext x y
        simp [harmonicKernel, gegenbauerPoly, h1, h2, dimPoly_zero]
      rw [h0, hK]
      exact isReproducingKernel_harmonicKernel hd1 0
    | succ m =>
      have hK : (fun x y : Sph d ↦ (((2 * ((m + 1 : ℕ) : ℝ) + d - 1) / (d - 1) *
          (gegenbauerPoly d (m + 1)).eval (sphInner x y) : ℝ) : ℂ)) =
          fun x y ↦ harmonicKernel d (m + 1) x y - harmonicKernel d m x y := by
        funext x y
        rw [← Polynomial.eval_C_mul, C_mul_gegenbauerPoly_eq_sub hd, harmonicKernel_eq_eval,
          harmonicKernel_eq_eval, Polynomial.eval_sub, Complex.ofReal_sub]
      rw [hK]
      exact isReproducingKernel_sub hd1 m
  exact ⟨fun h ↦ h.unique hZ, fun h ↦ h ▸ hZ⟩

/-- `K_L = ∑_{ℓ ≤ L} Z_ℓ`, as polynomials in `t = ⟨x, y⟩`. -/
theorem sum_gegenbauerPoly_eq (hd : 2 ≤ d) (L : ℕ) (t : ℝ) :
    ∑ l ∈ Finset.range (L + 1), (2 * l + d - 1) / (d - 1) * (gegenbauerPoly d l).eval t =
      dimPoly d L / (jacobiPoly d L).eval 1 * (jacobiPoly d L).eval t := by
  rw [← Polynomial.eval_C_mul, ← kernelPoly]
  induction L with
  | zero =>
    have h1 : (d : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h2 : jacobiPoly d 0 = 1 := by
      have hdeg : (jacobiPoly d 0).natDegree ≤ 0 := Polynomial.natDegree_jacobi_le _ _ 0
      rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, jacobiPoly, Polynomial.coeff_jacobi_self]
      simp
    simp [kernelPoly, gegenbauerPoly, h1, h2, dimPoly_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Polynomial.eval_C_mul, C_mul_gegenbauerPoly_eq_sub hd,
      Polynomial.eval_sub]
    ring

/-- `K_L(x, x) = π_L`. -/
theorem harmonicKernel_self (d L : ℕ) (x : Sph d) : harmonicKernel d L x x = dimPoly d L := by
  rw [harmonicKernel, sphInner_self, div_mul_cancel₀ _ (eval_one_jacobiPoly_pos d L).ne']
  norm_cast

/-- The kernel `K_L` is continuous. -/
theorem continuous_harmonicKernel (d L : ℕ) :
    Continuous (Function.uncurry (harmonicKernel d L)) := by
  have h : Function.uncurry (harmonicKernel d L) = fun p : Sph d × Sph d ↦
      (((kernelPoly d L).eval (sphInner p.1 p.2) : ℝ) : ℂ) :=
    funext fun p ↦ harmonicKernel_eq_eval L p.1 p.2
  rw [h]
  exact Complex.continuous_ofReal.comp
    ((kernelPoly d L).continuous.comp continuous_sphInner)

/-- `K_L` is a projection kernel. -/
theorem isProjectionKernel_harmonicKernel (hd : 1 ≤ d) (L : ℕ) :
    IsProjectionKernel (harmonicKernel d L) := by
  have hK := isReproducingKernel_harmonicKernel hd L
  have hc := continuous_harmonicKernel d L
  refine ⟨hc.measurable, fun x ↦ ?_, hK.1, fun x y ↦ ?_⟩
  · exact (hc.comp (Continuous.prodMk_right x)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · obtain ⟨Q, hQ, hQK⟩ := hK.2.1 y
    rw [← hQK, hK.2.2 Q hQ x]
    simp only [hQK]

/-- The trace of `K_L` is `π_L`. -/
theorem hasTrace_harmonicKernel (d L : ℕ) : HasTrace (harmonicKernel d L) (dimPoly d L) := by
  simp only [HasTrace, harmonicKernel_self, integral_const, probReal_univ, one_smul, and_true]
  exact integrable_const _

/-- The Gegenbauer polynomials are orthogonal for `(1 - t²)^{d/2-1}`, with the norm of the zonal
harmonics: `(ω_{d-1}/ω_d) ∫ Z_k Z_l (1 - t²)^{d/2-1} dt = δ_{kl} Z_k(1)`. -/
theorem integral_gegenbauerPoly_mul (hd : 2 ≤ d) (k l : ℕ) :
    sphereArea (d - 1) / sphereArea d * ∫ t in Ioo (-1 : ℝ) 1,
      (gegenbauerPoly d k).eval t * (gegenbauerPoly d l).eval t *
        (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) =
      if k = l then (d - 1) / (2 * k + d - 1) * ((d + k - 2).choose k : ℝ) else 0 := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨e⟩ := nonempty_sph d
  set c : ℕ → ℝ := fun n ↦ (2 * n + d - 1) / (d - 1) with hc
  set Z : ℕ → Sph d → Sph d → ℂ := fun n x y ↦
    ((c n * (gegenbauerPoly d n).eval (sphInner x y) : ℝ) : ℂ) with hZdef
  have hZ : ∀ n, IsReproducingKernel (harmonicSpace d n) (Z n) := fun n ↦
    (isReproducingKernel_harmonicSpace_iff hd n).2 rfl
  have hc0 : ∀ n, c n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (div_pos (by linarith) (by linarith)).ne'
  have hsub : ∀ n, harmonicSpace d n ≤ polySpace d n := fun n ↦ by
    rw [polySpace_eq_iSup]
    exact le_iSup₂_of_le n le_rfl le_rfl
  have hint : ∫ z, Z k e z * Z l z e ∂normSurface d =
      if k = l then ((c k * ((d + k - 2).choose k : ℝ) : ℝ) : ℂ) else 0 := by
    obtain ⟨Q, hQ, hQZ⟩ := (hZ l).2.1 e
    obtain ⟨R, hR, hRZ⟩ := (hZ k).2.1 e
    split_ifs with h
    · subst h
      simp only [← hQZ]
      rw [← (hZ k).2.2 Q hQ e, hQZ]
      simp only [hZdef, sphInner_self, eval_one_gegenbauerPoly hd]
    have hZR : ∀ z, Z k e z = R z := fun z ↦ by
      rw [hRZ]
      simp only [hZdef, sphInner_comm]
    simp only [hZR, ← hQZ]
    rcases lt_or_gt_of_ne h with h | h
    · simp only [mul_comm (R _)]
      exact integral_mul_eq_zero_of_lt hd1 h hQ (hsub k hR)
    · exact integral_mul_eq_zero_of_lt hd1 h hR (hsub l hQ)
  have h1 : ∀ z, Z k e z * Z l z e = ((c k * c l * ((gegenbauerPoly d k *
      gegenbauerPoly d l).eval (sphInner z e)) : ℝ) : ℂ) := fun z ↦ by
    simp only [hZdef, sphInner_comm e z, Polynomial.eval_mul]
    push_cast
    ring
  simp only [h1, integral_complex_ofReal, integral_const_mul] at hint
  rw [integral_eval_sphInner hd1, Polynomial.integral_jacobiMeasure] at hint
  have hw : ∫ t in Ioo (-1 : ℝ) 1, ((1 - t) ^ ((d : ℝ) / 2 - 1) *
        (1 + t) ^ ((d : ℝ) / 2 - 1)) • (gegenbauerPoly d k * gegenbauerPoly d l).eval t =
      ∫ t in Ioo (-1 : ℝ) 1, (gegenbauerPoly d k).eval t * (gegenbauerPoly d l).eval t *
        (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h2 : 0 ≤ 1 + t := by linarith [ht.1]
    simp only [smul_eq_mul, Polynomial.eval_mul]
    rw [← Real.mul_rpow h1 h2, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring, mul_comm]
  rw [hw] at hint
  split_ifs at hint ⊢ with h
  · subst h
    have h2 := Complex.ofReal_inj.1 hint
    have h3 : (d - 1) / (2 * k + d - 1) = (c k)⁻¹ := by rw [hc, inv_div]
    rw [h3, eq_inv_mul_iff_mul_eq₀ (hc0 k)]
    refine mul_left_cancel₀ (hc0 k) ?_
    rw [← h2]
    ring
  · exact (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 hint)).resolve_left
      (mul_ne_zero (hc0 k) (hc0 l))

end HarmonicEnsemble
